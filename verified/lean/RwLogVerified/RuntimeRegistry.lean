import RwLogVerified.RuntimeQueue
import RwLogVerified.RuntimeDeliveryInvariant
import Mathlib.Data.List.TakeDrop

namespace RwLogVerified.RuntimeRegistry

open Aeneas Aeneas.Std Result rwlog_agenda
open alloc.vec (Vec)

structure MapLaws {Key Index : Type} (operations : registry.DemandMap Index Key)
    (view : Index → Key → Option Usize) : Prop where
  find : ∀ index key, operations.find index key ⦃ result => result = view index key ⦄
  reserve : ∀ index, operations.reserve_one index ⦃ result => view result.2 = view index ⦄
  record : ∀ index key table, operations.record index key table ⦃ updated =>
    view updated key = some table ∧ ∀ prior, prior ≠ key → view updated prior = view index prior ⦄

structure EntryLaws {Key Table : Type} (operations : registry.TableEntry Table Key)
    (demandOf : Table → Key) (initialized : Table → Prop) : Prop where
  reserve : ∀ tables, operations.reserve_one tables ⦃ result => result.2.val = tables.val ⦄
  empty : ∀ key, operations.empty key ⦃ table => demandOf table = key ∧ initialized table ⦄

def At {Key : Type} (view : Key → Option Usize) (demands : List Key) : Prop :=
  ∀ key table, view key = some table ↔ demands[table.val]? = some key

private theorem append_at {Key : Type} {demands : List Key} {key prior : Key} {index : Nat} :
    (demands ++ [key])[index]? = some prior ↔
      demands[index]? = some prior ∨ (index = demands.length ∧ prior = key) := by
  by_cases earlier : index < demands.length
  · rw [List.getElem?_append_left earlier]
    exact ⟨Or.inl, fun matched => matched.elim id (fun equal => False.elim (by omega))⟩
  · have past := Nat.le_of_not_gt earlier
    have outside : demands[index]? = none := List.getElem?_eq_none_iff.mpr past
    rw [outside, List.getElem?_append_right past]
    cases offset : (index - demands.length) with
    | zero =>
      have same : index = demands.length := by omega
      simp [same, eq_comm]
    | succ n =>
      have other : index ≠ demands.length := by omega
      simp [other]

theorem append_directory {Key : Type} {before after : Key → Option Usize} {demands : List Key}
    {key : Key} {table : Usize} (known : At before demands) (missing : before key = none)
    (assigned : after key = some table) (atEnd : table.val = demands.length)
    (retains : ∀ prior, prior ≠ key → after prior = before prior) :
    At after (demands ++ [key]) := by
  classical
  intro prior index
  rw [append_at]
  by_cases fresh : prior = key
  · subst prior
    have absent : demands[index.val]? ≠ some key := by
      intro present
      have found := (known key index).mpr present
      rw [missing] at found
      cases found
    rw [assigned]
    simp only [absent, false_or, and_true, Option.some.injEq]
    exact ⟨fun same => same ▸ atEnd, fun i => UScalar.val_eq_imp _ _ (atEnd.trans i.symm)⟩
  · rw [retains prior fresh, known prior index]
    simp [fresh]

def ResolvedAt {Key Table Index : Type} (view : Index → Key → Option Usize)
    (demandOf : Table → Key) (initialized : Table → Prop) (key : Key) (tables : Vec Table) (ids : Index)
    (activations : Usize) (ticket : U64) (out : Option registry.Resolved × Vec Table × Index) : Prop :=
  At (view out.2.2) (out.2.1.val.map demandOf) ∧
  match out.1 with
  | none => view ids key = none ∧ out.2.1.val = tables.val ∧ view out.2.2 = view ids
  | some (.Known table) => view ids key = some table ∧
      out.2.1.val = tables.val ∧ view out.2.2 = view ids
  | some (.Opened table owed) =>
    view ids key = none ∧ view out.2.2 key = some table ∧ table.val = tables.val.length ∧
      owed.val = activations.val + 1 ∧ ticket.val < U64.max ∧
      ∃ new, demandOf new = key ∧ initialized new ∧ out.2.1.val = tables.val ++ [new]

/-- The native demand allocator preserves the bijection between descriptors
and physical table IDs. A fresh allocation keeps every prior table and
reserves exactly one activation with an available ticket. -/
theorem demand_spec {Key Table Index : Type} (copy : core.marker.Copy Key)
    (entries : registry.TableEntry Table Key) (demandOf : Table → Key)
    (initialized : Table → Prop) (entry : EntryLaws entries demandOf initialized)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (key : Key) (tables : Vec Table) (ids : Index)
    (activations : Usize) (ticket : U64) (known : At (view ids) (tables.val.map demandOf)) :
    registry.demand copy entries directory key tables ids activations ticket ⦃ out =>
      ResolvedAt view demandOf initialized key tables ids activations ticket out ⦄ := by
  unfold registry.demand
  refine WP.spec_bind (maps.find ids key) ?_
  intro found exactRead
  cases found with
  | some table => exact (WP.spec_ok _).mpr ⟨known, exactRead.symm, rfl, rfl⟩
  | none =>
    simp only [lift, Std.bind_ok]
    have checked := Usize.checked_add_bv_spec activations 1#usize
    cases increment : activations.checked_add 1#usize with
    | none => exact (WP.spec_ok _).mpr ⟨known, exactRead.symm, rfl, rfl⟩
    | some owed =>
      rw [increment] at checked
      have one : owed.val = activations.val + 1 := by scalar_tac
      simp only
      split
      · exact (WP.spec_ok _).mpr ⟨known, exactRead.symm, rfl, rfl⟩
      · rename_i availableTicket
        have ticketBound : ticket.val < U64.max := by
          have inequivalent : ticket.val ≠ core.num.U64.MAX.val :=
            fun equal => availableTicket (UScalar.val_eq_imp _ _ equal)
          have maximum : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; decide
          rw [maximum] at inequivalent
          exact Nat.lt_of_le_of_ne (U64.max_eq ▸ U64.le_max ticket) inequivalent
        split
        · exact (WP.spec_ok _).mpr ⟨known, exactRead.symm, rfl, rfl⟩
        · rename_i availableTable
          have room : tables.val.length < Usize.max := by
            have unequal : tables.len.val ≠ core.num.Usize.MAX.val :=
              fun equal => availableTable (UScalar.val_eq_imp _ _ equal)
            scalar_tac
          refine WP.spec_bind (entry.reserve tables) ?_
          rintro ⟨tablesReserved, reservedTables⟩ retainedTables
          change reservedTables.val = tables.val at retainedTables
          change (if tablesReserved = true then _ else _) ⦃ out =>
            ResolvedAt view demandOf initialized key tables ids activations ticket out ⦄
          split
          · refine WP.spec_bind (maps.reserve ids) ?_
            rintro ⟨mapReserved, reservedIds⟩ retainedIds
            change view reservedIds = view ids at retainedIds
            change (if mapReserved = true then _ else _) ⦃ out =>
              ResolvedAt view demandOf initialized key tables ids activations ticket out ⦄
            split
            · step with entry.empty key as ⟨new, descriptor, initializedTable⟩
              step with maps.record reservedIds key tables.len as ⟨updated, issued, older⟩
              have spare : reservedTables.val.length < Usize.max := by rwa [retainedTables]
              step with Vec.push_spec reservedTables new spare as ⟨after, appended⟩
              have afterTables : after.val = tables.val ++ [new] := appended.trans (by rw [retainedTables])
              have newRegistry : At (view updated) (after.val.map demandOf) := by
                rw [afterTables, List.map_append, List.map_singleton, descriptor]
                exact append_directory known exactRead.symm issued (by simp) (by simpa [retainedIds] using older)
              exact ⟨newRegistry, exactRead.symm, issued, Vec.len_val _, one, ticketBound,
                new, descriptor, initializedTable, afterTables⟩
            · exact (WP.spec_ok _).mpr
                ⟨by simpa [retainedTables, retainedIds] using known, exactRead.symm, retainedTables, retainedIds⟩
          · exact (WP.spec_ok _).mpr ⟨by simpa [retainedTables] using known, exactRead.symm, retainedTables, rfl⟩

def ActivationAt {Key Table Index Work Queue : Type} (view : Index → Key → Option Usize)
    (demandOf : Table → Key) (initialized : Table → Prop) (key : Key)
    (tables : Vec Table) (ids : Index) (activations : Usize)
    (observe : Queue → List (queue.Ticketed Work)) (purpose : Work → Option Usize) (pending : Queue)
    (ticket : U64) (out : Option Usize × Vec Table × Index × Usize × Queue × U64) : Prop :=
  let (selected, installed, directory, owed, queued, issued) := out
  At (view directory) (installed.val.map demandOf) ∧
    match view ids key with
    | some table => selected = some table ∧ installed.val = tables.val ∧ view directory = view ids ∧
        owed = activations ∧ observe queued = observe pending ∧ issued = ticket
    | none =>
      match selected with
      | none => installed.val = tables.val ∧ view directory = view ids ∧
          owed = activations ∧ observe queued = observe pending ∧ issued = ticket
      | some table => view directory key = some table ∧ table.val = tables.val.length ∧
        (∃ new, demandOf new = key ∧ initialized new ∧ installed.val = tables.val ++ [new]) ∧
        owed.val = activations.val + 1 ∧ issued.val = ticket.val + 1 ∧
        ∃ work, purpose work = some table ∧ observe queued = observe pending ++ [⟨ticket, work⟩]

/-- Demand resolution and activation insertion are one native transition.
Reusing a table preserves its whole queue. A newly installed table gets
one activation under a fresh ticket. A failed admission installs nothing. -/
theorem demand_active_spec {Key Table Index Work Queue : Type} (copy : core.marker.Copy Key)
    (entries : registry.TableEntry Table Key) (demandOf : Table → Key)
    (initialized : Table → Prop) (entry : EntryLaws entries demandOf initialized)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (fifo : queue.Fifo Queue (queue.Ticketed Work)) (observe : Queue → List (queue.Ticketed Work))
    (fifoLaw : RuntimeQueue.FifoAt fifo observe) (key : Key) (tables : Vec Table)
    (ids : Index) (activations : Usize) (pending : Queue) (ticket : U64)
    (known : At (view ids) (tables.val.map demandOf)) :
    registry.demand_active copy entries directory build fifo key tables ids activations pending ticket ⦃ out =>
      ActivationAt view demandOf initialized key tables ids activations observe purpose pending ticket out ⦄ := by
  unfold registry.demand_active
  refine WP.spec_bind (demand_spec copy entries demandOf initialized entry directory view maps key tables
    ids activations ticket known) ?_
  rintro ⟨selected, installed, updated⟩ ⟨valid, receipt⟩
  cases selected with
  | none =>
    obtain ⟨missing, sameTables, sameRegistry⟩ := receipt
    exact (WP.spec_ok _).mpr ⟨valid, by simp [missing, sameTables, sameRegistry]⟩
  | some resolution =>
    cases resolution with
    | Known table =>
      obtain ⟨sameTable, sameTables, sameRegistry⟩ := receipt
      exact (WP.spec_ok _).mpr ⟨valid, by simp [sameTable, sameTables, sameRegistry]⟩
    | Opened table owed =>
      obtain ⟨missing, installedAt, fresh, increasedOwed, room, newTable⟩ := receipt
      step with activates table as ⟨work, projects⟩
      step with RuntimeQueue.schedule_spec fifo observe fifoLaw pending ticket work as ⟨next, queued, scheduled⟩
      cases next with
      | none =>
        have exhausted : U64.max < ticket.val + 1 := scheduled.1
        exact False.elim (by omega)
      | some issued =>
        have appended : observe queued = observe pending ++ [⟨ticket, work⟩] := scheduled.2
        refine (WP.spec_ok _).mpr ⟨valid, ?_⟩
        simp only [missing]
        exact ⟨installedAt, fresh, newTable, increasedOwed, scheduled.1, work, projects, appended⟩

/-- A table slot that becomes occupied in the native registry transition
receives the activation just appended to the actual queue. -/
theorem new_table_queues_activation {Key Table Index Work Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {key : Key} {tables installed : Vec Table} {ids updated : Index} {owed owedAfter : Usize}
    {observe : Queue → List (queue.Ticketed Work)} {purpose : Work → Option Usize}
    {pending queued : Queue} {ticket issued : U64} {selected : Option Usize}
    (receipt : ActivationAt view demandOf initialized key tables ids owed observe purpose pending ticket
      (selected, installed, updated, owedAfter, queued, issued))
    {table : Usize} {entry : Table} (missing : tables.val[table.val]? = none)
    (present : installed.val[table.val]? = some entry) :
    ∃ work, purpose work = some table ∧ observe queued = observe pending ++ [⟨ticket, work⟩] := by
  cases found : view ids key with
  | some prior =>
    simp only [ActivationAt, found] at receipt
    rw [receipt.2.2.1, missing] at present
    contradiction
  | none =>
    cases selected with
    | none =>
      simp only [ActivationAt, found] at receipt
      rw [receipt.2.1, missing] at present
      contradiction
    | some created =>
      simp only [ActivationAt, found] at receipt
      obtain ⟨_, fresh, ⟨new, _, _, appended⟩, _, _, work, activation, scheduled⟩ := receipt.2
      have index : table.val = tables.val.length := by
        have outside := List.getElem?_eq_none_iff.mp missing
        have inside := (List.getElem?_eq_some_iff.mp present).1
        rw [appended, List.length_append, List.length_singleton] at inside
        omega
      obtain rfl : created = table := UScalar.eq_of_val_eq (fresh.trans index.symm)
      exact ⟨work, activation, scheduled⟩

open RuntimeDeliveryInvariant (RegistrationAgendaAt RegistrationServiceAt WakeWorkAt)
open RwLog.Runtime.DeliveryInvariant (Task)
open delivery (Consumer Reader)

structure ProgressPortAt {Table Row : Type} (ports : registry.TableReaders Table)
    (rowsOf : Table → List Row) (closedOf : Table → Bool) : Prop where
  retained : ∀ table, ports.retained table ⦃ count => count.val = (rowsOf table).length ⦄
  closed : ∀ table, ports.closed table ⦃ flag => flag = closedOf table ⦄

structure ReaderPortAt {Table Key Row : Type} (ports : registry.TableReaders Table)
    (demandOf : Table → Key) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → Vec (Reader Consumer)) : Prop extends ProgressPortAt ports rowsOf closedOf where
  readers : ∀ table, ports.readers_mut table ⦃ (readers, write) =>
    readers = readersOf table ∧ ∀ incoming,
      demandOf (write incoming) = demandOf table ∧ rowsOf (write incoming) = rowsOf table ∧
      closedOf (write incoming) = closedOf table ∧ readersOf (write incoming) = incoming ⦄

/-- The native payload read selects the row of one physical table. A
missing table or row returns none. -/
theorem retained_row_spec {Table Row : Type} (native : registry.TableRows Table Row)
    (rowsOf : Table → List Row)
    (read : ∀ table, native.rows table ⦃ rows => rows.val = rowsOf table ⦄)
    (tables : Slice Table) (source index : Usize) :
    registry.retained_row native tables source index ⦃ selected =>
      selected = (tables.val[source.val]?).bind (fun table => (rowsOf table)[index.val]?) ⦄ := by
  unfold registry.retained_row
  dsimp only
  split
  · have missing : tables.val[source.val]? = none := List.getElem?_eq_none_iff.mpr (by scalar_tac)
    simp [WP.spec_ok, missing]
  · have present : source.val < tables.val.length := by scalar_tac
    step with Slice.index_usize_spec tables source present as ⟨table, stored⟩
    have selected := List.getElem?_eq_some_iff.mpr ⟨present, stored.symm⟩
    step with read table as ⟨rows, physical⟩
    split
    · have missing : rows.val[index.val]? = none := List.getElem?_eq_none_iff.mpr (by scalar_tac)
      simp [WP.spec_ok, selected, ← physical, missing]
    · have inside : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index inside as ⟨row, saved⟩
      rw [selected, Option.bind_some, ← physical]
      exact (List.getElem?_eq_some_iff.mpr ⟨inside, saved.symm⟩).symm

/-- Root watches and local probes read both values from the selected entry. -/
theorem source_progress_spec {Table Row : Type} (ports : registry.TableReaders Table)
    (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (port : ProgressPortAt ports rowsOf closedOf) (tables : Slice Table) (source : Usize) :
    registry.source_progress ports tables source ⦃ out =>
      match out with
      | .Err error => error = .Invalid ∧ tables.val[source.val]? = none
      | .Ok (closed, count) => ∃ table, tables.val[source.val]? = some table ∧
          closed = closedOf table ∧ count.val = (rowsOf table).length ⦄ := by
  unfold registry.source_progress
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, List.getElem?_eq_none_iff.mpr (by scalar_tac)⟩
  · have inside : source.val < tables.val.length := by scalar_tac
    step with Slice.index_usize_spec tables source inside as ⟨table, read⟩
    step with port.closed table as ⟨flag, closed⟩
    step with port.retained table as ⟨count, retained⟩
    exact ⟨table, List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩, closed, retained⟩

/-- The receipt names the keyed producer and the newly appended cursor.
Other subscriptions retain their exact readers and producer identity. -/
structure SubscribedAt {Table Key Row : Type} (demandOf : Table → Key) (rowsOf : Table → List Row)
    (closedOf : Table → Bool) (readersOf : Table → Vec (Reader Consumer))
    (before after : List Table) (key : Key) (consumer : Consumer) (receipt : registry.Registration) : Prop where
  route : receipt.consumer = consumer
  selected : ∃ entry, after[receipt.source.val]? = some entry ∧ demandOf entry = key ∧
    (readersOf entry).val[receipt.reader.val]? = some ⟨consumer, 0#usize, decide (0 < receipt.retained.val)⟩ ∧
    receipt.retained.val = (rowsOf entry).length
  retained : ∀ (slot : Nat) old, before[slot]? = some old → ∃ current, after[slot]? = some current ∧
    demandOf current = demandOf old ∧ rowsOf current = rowsOf old ∧ closedOf current = closedOf old ∧
    (readersOf old).val <+: (readersOf current).val

private theorem ActivationAt.selected {Key Table Index Work Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {key : Key} {tables installed : Vec Table} {ids updated : Index} {owed owedAfter : Usize}
    {observe : Queue → List (queue.Ticketed Work)} {purpose : Work → Option Usize}
    {pending queued : Queue} {ticket issued : U64} {source : Usize}
    (activated : ActivationAt view demandOf initialized key tables ids owed observe purpose pending ticket
      (some source, installed, updated, owedAfter, queued, issued)) :
    tables.val <+: installed.val ∧ view updated key = some source := by
  cases found : view ids key with
  | none =>
    simp only [ActivationAt, found] at activated
    obtain ⟨_, named, _, ⟨new, _, _, appended⟩, _⟩ := activated
    exact ⟨⟨[new], appended.symm⟩, named⟩
  | some prior =>
    simp only [ActivationAt, found] at activated
    obtain ⟨_, same, written, directory, _⟩ := activated
    exact ⟨written.symm ▸ List.prefix_rfl, by rw [directory, found, same]⟩

private theorem ActivationAt.tables_prefix {Key Table Index Work Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {key : Key} {tables installed : Vec Table} {ids updated : Index} {owed owedAfter : Usize}
    {observe : Queue → List (queue.Ticketed Work)} {purpose : Work → Option Usize}
    {pending queued : Queue} {ticket issued : U64} {selected : Option Usize}
    (activated : ActivationAt view demandOf initialized key tables ids owed observe purpose pending ticket
      (selected, installed, updated, owedAfter, queued, issued)) :
    tables.val <+: installed.val := by
  cases selected with
  | some source => exact activated.selected.1
  | none =>
    cases found : view ids key with
    | some source =>
      simp only [ActivationAt, found] at activated
      cases activated.2.1
    | none =>
      simp only [ActivationAt, found] at activated
      rw [activated.2.1]

private theorem slot_kept {Table : Type} {before after : List Table} (keeps : before <+: after)
    {slot : Nat} {entry : Table} (stored : before[slot]? = some entry) : after[slot]? = some entry := by
  obtain ⟨tail, rfl⟩ := keeps
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1).trans stored

/-- The actual activation persists through a later registration refusal.
Reader writes preserve the physical projection of every installed slot. -/
def SubscriptionAgendaAt {Key Table Shape Index Work Queue : Type}
    (view : Index → Key → Option Usize) (demandOf : Table → Key) (initialized : Table → Prop)
    (shape : Table → Shape) (key : Key) (tables : Vec Table) (ids : Index) (outstanding : Outstanding)
    (observe : Queue → List (queue.Ticketed Work)) (purpose : Work → Option Usize)
    (project : Work → Option (Nat × Task)) (pending : Queue) (ticket : U64)
    (finalTables : Vec Table) (updated : Index) (finalDebt : Outstanding) (finalQueue : Queue) (finalTicket : U64) : Prop :=
  ∃ selected resolved activatedDebt queued issued,
    ActivationAt view demandOf initialized key tables ids outstanding.activations observe purpose pending ticket
      (selected, resolved, updated, activatedDebt, queued, issued) ∧
    finalTables.val.map shape = resolved.val.map shape ∧
    finalDebt = { outstanding with activations := activatedDebt, deliveries := finalDebt.deliveries } ∧
    match selected with
    | none => observe finalQueue = observe queued ∧ finalTicket = issued
    | some source => ∃ result, RegistrationAgendaAt observe project source queued issued result finalQueue finalTicket

private theorem SubscriptionAgendaAt.keeps_shape {Key Table Shape Index Work Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {shape : Table → Shape} {key : Key} {tables : Vec Table} {ids : Index} {outstanding : Outstanding}
    {observe : Queue → List (queue.Ticketed Work)} {purpose : Work → Option Usize}
    {project : Work → Option (Nat × Task)} {pending : Queue} {ticket : U64}
    {finalTables : Vec Table} {updated : Index} {finalDebt : Outstanding} {finalQueue : Queue} {finalTicket : U64}
    (receipt : SubscriptionAgendaAt view demandOf initialized shape key tables ids outstanding observe purpose
      project pending ticket finalTables updated finalDebt finalQueue finalTicket) :
    tables.val.map shape <+: finalTables.val.map shape := by
  obtain ⟨_, _, _, _, _, activated, matched, _⟩ := receipt
  rw [matched]
  exact activated.tables_prefix.map shape

/-- A physical table's reader array. Unallocated slots have no readers. -/
def readerList {Table : Type} (readersOf : Table → Vec (Reader Consumer))
    (tables : List Table) (source : Nat) : List (Reader Consumer) :=
  (tables[source]?.map fun table => (readersOf table).val).getD []

def initialReader (receipt : registry.Registration) : Reader Consumer :=
  ⟨receipt.consumer, 0#usize, decide (0 < receipt.retained.val)⟩

/-- An ordinary subscription makes exactly one reader slot present on
success. A refusal can keep the table activation, with no new readers. -/
def ReadersDelta {Table : Type} (readersOf : Table → Vec (Reader Consumer)) (before after : List Table)
    (outcome : core.result.Result registry.Registration delivery.DeliveryError) : Prop :=
  match outcome with
  | .Err _ => ∀ source, readerList readersOf after source = readerList readersOf before source
  | .Ok receipt =>
    receipt.reader.val = (readerList readersOf before receipt.source.val).length ∧
    ∀ source, readerList readersOf after source = readerList readersOf before source ++
      if source = receipt.source.val then [initialReader receipt] else []

/-- Each previously present reader cell is preserved verbatim. -/
theorem ReadersDelta.kept {Table : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome) {source cursor : Nat} {reader : Reader Consumer}
    (old : (readerList readersOf before source)[cursor]? = some reader) :
    (readerList readersOf after source)[cursor]? = some reader := by
  cases outcome with
  | Err error => rw [change source, old]
  | Ok receipt =>
    rw [change.2 source, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1, old]

/-- A formerly absent physical reader address can only be the exact
registration returned by a successful native subscription. -/
private theorem ReadersDelta.born {Table : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome) {source cursor : Nat} {reader : Reader Consumer}
    (absent : (readerList readersOf before source)[cursor]? = none)
    (present : (readerList readersOf after source)[cursor]? = some reader) :
    ∃ receipt, outcome = .Ok receipt ∧ source = receipt.source.val ∧ cursor = receipt.reader.val ∧
      reader = initialReader receipt := by
  cases outcome with
  | Err error => simp [change source, absent] at present
  | Ok receipt =>
    rw [change.2 source] at present
    by_cases selected : source = receipt.source.val
    · subst source
      rw [ite_eq_left rfl, append_at, absent] at present
      rcases present with impossible | ⟨cursorAt, exactReader⟩
      · cases impossible
      · exact ⟨receipt, rfl, rfl, cursorAt.trans change.1.symm, exactReader⟩
    · simp [selected, absent] at present

def projectedSlot {Table Value : Type} (project : Consumer → Option Value)
    (readersOf : Table → Vec (Reader Consumer)) (tables : List Table) (source cursor : Nat) : Option Value :=
  (readerList readersOf tables source)[cursor]?.bind fun reader => project reader.route

def forwardSlot {Table : Type} (readersOf : Table → Vec (Reader Consumer))
    (tables : List Table) (source cursor : Nat) : Option Usize :=
  projectedSlot (fun consumer => match consumer with | .Forward target => some target | _ => none)
    readersOf tables source cursor

/-- A new projected slot is the exact successful native registration.
Cursor state is irrelevant to the consumer projection. -/
theorem ReadersDelta.projected_split {Table Value : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome) (project : Consumer → Option Value)
    {source cursor : Nat} {value : Value}
    (present : projectedSlot project readersOf after source cursor = some value) :
    projectedSlot project readersOf before source cursor = some value ∨
    ∃ receipt, outcome = .Ok receipt ∧ source = receipt.source.val ∧ cursor = receipt.reader.val ∧
      project receipt.consumer = some value := by
  unfold projectedSlot at present ⊢
  cases old : (readerList readersOf before source)[cursor]? with
  | some prior =>
    rw [change.kept old] at present
    exact .inl present
  | none =>
    cases current : (readerList readersOf after source)[cursor]? with
    | none => simp [current] at present
    | some reader =>
      rw [current, Option.bind_some] at present
      obtain ⟨receipt, result, sourceAt, cursorAt, rfl⟩ := change.born old current
      exact .inr ⟨receipt, result, sourceAt, cursorAt, present⟩

theorem ReadersDelta.projected_slots {Table Value : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome) (project : Consumer → Option Value)
    (other : ∀ receipt, outcome = .Ok receipt → project receipt.consumer = none)
    (source cursor : Nat) :
    projectedSlot project readersOf after source cursor = projectedSlot project readersOf before source cursor := by
  unfold projectedSlot
  cases old : (readerList readersOf before source)[cursor]? with
  | some prior => rw [change.kept old]
  | none =>
    cases added : (readerList readersOf after source)[cursor]? with
    | none => rfl
    | some fresh =>
      obtain ⟨receipt, observed, _, _, rfl⟩ := change.born old added
      exact other receipt observed

/-- A newly appended reader outside Forward keeps that projection fixed. -/
theorem ReadersDelta.forward_slots {Table : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome)
    (other : ∀ receipt, outcome = .Ok receipt → ∀ target, receipt.consumer ≠ .Forward target)
    (source cursor : Nat) :
    forwardSlot readersOf after source cursor = forwardSlot readersOf before source cursor := by
  apply change.projected_slots _ _ source cursor
  intro receipt registered
  cases route : receipt.consumer with
  | Forward target => exact (other receipt registered target route).elim
  | Transport _ _ _ | Hide _ _ | JoinLeft _ | JoinRight _ | Probe _ => rfl

/-- A new Forward target determines the exact successful receipt. -/
theorem ReadersDelta.forward_born {Table : Type} {readersOf : Table → Vec (Reader Consumer)}
    {before after : List Table} {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (change : ReadersDelta readersOf before after outcome) {source cursor : Nat} {target : Usize}
    (absent : forwardSlot readersOf before source cursor = none)
    (present : forwardSlot readersOf after source cursor = some target) :
    ∃ receipt, outcome = .Ok receipt ∧ source = receipt.source.val ∧ cursor = receipt.reader.val ∧
      receipt.consumer = .Forward target := by
  rcases change.projected_split _ present with old | ⟨receipt, result, sourceAt, cursorAt, selected⟩
  · change forwardSlot readersOf before source cursor = some target at old
    rw [absent] at old
    cases old
  · refine ⟨receipt, result, sourceAt, cursorAt, ?_⟩
    cases route : receipt.consumer with
    | Forward actual => simpa [route] using selected
    | Transport _ _ _ | Hide _ _ | JoinLeft _ | JoinRight _ | Probe _ => simp [route] at selected

private theorem readerList_set {Table : Type} (readersOf : Table → Vec (Reader Consumer))
    {tables : List Table} {source : Nat} {before : Table} (stored : tables[source]? = some before)
    (after : Table) (slot : Nat) :
    readerList readersOf (tables.set source after) slot =
      if slot = source then (readersOf after).val else readerList readersOf tables slot := by
  unfold readerList
  by_cases same : slot = source
  · subst slot
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stored).1]
  · simp [same, List.getElem?_set_ne (Ne.symm same)]

/-- Demand allocation can append a pristine table, so it leaves every
physical reader array projection unchanged. -/
private theorem ActivationAt.readerLists {Key Table Index Work Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {key : Key} {tables installed : Vec Table} {ids updated : Index} {owed owedAfter : Usize}
    {observe : Queue → List (queue.Ticketed Work)} {purpose : Work → Option Usize}
    {pending queued : Queue} {ticket issued : U64} {selected : Option Usize}
    (activated : ActivationAt view demandOf initialized key tables ids owed observe purpose pending ticket
      (selected, installed, updated, owedAfter, queued, issued))
    (readersOf : Table → Vec (Reader Consumer)) (pristine : ∀ table, initialized table → (readersOf table).val = [])
    (slot : Nat) : readerList readersOf installed.val slot = readerList readersOf tables.val slot := by
  cases found : view ids key with
  | some table =>
    simp only [ActivationAt, found] at activated
    rw [activated.2.2.1]
  | none =>
    cases selected with
    | none =>
      simp only [ActivationAt, found] at activated
      rw [activated.2.1]
    | some source =>
      simp only [ActivationAt, found] at activated
      obtain ⟨_, _, _, ⟨fresh, _, freshInit, appended⟩, _⟩ := activated
      unfold readerList
      rw [appended, List.getElem?_append]
      split
      · rfl
      · rename_i past
        rw [List.getElem?_eq_none_iff.mpr (by omega : tables.val.length ≤ slot)]
        cases slot - tables.val.length with
        | zero => simp [pristine fresh freshInit]
        | succ n => simp

/-- The native subscription selects the table in the live keyed index.
It keeps all old producer observations and carries both the activation
and delivery receipts through the write to the selected reader array. -/
private theorem subscribe_full_spec {Key Table Row Index Work Queue Shape : Type}
    (copy : core.marker.Copy Key) (entries : registry.TableEntry Table Key) (ports : registry.TableReaders Table)
    (demandOf : Table → Key) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → Vec (Reader Consumer)) (initialized : Table → Prop)
    (entry : EntryLaws entries demandOf initialized)
    (port : ReaderPortAt ports demandOf rowsOf closedOf readersOf)
    (shape : Table → Shape)
    (shapeRead : ∀ table, ports.readers_mut table ⦃ (_, write) =>
      ∀ incoming, shape (write incoming) = shape table ⦄)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (deliveryWork : delivery.DeliveryWork Work) (project : Work → Option (Nat × Task))
    (dispatch : WakeWorkAt deliveryWork project) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (observe : Queue → List (queue.Ticketed Work)) (fifoLaw : RuntimeQueue.FifoAt fifo observe)
    (key : Key) (consumer : Consumer) (tables : Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (ticket : U64)
    (known : At (view ids) (tables.val.map demandOf)) :
    registry.subscribe copy entries ports directory build deliveryWork fifo key consumer tables ids outstanding
      pending ticket ⦃ (outcome, finalTables, finalIds, finalDebt, finalQueue, finalTicket) =>
      ((At (view finalIds) (finalTables.val.map demandOf) ∧
      (match outcome with
      | .Err _ => True
      | .Ok receipt =>
        SubscribedAt demandOf rowsOf closedOf readersOf tables.val finalTables.val key consumer receipt ∧
        ∃ resolved before after catchup queued issued,
          ActivationAt view demandOf initialized key tables ids outstanding.activations observe purpose pending ticket
            (some receipt.source, resolved, finalIds, finalDebt.activations, queued, issued) ∧
          resolved.val[receipt.source.val]? = some before ∧
          finalTables.val = resolved.val.set receipt.source.val after ∧
          RegistrationServiceAt (readersOf before) receipt.retained receipt.source consumer outstanding.deliveries
            observe project queued issued (.Ok catchup, readersOf after, finalDebt.deliveries, finalQueue, finalTicket) ∧
          receipt.reader = catchup.reader ∧
          finalDebt = { outstanding with activations := finalDebt.activations, deliveries := finalDebt.deliveries })) ∧
      SubscriptionAgendaAt view demandOf initialized shape key tables ids outstanding observe purpose project pending ticket
        finalTables finalIds finalDebt finalQueue finalTicket) ∧
      ((∀ table, initialized table → (readersOf table).val = []) →
        ReadersDelta readersOf tables.val finalTables.val outcome) ⦄ := by
  unfold registry.subscribe
  step with demand_active_spec copy entries demandOf initialized entry directory view maps build purpose activates
    fifo observe fifoLaw key tables ids outstanding.activations pending ticket known as
    ⟨selected, resolved, updated, activatedDebt, queued, issued, activation⟩
  cases selected with
  | none =>
    exact (WP.spec_ok _).mpr ⟨activation.1, trivial,
      ⟨none, resolved, activatedDebt, queued, issued, activation, rfl, rfl, rfl, rfl⟩,
      fun pristine slot => activation.readerLists readersOf pristine slot⟩
  | some source =>
    obtain ⟨priorTables, keyed⟩ := activation.selected
    have keyAt := (activation.1 key source).mp keyed
    have ⟨table, saved, named⟩ : ∃ table, resolved.val[source.val]? = some table ∧ demandOf table = key := by
      rw [List.getElem?_map] at keyAt
      cases atSource : resolved.val[source.val]? with
      | none => simp [atSource] at keyAt
      | some table => exact ⟨table, rfl, Option.some.inj (by simpa [atSource] using keyAt)⟩
    have inside := (List.getElem?_eq_some_iff.mp saved).1
    have present : ¬ source ≥ Vec.len resolved := by scalar_tac
    simp only [ite_eq_right present]
    step with Vec.index_mut_usize_spec resolved source inside as ⟨raw, put, read, written⟩
    rw [read, (List.getElem?_eq_some_iff.mp saved).2]
    step with port.retained table as ⟨retained, count⟩
    step with WP.spec_and (port.readers table) (shapeRead table) as ⟨current, write, readers, frame, keepsShape⟩
    subst current
    step with RuntimeDeliveryInvariant.register_active_with_agenda_spec deliveryWork project dispatch fifo observe fifoLaw
      (readersOf table) retained source consumer outstanding.deliveries queued issued as
      ⟨outcome, installed, newDebt, finalQueue, finalTicket, registration, agenda⟩
    obtain ⟨keptKey, keptRows, keptClosed, newReaders⟩ := frame installed
    have setAt : (put (write installed)).val = resolved.val.set source.val (write installed) := by
      rw [written]
      exact Vec.set_val_eq _ _ _
    have mapFrame {Value : Type} (read : Table → Value) (unchanged : read (write installed) = read table) :
        (put (write installed)).val.map read = resolved.val.map read := by
      have mapAt : (resolved.val.map read)[source.val]? = some (read table) := by
        rw [List.getElem?_map, saved]
        rfl
      rw [setAt, List.map_set, unchanged, ← (List.getElem?_eq_some_iff.mp mapAt).2,
        List.set_getElem_self (List.getElem?_eq_some_iff.mp mapAt).1]
    have registry : At (view updated) ((put (write installed)).val.map demandOf) :=
      (mapFrame demandOf keptKey).symm ▸ activation.1
    have physical := mapFrame shape (keepsShape installed)
    cases outcome with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
      refine ⟨registry, ⟨some source, resolved, activatedDebt, queued, issued, activation,
        physical, rfl, .Err error, agenda⟩, ?_⟩
      intro pristine slot
      have unchanged : installed.val = (readersOf table).val := registration.1
      rw [setAt, readerList_set readersOf saved, newReaders, unchanged]
      split
      · rename_i same
        subst slot
        simpa only [readerList, saved, Option.map_some, Option.getD_some] using
          activation.readerLists readersOf pristine source.val
      · exact activation.readerLists readersOf pristine slot
    | Ok catchup =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      refine ⟨registry,
        ⟨?_, resolved, table, write installed, catchup, queued, issued, activation, saved, setAt, ?_, rfl, rfl⟩,
        ⟨some source, resolved, activatedDebt, queued, issued, activation, physical, rfl, .Ok catchup, agenda⟩, ?_⟩
      · obtain ⟨position, _, armed, appended⟩ := registration.1
        have cursor : (readersOf (write installed)).val[catchup.reader.val]? =
            some ⟨consumer, 0#usize, decide (0 < retained.val)⟩ := by
          rw [newReaders, appended, position, List.getElem?_concat_length, armed]
        have selected : (put (write installed)).val[source.val]? = some (write installed) := by
          rw [setAt, List.getElem?_set_self inside]
        refine ⟨rfl, ⟨write installed, selected, keptKey.trans named, cursor, count.trans (congrArg List.length keptRows.symm)⟩, ?_⟩
        intro slot old oldAt
        have resolution := slot_kept priorTables oldAt
        by_cases same : slot = source.val
        · subst slot
          have sameOld : old = table := Option.some.inj (resolution.symm.trans saved)
          subst old
          exact ⟨write installed, selected, keptKey, keptRows, keptClosed,
            ⟨_, by rw [newReaders, appended]⟩⟩
        · exact ⟨old, by rw [setAt, List.getElem?_set_ne (Ne.symm same), resolution], rfl, rfl, rfl, List.prefix_rfl⟩
      · simpa only [newReaders] using registration
      · intro pristine
        obtain ⟨position, _, armed, appended⟩ := registration.1
        have prior : (readersOf table).val = readerList readersOf tables.val source.val := by
          simpa only [readerList, saved, Option.map_some, Option.getD_some] using
            activation.readerLists readersOf pristine source.val
        refine ⟨position.trans (congrArg List.length prior), ?_⟩
        intro slot
        rw [setAt, readerList_set readersOf saved, newReaders, appended, armed]
        by_cases same : slot = source.val
        · subst slot
          rw [ite_eq_left rfl, ite_eq_left rfl, prior]
          rfl
        · rw [ite_eq_right same, ite_eq_right same, List.append_nil]
          exact activation.readerLists readersOf pristine slot

/-- Select the keyed producer, preserving its native registration and
agenda receipts. This projection does not require pristine reader arrays. -/
theorem subscribe_with_agenda_spec {Key Table Row Index Work Queue Shape : Type}
    (copy : core.marker.Copy Key) (entries : registry.TableEntry Table Key) (ports : registry.TableReaders Table)
    (demandOf : Table → Key) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → Vec (Reader Consumer)) (initialized : Table → Prop)
    (entry : EntryLaws entries demandOf initialized)
    (port : ReaderPortAt ports demandOf rowsOf closedOf readersOf)
    (shape : Table → Shape)
    (shapeRead : ∀ table, ports.readers_mut table ⦃ (_, write) =>
      ∀ incoming, shape (write incoming) = shape table ⦄)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (deliveryWork : delivery.DeliveryWork Work) (project : Work → Option (Nat × Task))
    (dispatch : WakeWorkAt deliveryWork project) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (observe : Queue → List (queue.Ticketed Work)) (fifoLaw : RuntimeQueue.FifoAt fifo observe)
    (key : Key) (consumer : Consumer) (tables : Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (ticket : U64)
    (known : At (view ids) (tables.val.map demandOf)) :
    registry.subscribe copy entries ports directory build deliveryWork fifo key consumer tables ids outstanding
      pending ticket ⦃ (outcome, finalTables, finalIds, finalDebt, finalQueue, finalTicket) =>
      (At (view finalIds) (finalTables.val.map demandOf) ∧
      (match outcome with
      | .Err _ => True
      | .Ok receipt =>
        SubscribedAt demandOf rowsOf closedOf readersOf tables.val finalTables.val key consumer receipt ∧
        ∃ resolved before after catchup queued issued,
          ActivationAt view demandOf initialized key tables ids outstanding.activations observe purpose pending ticket
            (some receipt.source, resolved, finalIds, finalDebt.activations, queued, issued) ∧
          resolved.val[receipt.source.val]? = some before ∧
          finalTables.val = resolved.val.set receipt.source.val after ∧
          RegistrationServiceAt (readersOf before) receipt.retained receipt.source consumer outstanding.deliveries
            observe project queued issued (.Ok catchup, readersOf after, finalDebt.deliveries, finalQueue, finalTicket) ∧
          receipt.reader = catchup.reader ∧
          finalDebt = { outstanding with activations := finalDebt.activations, deliveries := finalDebt.deliveries })) ∧
      SubscriptionAgendaAt view demandOf initialized shape key tables ids outstanding observe purpose project pending ticket
        finalTables finalIds finalDebt finalQueue finalTicket ⦄ :=
  WP.spec_mono
    (subscribe_full_spec copy entries ports demandOf rowsOf closedOf readersOf initialized entry port
      shape shapeRead directory view maps build purpose activates deliveryWork project dispatch fifo observe fifoLaw
      key consumer tables ids outstanding pending ticket known)
    (fun _ receipt => receipt.1)

/-- A native subscription's reader footprint and append-only raw demands.
The table allocator's only reader-specific assumption is empty initial arrays. -/
theorem subscribe_readers_spec {Key Table Row Index Work Queue : Type}
    (copy : core.marker.Copy Key) (entries : registry.TableEntry Table Key) (ports : registry.TableReaders Table)
    (demandOf : Table → Key) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → Vec (Reader Consumer)) (initialized : Table → Prop)
    (entry : EntryLaws entries demandOf initialized)
    (port : ReaderPortAt ports demandOf rowsOf closedOf readersOf)
    (pristine : ∀ table, initialized table → (readersOf table).val = [])
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (deliveryWork : delivery.DeliveryWork Work) (project : Work → Option (Nat × Task))
    (dispatch : WakeWorkAt deliveryWork project) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (observe : Queue → List (queue.Ticketed Work)) (fifoLaw : RuntimeQueue.FifoAt fifo observe)
    (key : Key) (consumer : Consumer) (tables : Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (ticket : U64)
    (known : At (view ids) (tables.val.map demandOf)) :
    registry.subscribe copy entries ports directory build deliveryWork fifo key consumer tables ids outstanding
      pending ticket ⦃ (outcome, finalTables, _, _, _, _) =>
      ReadersDelta readersOf tables.val finalTables.val outcome ∧
      tables.val.map demandOf <+: finalTables.val.map demandOf ⦄ :=
  WP.spec_mono
    (subscribe_full_spec copy entries ports demandOf rowsOf closedOf readersOf initialized entry port
      demandOf (fun table =>
        WP.spec_mono (port.readers table) (fun _ receipt incoming => (receipt.2 incoming).1))
      directory view maps build purpose activates deliveryWork project dispatch fifo observe fifoLaw
      key consumer tables ids outstanding pending ticket known)
    (fun _ receipt => ⟨receipt.2 pristine, receipt.1.2.keeps_shape⟩)

/-- The native subscription selects the table in the live keyed index.
It keeps all old producer observations and carries both the activation
and delivery receipts through the write to the selected reader array. -/
theorem subscribe_spec {Key Table Row Index Work Queue : Type}
    (copy : core.marker.Copy Key) (entries : registry.TableEntry Table Key) (ports : registry.TableReaders Table)
    (demandOf : Table → Key) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → Vec (Reader Consumer)) (initialized : Table → Prop)
    (entry : EntryLaws entries demandOf initialized)
    (port : ReaderPortAt ports demandOf rowsOf closedOf readersOf)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (deliveryWork : delivery.DeliveryWork Work) (project : Work → Option (Nat × Task))
    (dispatch : WakeWorkAt deliveryWork project) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (observe : Queue → List (queue.Ticketed Work)) (fifoLaw : RuntimeQueue.FifoAt fifo observe)
    (key : Key) (consumer : Consumer) (tables : Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (ticket : U64)
    (known : At (view ids) (tables.val.map demandOf)) :
    registry.subscribe copy entries ports directory build deliveryWork fifo key consumer tables ids outstanding
      pending ticket ⦃ (outcome, finalTables, finalIds, finalDebt, finalQueue, finalTicket) =>
      At (view finalIds) (finalTables.val.map demandOf) ∧
      match outcome with
      | .Err _ => True
      | .Ok receipt =>
        SubscribedAt demandOf rowsOf closedOf readersOf tables.val finalTables.val key consumer receipt ∧
        ∃ resolved before after catchup queued issued,
          ActivationAt view demandOf initialized key tables ids outstanding.activations observe purpose pending ticket
            (some receipt.source, resolved, finalIds, finalDebt.activations, queued, issued) ∧
          resolved.val[receipt.source.val]? = some before ∧
          finalTables.val = resolved.val.set receipt.source.val after ∧
          RegistrationServiceAt (readersOf before) receipt.retained receipt.source consumer outstanding.deliveries
            observe project queued issued (.Ok catchup, readersOf after, finalDebt.deliveries, finalQueue, finalTicket) ∧
          receipt.reader = catchup.reader ∧
          finalDebt = { outstanding with activations := finalDebt.activations, deliveries := finalDebt.deliveries } ⦄ :=
  WP.spec_mono
    (subscribe_with_agenda_spec copy entries ports demandOf rowsOf closedOf readersOf initialized entry port
      (fun _ => ()) (fun table => WP.spec_mono (port.readers table) (fun _ _ _ => rfl))
      directory view maps build purpose activates deliveryWork project dispatch fifo observe fifoLaw
      key consumer tables ids outstanding pending ticket known)
    (fun _ receipt => receipt.1)

end RwLogVerified.RuntimeRegistry
