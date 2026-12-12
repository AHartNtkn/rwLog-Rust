import RwLogVerified.RuntimeQueue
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

/-- The initial source demand gets table zero and one activation, or
leaves the fresh registry and queue empty on capacity failure. -/
theorem first_demand_spec {Key Table Index Work Queue : Type} (copy : core.marker.Copy Key)
    (entries : registry.TableEntry Table Key) (demandOf : Table → Key)
    (initialized : Table → Prop) (entry : EntryLaws entries demandOf initialized)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (fifo : queue.Fifo Queue (queue.Ticketed Work)) (observe : Queue → List (queue.Ticketed Work))
    (fifoLaw : RuntimeQueue.FifoAt fifo observe) (key : Key)
    (ids : Index) (missing : ∀ prior, view ids prior = none) (pending : Queue) (vacant : observe pending = []) :
    registry.demand_active copy entries directory build fifo key (Vec.new Table) ids 0#usize pending 0#u64 ⦃
        (result, installed, updated, owed, queued, issued) =>
      match result with
      | none => installed.val = [] ∧ observe queued = [] ∧ owed = 0#usize ∧ issued = 0#u64
      | some root => root.val = 0 ∧ installed.val.map demandOf = [key] ∧ view updated key = some root ∧
          owed.val = 1 ∧ issued.val = 1 ∧ (observe queued).map (fun task => purpose task.work) = [some root] ∧
          ∀ table ∈ installed.val, initialized table ⦄ := by
  have initial : At (view ids) ((Vec.new Table).val.map demandOf) := by simp [At, missing, Vec.new]
  apply WP.spec_mono (demand_active_spec copy entries demandOf initialized entry directory view maps build purpose
    activates fifo observe fifoLaw key (Vec.new Table) ids 0#usize pending 0#u64 initial)
  rintro ⟨result, installed, updated, owed, queued, issued⟩ ready
  unfold ActivationAt at ready
  simp only [missing] at ready
  cases result with
  | none =>
    obtain ⟨sameTables, _, sameOwed, sameQueue, sameTicket⟩ := ready.2
    exact ⟨by simpa [Vec.new] using sameTables, sameQueue.trans vacant, sameOwed, sameTicket⟩
  | some root =>
    obtain ⟨found, first, ⟨new, descriptor, ready, written⟩, madeOwed, advanced, work, purposeAt, scheduled⟩ :=
      ready.2
    change installed.val = (Vec.new Table).val ++ [new] at written
    exact ⟨by simpa [Vec.new] using first, by simp [Vec.new, written, descriptor], found,
      by simpa using madeOwed, by simpa using advanced, by simp [scheduled, vacant, purposeAt],
      by simpa [Vec.new, written] using ready⟩

end RwLogVerified.RuntimeRegistry
