import RwLogVerified.RuntimeConsume

/-! A subscription can allocate a producer before its reader is admitted.
The exact native queue deltas retain that activation on later errors. -/

namespace RwLogVerified.RuntimeSubscription

open Aeneas Aeneas.Std rwlog_agenda alloc.vec
open RuntimeConsume (Frame IsKernelTicket IsReductionTicket NoKernel NoReduction PublishDelta StorageAt Work rowWork)
open RuntimeDeliveryInvariant (RegistrationAgendaAt WakeWorkAt)
open RuntimeProducer (ProbeAgendaAt ProbeSubscribedAt ServiceView queuedFor workOwner)
open RuntimeRegistry (ActivationAt At EntryLaws MapLaws ReaderPortAt SubscribedAt SubscriptionAgendaAt)
open RuntimeQueue (Contiguous)
open RwLog.Runtime.DeliveryInvariant (Task)
open queue (Ticketed)

/-- Existing table keys and tickets retain their indices. Every newly
occupied slot has exactly one activation number in the appended suffix,
and every activation in that suffix belongs to a newly occupied slot. -/
structure BirthDelta {Demand Job Publish Reduce Key : Type}
    (oldKeys newKeys : List Demand)
    (oldQueue newQueue : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop where
  keeps : oldKeys <+: newKeys
  agenda : ∃ suffix, newQueue = oldQueue ++ suffix ∧
    (∀ (slot : Usize) key, oldKeys[slot.val]? = none → newKeys[slot.val]? = some key →
      ∃ id : U64, (⟨id, .Activate slot⟩ : Ticketed _) ∈ suffix) ∧
    (∀ (id : U64) (slot : Usize), (⟨id, .Activate slot⟩ : Ticketed _) ∈ suffix →
      oldKeys[slot.val]? = none ∧ ∃ key, newKeys[slot.val]? = some key) ∧
    (∀ (slot : Usize) (id another : U64), (⟨id, .Activate slot⟩ : Ticketed _) ∈ suffix →
      (⟨another, .Activate slot⟩ : Ticketed _) ∈ suffix → id = another)

namespace BirthDelta

variable {Demand Job Publish Reduce Key : Type} {oldKeys middleKeys newKeys : List Demand}
  {oldQueue middleQueue newQueue : List (Ticketed (producer.Work Job Publish Reduce Key))}

private theorem retains {A : Type} {old new : List A} (prefixes : old <+: new)
    {slot : Nat} {key : A} (stored : old[slot]? = some key) : new[slot]? = some key := by
  obtain ⟨suffix, appended⟩ := prefixes
  rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]

private theorem absent_before {A : Type} {old new : List A} (prefixes : old <+: new)
    {slot : Nat} (missing : new[slot]? = none) : old[slot]? = none := by
  cases found : old[slot]? with
  | none => rfl
  | some key =>
    have kept := retains prefixes found
    rw [missing] at kept
    cases kept

theorem of_no_births {suffix : List (Ticketed (producer.Work Job Publish Reduce Key))}
    (sameKeys : newKeys = oldKeys) (queued : newQueue = oldQueue ++ suffix)
    (noActivate : ∀ (id : U64) (slot : Usize), (⟨id, .Activate slot⟩ : Ticketed _) ∉ suffix) :
    BirthDelta oldKeys newKeys oldQueue newQueue := by
  subst newKeys
  refine ⟨List.prefix_rfl, suffix, queued, ?_, ?_, ?_⟩
  · intro slot key missing present
    simp [missing] at present
  · exact fun id slot found => (noActivate id slot found).elim
  · exact fun slot id _ found _ => (noActivate id slot found).elim

theorem of_quiet (sameKeys : newKeys = oldKeys)
    (queue : RuntimeConsume.QuietQueue oldQueue newQueue) :
    BirthDelta oldKeys newKeys oldQueue newQueue := by
  obtain ⟨_, appended, excluded⟩ := queue
  exact of_no_births sameKeys appended excluded

theorem stable (sameKeys : newKeys = oldKeys) (sameQueue : newQueue = oldQueue) :
    BirthDelta oldKeys newKeys oldQueue newQueue :=
  .of_no_births (suffix := []) sameKeys (by simpa using sameQueue) (by simp)

theorem trans (early : BirthDelta oldKeys middleKeys oldQueue middleQueue)
    (late : BirthDelta middleKeys newKeys middleQueue newQueue) :
    BirthDelta oldKeys newKeys oldQueue newQueue := by
  obtain ⟨first, appended, forward, backward, unique⟩ := early.agenda
  obtain ⟨last, appendedLater, forwardLater, backwardLater, uniqueLater⟩ := late.agenda
  refine ⟨early.keeps.trans late.keeps, first ++ last, by rw [appendedLater, appended, List.append_assoc], ?_, ?_, ?_⟩
  · intro slot key missing present
    cases stored : middleKeys[slot.val]? with
    | none =>
      obtain ⟨id, replied⟩ := forwardLater slot key stored present
      exact ⟨id, List.mem_append_right _ replied⟩
    | some prior =>
      obtain ⟨id, replied⟩ := forward slot prior missing stored
      exact ⟨id, List.mem_append_left _ replied⟩
  · intro id slot found
    rcases List.mem_append.mp found with older | newer
    · obtain ⟨missing, key, stored⟩ := backward id slot older
      exact ⟨missing, key, retains late.keeps stored⟩
    · obtain ⟨missing, key, stored⟩ := backwardLater id slot newer
      exact ⟨absent_before early.keeps missing, key, stored⟩
  · intro slot id another a b
    rcases List.mem_append.mp a with earlyA | lateA <;> rcases List.mem_append.mp b with earlyB | lateB
    · exact unique slot id another earlyA earlyB
    · obtain ⟨_, key, present⟩ := backward id slot earlyA
      rw [(backwardLater another slot lateB).1] at present
      cases present
    · obtain ⟨_, key, present⟩ := backward another slot earlyB
      rw [(backwardLater id slot lateA).1] at present
      cases present
    · exact uniqueLater slot id another lateA lateB

end BirthDelta

/-- Every resume-activation ticket in the resulting queue already had
the same number and payload in the prior queue. -/
def NoResume {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop :=
  ∀ (ticket : U64) (target instruction : Usize),
    (⟨ticket, .ResumeActivation target instruction⟩ : Ticketed _) ∈ after →
      (⟨ticket, .ResumeActivation target instruction⟩ : Ticketed _) ∈ before

theorem NoResume.stable {Job Publish Reduce Key : Type}
    {before after : List (Ticketed (producer.Work Job Publish Reduce Key))}
    (same : after = before) : NoResume before after := by
  subst after
  exact fun _ _ _ present => present

theorem NoResume.trans {Job Publish Reduce Key : Type}
    {before middle after : List (Ticketed (producer.Work Job Publish Reduce Key))}
    (early : NoResume before middle) (late : NoResume middle after) : NoResume before after :=
  fun ticket target instruction found => early ticket target instruction (late ticket target instruction found)

theorem NoResume.append {Job Publish Reduce Key : Type}
    {before after : List (Ticketed (producer.Work Job Publish Reduce Key))}
    {ticket : U64} {work : producer.Work Job Publish Reduce Key}
    (queue : after = before ++ [⟨ticket, work⟩])
    (other : ∀ target instruction, work ≠ .ResumeActivation target instruction) : NoResume before after := by
  intro issued target instruction present
  rw [queue] at present
  rcases List.mem_append.mp present with old | added
  · exact old
  · exact (other _ _ (congrArg Ticketed.work (List.mem_singleton.mp added)).symm).elim

/-- Every newly appended ticket is neither a kernel nor a reduction. -/
abbrev NoKernelOrReduction {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop :=
  RuntimeQueue.NewTickets before after (fun ticket => ¬ (IsKernelTicket ticket ∨ IsReductionTicket ticket))

namespace NoKernelOrReduction

variable {Job Publish Reduce Key : Type}
  {before after : List (Ticketed (producer.Work Job Publish Reduce Key))}

theorem noKernel (progress : NoKernelOrReduction before after) : NoKernel before after :=
  progress.mono (fun _ excluded kernel => excluded (.inl kernel))

theorem noReduction (progress : NoKernelOrReduction before after) : NoReduction before after :=
  progress.mono (fun _ excluded reduction => excluded (.inr reduction))

end NoKernelOrReduction

private theorem unowned_no_kernel_or_reduction {Job Publish Reduce Key : Type}
    {suffix : List (Ticketed (producer.Work Job Publish Reduce Key))}
    (unowned : ∀ target, queuedFor workOwner target suffix = 0)
    {ticket : Ticketed (producer.Work Job Publish Reduce Key)} (present : ticket ∈ suffix) :
    ¬ (IsKernelTicket ticket ∨ IsReductionTicket ticket) := by
  rintro (⟨target, _, _, _, work⟩ | ⟨target, _, work⟩)
  all_goals exact List.countP_eq_zero.mp (unowned target) _ present (by simp [work, workOwner])

private def activationTarget {Job Publish Reduce Key : Type} : producer.Work Job Publish Reduce Key → Option Usize
  | .Activate table => some table
  | _ => none

private theorem activation_exact {Job Publish Reduce Key : Type} {work : producer.Work Job Publish Reduce Key}
    {table : Usize} (selected : activationTarget work = some table) : work = .Activate table := by
  cases work <;> simp_all [activationTarget]

private def readerWork {Job Publish Reduce Key : Type} : producer.Work Job Publish Reduce Key → Option (Nat × Task)
  | .Consume source reader => some (source.val, .consume reader.val)
  | .Wake source next limit => some (source.val, .wake next.val limit.val)
  | _ => none

private theorem consume_unowned {Job Publish Reduce Key : Type} {work : producer.Work Job Publish Reduce Key}
    {source reader : Nat} (selected : readerWork work = some (source, .consume reader)) : workOwner work = none := by
  cases work <;> simp_all [readerWork, workOwner]

/-- Exact agenda suffix, preserving the actual ticket numbers. -/
private structure AppendedAt {T : Type} (before after : List (Ticketed T)) (start stop : U64)
    (suffix : List (Ticketed T)) : Prop where
  queue : after = before ++ suffix
  frontier : Contiguous start.val stop.val suffix

private theorem AppendedAt.nil_at {T : Type} {before after : List (Ticketed T)} {start stop : U64}
    (queue : after = before) (frontier : stop = start) : AppendedAt before after start stop [] := by
  subst stop
  exact ⟨by simpa using queue, .empty _⟩

private theorem AppendedAt.one_at {T : Type} {before after : List (Ticketed T)} {start stop : U64} {work : T}
    (queue : after = before ++ [⟨start, work⟩]) (frontier : stop.val = start.val + 1) :
    AppendedAt before after start stop [⟨start, work⟩] := by
  refine ⟨queue, ?_⟩
  rw [frontier]
  exact .cons rfl (.empty _)

private theorem AppendedAt.concat {T : Type} {before staged after : List (Ticketed T)}
    {start middle stop : U64} {first second : List (Ticketed T)}
    (a : AppendedAt before staged start middle first) (b : AppendedAt staged after middle stop second) :
    AppendedAt before after start stop (first ++ second) :=
  ⟨by rw [b.queue, a.queue, List.append_assoc], a.frontier.concat b.frontier⟩

private def charge (cells : List producer.Producer) (target : Usize) : Nat :=
  ((cells[target.val]?).map (fun cell => cell.outstanding.val)).getD 0

private theorem fresh_charge {Job Publish Reduce Key : Type}
    (old : List producer.Producer) (fresh : producer.Producer) (source target : Usize) (ticket : U64)
    (atEnd : source.val = old.length) (initial : fresh.outstanding.val = 1) :
    charge (old ++ [fresh]) target =
      charge old target + queuedFor workOwner target
        ([⟨ticket, .Activate source⟩] : List (Ticketed (producer.Work Job Publish Reduce Key))) := by
  by_cases equal : target = source
  · subst target
    simp [charge, queuedFor, workOwner, atEnd, initial]
  · have notSource : source ≠ target := Ne.symm equal
    have kept : (old ++ [fresh])[target.val]? = old[target.val]? := by
      by_cases prior : target.val < old.length
      · exact List.getElem?_append_left prior
      · have greater : old.length < target.val := by
          have distinct : target.val ≠ source.val := fun same => equal (UScalar.eq_of_val_eq same)
          omega
        rw [List.getElem?_eq_none_iff.mpr (by simp; omega),
          List.getElem?_eq_none_iff.mpr (by omega)]
    simp [charge, kept, queuedFor, workOwner, notSource]

/-- The catch-up, if any, consists of one unowned consume ticket. -/
private theorem registration_suffix {Job Publish Reduce Key Queue : Type}
    {observe : Queue → List (Ticketed (producer.Work Job Publish Reduce Key))}
    {source : Usize} {queued after : Queue} {issued next : U64}
    {result : core.result.Result delivery.Registered delivery.DeliveryError}
    (receipt : RegistrationAgendaAt observe readerWork source queued issued result after next) :
    ∃ suffix, AppendedAt (observe queued) (observe after) issued next suffix ∧
      (∀ target, queuedFor workOwner target suffix = 0) ∧ NoResume (observe queued) (observe after) := by
  cases result with
  | Err _ => exact ⟨[], .nil_at receipt.1 receipt.2, fun _ => rfl, .stable receipt.1⟩
  | Ok reader =>
    by_cases armed : reader.queued = true
    · simp only [RegistrationAgendaAt, ite_eq_left armed] at receipt
      obtain ⟨work, projected, queue, nextTicket⟩ := receipt
      refine ⟨[⟨issued, work⟩], .one_at queue nextTicket, ?_, .append queue ?_⟩
      · intro target
        simp [queuedFor, consume_unowned projected]
      · intro target instruction same
        subst work
        simp [readerWork] at projected
    · simp only [RegistrationAgendaAt, ite_eq_right armed] at receipt
      exact ⟨[], .nil_at receipt.1 receipt.2, fun _ => rfl, .stable receipt.1⟩

private theorem notice_suffix {Job Publish Reduce Key Queue : Type}
    {observe : Queue → List (Ticketed (producer.Work Job Publish Reduce Key))}
    {target : Usize} {probe : Option completion.ComponentProbe} {queued after : Queue} {issued next : U64}
    (receipt : ProbeAgendaAt observe target probe queued issued after next) :
    ∃ suffix, AppendedAt (observe queued) (observe after) issued next suffix ∧
      (∀ table, queuedFor workOwner table suffix = 0) ∧ NoResume (observe queued) (observe after) := by
  rcases receipt with ⟨same, ticket⟩ | appended
  · exact ⟨[], .nil_at same ticket, fun _ => rfl, .stable same⟩
  · exact ⟨[⟨issued, .CheckClose target⟩], .one_at appended.2.1 appended.1, fun _ => rfl,
      .append appended.2.1 (by nofun)⟩

private theorem unowned_no_publications {Job Row Reduce Key : Type}
    {suffix : List (Ticketed (Work Job Row Reduce Key))}
    (unowned : ∀ target, queuedFor workOwner target suffix = 0)
    (ticket : U64) (target : Usize) (held : publication.RowPublication Row) :
    (⟨ticket, .Publish target held⟩ : Ticketed _) ∉ suffix := by
  intro present
  exact List.countP_eq_zero.mp (unowned target) _ present (by simp [workOwner])

/-- The registry appends at most one owned activation. Its count is the
new table's initialized charge, including when its reader is rejected. -/
private theorem activation_accounts {Job Publish Reduce Key Table Demand Index Queue : Type}
    {view : Index → Demand → Option Usize} {demandOf : Table → Demand} {initialized : Table → Prop}
    {key : Demand} {tables resolved : Vec Table} {ids updated : Index} {owed activated : Usize}
    {observe : Queue → List (Ticketed (producer.Work Job Publish Reduce Key))}
    {pending queued : Queue} {ticket issued : U64} {selected : Option Usize}
    (cell : Table → producer.Producer)
    (initial : ∀ table, initialized table → (cell table).outstanding.val = 1)
    (receipt : ActivationAt view demandOf initialized key tables ids owed observe activationTarget pending ticket
      (selected, resolved, updated, activated, queued, issued)) :
    ∃ suffix, AppendedAt (observe pending) (observe queued) ticket issued suffix ∧
      (∀ target, charge (resolved.val.map cell) target = charge (tables.val.map cell) target +
        queuedFor workOwner target suffix) ∧
      (activated.val = owed.val + if tables.val.length < resolved.val.length then 1 else 0) ∧
      (∀ (ticket : U64) (target : Usize) (held : Publish),
        (⟨ticket, .Publish target held⟩ : Ticketed _) ∉ suffix) ∧ NoResume (observe pending) (observe queued) ∧ NoKernelOrReduction (observe pending) (observe queued) := by
  cases found : view ids key with
  | some prior =>
    simp only [ActivationAt, found] at receipt
    obtain ⟨_, _, same, _, count, queue, frontier⟩ := receipt
    exact ⟨[], .nil_at queue frontier, by simp [same, queuedFor], by simp [same, count], by simp, .stable queue, .stable queue⟩
  | none =>
    cases selected with
    | none =>
      simp only [ActivationAt, found] at receipt
      obtain ⟨_, same, _, count, queue, frontier⟩ := receipt
      exact ⟨[], .nil_at queue frontier, by simp [same, queuedFor], by simp [same, count], by simp, .stable queue, .stable queue⟩
    | some source =>
      simp only [ActivationAt, found] at receipt
      obtain ⟨_, _, atEnd, ⟨table, _, ready, written⟩, count, frontier, scheduled, projected, queue⟩ := receipt
      have exactWork := activation_exact projected
      subst scheduled
      refine ⟨[⟨ticket, .Activate source⟩], .one_at queue frontier, ?_, ?_, ?_, .append queue (by nofun), .append queue ?_⟩
      · intro target
        rw [written, List.map_append, List.map_singleton]
        exact fresh_charge _ _ source target ticket (by simpa only [List.length_map] using atEnd) (initial table ready)
      · simp [written, count]
      · intro number target held present
        have same := congrArg Ticketed.work (List.mem_singleton.mp present)
        cases same
      · rintro (⟨_, _, _, _, impossible⟩ | ⟨_, _, impossible⟩) <;> cases impossible

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {Demand : Type}

/-- Connect the registry's physical table vector and directory to the
same storage, producer cells and allocation frontier used by the pump. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) (rows : S → List Row)
    (storage : StorageAt service pending) (Demand : Type) where
  Table : Type
  Index : Type
  tables : S → Vec Table
  ids : S → Index
  copy : core.marker.Copy Demand
  entry : registry.TableEntry Table Demand
  ports : registry.TableReaders Table
  directory : registry.DemandMap Index Demand
  demandOf : Table → Demand
  rowsOf : Table → List Row
  closedOf : Table → Bool
  readersOf : Table → Vec (delivery.Reader delivery.Consumer)
  initialized : Table → Prop
  entryLaw : EntryLaws entry demandOf initialized
  portsLaw : ReaderPortAt ports demandOf rowsOf closedOf readersOf
  mapping : Index → Demand → Option Usize
  maps : MapLaws directory mapping
  cellOf : Table → producer.Producer
  cells : ∀ state (td : Usize), storage.cell state td = ((tables state).val[td.val]?).map cellOf
  initialCell : ∀ table, initialized table → (cellOf table).outstanding.val = 1
  readerCell : ∀ table, ports.readers_mut table ⦃ (_, write) =>
    ∀ incoming, cellOf (write incoming) = cellOf table ⦄

variable {storage : StorageAt service pending}
private abbrev activationWork (Job Row Reduce Key : Type) :=
  producer.Work.Insts.Rwlog_agendaRegistryActivateWork Job (publication.RowPublication Row) Reduce Key
private abbrev deliveryWork (Job Row Reduce Key : Type) :=
  producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row) Reduce Key

def Readout.SubscribeAt (readout : Readout service pending first allocated rows storage Demand)
    (before after : S) (demand : Demand) (consumer : delivery.Consumer)
    (outcome : core.result.Result registry.Registration delivery.DeliveryError) : Prop :=
  registry.subscribe readout.copy readout.entry readout.ports readout.directory
    (activationWork Job Row Reduce Key) (deliveryWork Job Row Reduce Key) storage.fifo demand consumer
    (readout.tables before) (readout.ids before) (storage.debt before) (storage.storage before) (allocated before) =
    .ok (outcome, readout.tables after, readout.ids after, storage.debt after, storage.storage after, allocated after)

def Readout.ProbeAt (readout : Readout service pending first allocated rows storage Demand)
    (before after : S) (demand : Demand) (target : Usize)
    (outcome : core.result.Result registry.Registration delivery.DeliveryError) : Prop :=
  producer.subscribe_probe readout.copy readout.entry readout.ports readout.directory storage.fifo demand target
    (readout.tables before) (readout.ids before) (storage.debt before) (storage.storage before) (storage.probe before)
    (allocated before) = .ok (outcome, readout.tables after, readout.ids after, storage.debt after,
      storage.storage after, storage.probe after, allocated after)

def Readout.keys (readout : Readout service pending first allocated rows storage Demand) (state : S) : List Demand :=
  (readout.tables state).val.map readout.demandOf

private def Readout.birthShape (readout : Readout service pending first allocated rows storage Demand)
    (entry : readout.Table) : Demand × List Row × Bool × producer.Producer :=
  (readout.demandOf entry, readout.rowsOf entry, readout.closedOf entry, readout.cellOf entry)

private theorem Readout.reader_birth_shape (readout : Readout service pending first allocated rows storage Demand)
    (table : readout.Table) : readout.ports.readers_mut table ⦃ (_, write) =>
      ∀ incoming, readout.birthShape (write incoming) = readout.birthShape table ⦄ := by
  apply WP.spec_mono (WP.spec_and (readout.portsLaw.readers table) (readout.readerCell table))
  rintro ⟨_, write⟩ ⟨⟨_, registry⟩, cell⟩ incoming
  obtain ⟨demand, rows, closed, _⟩ := registry incoming
  simp [Readout.birthShape, demand, rows, closed, cell incoming]

/-- The allocation survives subsequent reader registration. The native
reader write may change the table value, but keeps its initialized shape. -/
structure Readout.FreshTable (readout : Readout service pending first allocated rows storage Demand)
    (before after : S) (demand : Demand) (slot : Usize) : Prop where
  index : slot.val = (readout.tables before).val.length
  missing : (readout.tables before).val[slot.val]? = none
  directoryBefore : readout.mapping (readout.ids before) demand = none
  directoryAfter : readout.mapping (readout.ids after) demand = some slot
  stored : ∃ current initial, (readout.tables after).val[slot.val]? = some current ∧
    readout.demandOf current = demand ∧ (readout.cellOf current).outstanding.val = 1 ∧
    readout.initialized initial ∧ readout.demandOf initial = demand ∧
    readout.rowsOf current = readout.rowsOf initial ∧ readout.closedOf current = readout.closedOf initial

/-- One subscription can allocate at most one slot. Its activation is
the first ticket appended by that callback, even if registration fails. -/
structure Readout.BirthReceipt (readout : Readout service pending first allocated rows storage Demand)
    (before after : S) (demand : Demand) : Prop where
  delta : BirthDelta (readout.keys before) (readout.keys after) (pending before) (pending after)
  oldSlots : ∀ (slot : Usize) old, (readout.tables before).val[slot.val]? = some old → ∃ current,
    (readout.tables after).val[slot.val]? = some current ∧ readout.demandOf current = readout.demandOf old ∧
    readout.rowsOf current = readout.rowsOf old ∧ readout.closedOf current = readout.closedOf old ∧
    readout.cellOf current = readout.cellOf old
  exactBirth : readout.keys after = readout.keys before ∨ ∃ (slot : Usize), ∃ suffix,
    readout.FreshTable before after demand slot ∧
    readout.keys after = readout.keys before ++ [demand] ∧
    pending after = pending before ++ (⟨allocated before, .Activate slot⟩ :: suffix) ∧
    Contiguous ((allocated before).val + 1) (allocated after).val suffix ∧
    ∀ (id : U64) (table : Usize), (⟨id, .Activate table⟩ : Ticketed _) ∉ suffix

def Readout.ActivationDelta (readout : Readout service pending first allocated rows storage Demand)
    (before after : S) : Prop :=
  (storage.debt after).activations.val = (storage.debt before).activations.val +
    if (readout.tables before).val.length < (readout.tables after).val.length then 1 else 0

private theorem Readout.physical_charge (readout : Readout service pending first allocated rows storage Demand)
    (state : S) (target : Usize) : rowWork service state target = charge ((readout.tables state).val.map readout.cellOf) target := by
  rw [rowWork, ← storage.counts, readout.cells, charge, List.getElem?_map]
  simp only [Option.map_map]
  rfl

private theorem Readout.effects (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {queuedAfter : storage.Queue} {issuedAfter : U64}
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (receipt : SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized readout.cellOf demand
      (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
      (storage.storage before) (allocated before) (readout.tables after) (readout.ids after) (storage.debt after)
      queuedAfter issuedAfter)
    (tail : ∃ suffix, AppendedAt (storage.entries queuedAfter) (storage.entries (storage.storage after)) issuedAfter
      (allocated after) suffix ∧ (∀ target, queuedFor workOwner target suffix = 0) ∧
      NoResume (storage.entries queuedAfter) (storage.entries (storage.storage after))) :
    (Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after) ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) ∧
      NoResume (pending before) (pending after) ∧ NoKernelOrReduction (pending before) (pending after) := by
  obtain ⟨selected, resolved, count, queued, issued, activated, cellFrames, debt, registered⟩ := receipt
  obtain ⟨start, activation, charged, exactCount, unpublishing, localActivations, jobs⟩ := activation_accounts readout.cellOf readout.initialCell activated
  have registration : ∃ suffix, AppendedAt (storage.entries queued) (storage.entries queuedAfter) issued
      issuedAfter suffix ∧ (∀ target, queuedFor workOwner target suffix = 0) ∧
      NoResume (storage.entries queued) (storage.entries queuedAfter) := by
    cases selected with
    | none => exact ⟨[], .nil_at registered.1 registered.2, fun _ => rfl, .stable registered.1⟩
    | some source =>
      obtain ⟨_, receipt⟩ := registered
      exact registration_suffix receipt
  obtain ⟨middle, consume, unownedConsume, localConsumes⟩ := registration
  obtain ⟨finish, notice, unownedNotice, localNotices⟩ := tail
  have appended := (activation.concat consume).concat notice
  have queue : pending after = pending before ++ ((start ++ middle) ++ finish) := by
    simpa only [storage.aligned before, storage.aligned after] using appended.queue
  have writes (target : Usize) : rowWork service after target = rowWork service before target +
      queuedFor workOwner target ((start ++ middle) ++ finish) := by
    rw [readout.physical_charge after, readout.physical_charge before, cellFrames, charged]
    simp only [queuedFor, List.countP_append, show middle.countP (fun ticket =>
      workOwner ticket.work == some target) = 0 from unownedConsume target,
      show finish.countP (fun ticket => workOwner ticket.work == some target) = 0 from unownedNotice target,
      Nat.add_zero]
  have noPublications : PublishDelta (pending before) (pending after) (fun _ _ => False) := by
    intro ticket table held present
    rw [queue] at present
    rcases List.mem_append.mp present with old | added
    · exact .inl old
    · apply Or.inr
      rcases List.mem_append.mp added with left | notified
      · rcases List.mem_append.mp left with activation | consumed
        · exact unpublishing ticket table held activation
        · exact unowned_no_publications unownedConsume ticket table held consumed
      · exact unowned_no_publications unownedNotice ticket table held notified
  have noResumes : NoResume (pending before) (pending after) := by
    simpa only [storage.aligned before, storage.aligned after] using
      localActivations.trans (localConsumes.trans localNotices)
  have noFurtherJobs : NoKernelOrReduction (storage.entries queued) (storage.entries (storage.storage after)) := by
    intro entry present
    rw [(consume.concat notice).queue] at present
    rcases List.mem_append.mp present with old | added
    · exact .inl old
    · rcases List.mem_append.mp added with reading | notifying
      · exact .inr (unowned_no_kernel_or_reduction unownedConsume reading)
      · exact .inr (unowned_no_kernel_or_reduction unownedNotice notifying)
  have noJobs : NoKernelOrReduction (pending before) (pending after) := by
    simpa only [storage.aligned before, storage.aligned after] using jobs.trans noFurtherJobs
  refine ⟨⟨⟨.single (.batch _ sameFirst appended.frontier queue writes), sameRows⟩, ?_⟩,
    noPublications, noResumes, noJobs⟩
  have length : (readout.tables after).val.length = resolved.val.length := by
    simpa only [List.length_map] using congrArg List.length cellFrames
  exact (congrArg (fun out : Outstanding => out.activations.val) debt).trans
    (by simpa only [length] using exactCount)

private theorem Readout.registry_call_with_shape (readout : Readout service pending first allocated rows storage Demand)
    {Shape : Type} (shape : readout.Table → Shape)
    (keepsShape : ∀ table, readout.ports.readers_mut table ⦃ (_, write) =>
      ∀ incoming, shape (write incoming) = shape table ⦄)
    (before : S) (demand : Demand) (consumer : delivery.Consumer)
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf)) :
    registry.subscribe readout.copy readout.entry readout.ports readout.directory
      (activationWork Job Row Reduce Key) (deliveryWork Job Row Reduce Key) storage.fifo demand consumer
      (readout.tables before) (readout.ids before) (storage.debt before) (storage.storage before) (allocated before)
    ⦃ (result, finalTables, finalIds, debt, queued, issued) =>
      (At (readout.mapping finalIds) (finalTables.val.map readout.demandOf) ∧
        RuntimeRelay.OnSuccess result (fun receipt =>
          SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
            (readout.tables before).val finalTables.val demand consumer receipt)) ∧
      SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized shape demand
        (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
        (storage.storage before) (allocated before) finalTables finalIds debt queued issued ⦄ := by
  have activates : ∀ table, (activationWork Job Row Reduce Key).activate table ⦃ work =>
      activationTarget work = some table ⦄ := fun _ => (WP.spec_ok _).mpr rfl
  have dispatch : WakeWorkAt (deliveryWork Job Row Reduce Key) readerWork :=
    ⟨fun _ _ => (WP.spec_ok _).mpr rfl, fun _ _ _ => (WP.spec_ok _).mpr rfl⟩
  apply WP.spec_mono (RuntimeRegistry.subscribe_with_agenda_spec readout.copy readout.entry readout.ports
    readout.demandOf readout.rowsOf readout.closedOf readout.readersOf readout.initialized readout.entryLaw
    readout.portsLaw shape keepsShape readout.directory readout.mapping readout.maps
    (activationWork Job Row Reduce Key) activationTarget activates (deliveryWork Job Row Reduce Key) readerWork
    dispatch storage.fifo storage.entries storage.fifoLaw demand consumer (readout.tables before) (readout.ids before)
    (storage.debt before) (storage.storage before) (allocated before) known)
  rintro ⟨result, _, _, _, _, _⟩ ⟨⟨valid, selected⟩, agenda⟩
  exact ⟨⟨valid, by cases result with | Err _ => trivial | Ok receipt => exact selected.1⟩, agenda⟩

private theorem Readout.registry_call (readout : Readout service pending first allocated rows storage Demand)
    (before : S) (demand : Demand) (consumer : delivery.Consumer)
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf)) :
    registry.subscribe readout.copy readout.entry readout.ports readout.directory
      (activationWork Job Row Reduce Key) (deliveryWork Job Row Reduce Key) storage.fifo demand consumer
      (readout.tables before) (readout.ids before) (storage.debt before) (storage.storage before) (allocated before)
    ⦃ (result, finalTables, finalIds, debt, queued, issued) =>
      (At (readout.mapping finalIds) (finalTables.val.map readout.demandOf) ∧
        RuntimeRelay.OnSuccess result (fun receipt =>
          SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
            (readout.tables before).val finalTables.val demand consumer receipt)) ∧
      SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized readout.cellOf demand
        (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
        (storage.storage before) (allocated before) finalTables finalIds debt queued issued ⦄ :=
  readout.registry_call_with_shape readout.cellOf readout.readerCell before demand consumer known

private theorem BirthDelta.of_birth {Demand Job Publish Reduce Key : Type}
    {oldKeys newKeys : List Demand} {oldQueue newQueue suffix : List (Ticketed (producer.Work Job Publish Reduce Key))}
    {slot : Usize} {key : Demand} {id : U64} (index : slot.val = oldKeys.length)
    (keys : newKeys = oldKeys ++ [key])
    (queue : newQueue = oldQueue ++ (⟨id, .Activate slot⟩ :: suffix))
    (noActivate : ∀ (ticket : U64) (table : Usize), (⟨ticket, .Activate table⟩ : Ticketed _) ∉ suffix) :
    BirthDelta oldKeys newKeys oldQueue newQueue := by
  have activated {ticket : U64} {table : Usize}
      (found : (⟨ticket, .Activate table⟩ : Ticketed _) ∈ (⟨id, .Activate slot⟩ :: suffix)) :
      ticket = id ∧ table = slot := by
    rcases List.mem_cons.mp found with same | later
    · exact ⟨congrArg Ticketed.ticket same, producer.Work.Activate.inj (congrArg Ticketed.work same)⟩
    · exact (noActivate ticket table later).elim
  have missing : oldKeys[slot.val]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [index])
  have present : newKeys[slot.val]? = some key := by
    rw [keys, index, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine ⟨⟨[key], keys.symm⟩, _, queue, ?_, ?_, ?_⟩
  · intro table supplied absent kept
    have outside := List.getElem?_eq_none_iff.mp absent
    have inside := (List.getElem?_eq_some_iff.mp kept).1
    rw [keys, List.length_append, List.length_singleton] at inside
    have same : table = slot := UScalar.eq_of_val_eq (by omega)
    subst table
    exact ⟨id, List.mem_cons_self⟩
  · intro ticket table found
    obtain ⟨_, rfl⟩ := activated found
    exact ⟨missing, key, present⟩
  · intro table first second a b
    exact (activated a).1.trans (activated b).1.symm

private theorem Readout.birthShape_at (readout : Readout service pending first allocated rows storage Demand)
    {before after : List readout.Table} {place : Nat} {old : readout.Table}
    (keeps : before.map readout.birthShape <+: after.map readout.birthShape)
    (stored : before[place]? = some old) :
    ∃ current, after[place]? = some current ∧ readout.demandOf current = readout.demandOf old ∧
      readout.rowsOf current = readout.rowsOf old ∧ readout.closedOf current = readout.closedOf old ∧
      readout.cellOf current = readout.cellOf old := by
  have atOld : (before.map readout.birthShape)[place]? = some (readout.birthShape old) := by
    simp only [List.getElem?_map, stored, Option.map_some]
  have atNew := BirthDelta.retains keeps atOld
  rw [List.getElem?_map] at atNew
  obtain ⟨current, kept, shape⟩ := Option.map_eq_some_iff.mp atNew
  simp only [Readout.birthShape, Prod.mk.injEq] at shape
  exact ⟨current, kept, shape⟩

private theorem Readout.births_of_agenda (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {queuedAfter : storage.Queue} {issuedAfter : U64}
    (receipt : SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized readout.birthShape demand
      (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
      (storage.storage before) (allocated before) (readout.tables after) (readout.ids after) (storage.debt after)
      queuedAfter issuedAfter)
    (tail : ∃ suffix, AppendedAt (storage.entries queuedAfter) (storage.entries (storage.storage after)) issuedAfter
      (allocated after) suffix ∧ (∀ target, queuedFor workOwner target suffix = 0) ∧
      NoResume (storage.entries queuedAfter) (storage.entries (storage.storage after))) :
    readout.BirthReceipt before after demand := by
  obtain ⟨selected, resolved, count, queued, issued, activated, shape, _, registered⟩ := receipt
  have registration : ∃ suffix, AppendedAt (storage.entries queued) (storage.entries queuedAfter) issued
      issuedAfter suffix ∧ (∀ target, queuedFor workOwner target suffix = 0) ∧
      NoResume (storage.entries queued) (storage.entries queuedAfter) := by
    cases selected with
    | none => exact ⟨[], .nil_at registered.1 registered.2, fun _ => rfl, .stable registered.1⟩
    | some source =>
      obtain ⟨_, reader⟩ := registered
      exact registration_suffix reader
  obtain ⟨catchup, consume, unownedConsume, _⟩ := registration
  obtain ⟨notice, notified, unownedNotice, _⟩ := tail
  have later := consume.concat notified
  have noActivate (ticket : U64) (table : Usize) :
      (⟨ticket, .Activate table⟩ : Ticketed _) ∉ catchup ++ notice := by
    intro found
    rcases List.mem_append.mp found with catches | notices
    · exact List.countP_eq_zero.mp (unownedConsume table) _ catches (by simp [workOwner])
    · exact List.countP_eq_zero.mp (unownedNotice table) _ notices (by simp [workOwner])
  have keys : readout.keys after = resolved.val.map readout.demandOf := by
    simpa only [Readout.keys, List.map_map, Function.comp_def, Readout.birthShape] using congrArg (List.map Prod.fst) shape
  have quiet (sameTables : resolved.val = (readout.tables before).val)
      (sameQueue : storage.entries queued = pending before) :
      readout.BirthReceipt before after demand := by
    have sameKeys : readout.keys after = readout.keys before := by rw [keys, sameTables]; rfl
    have queueEq : pending after = pending before ++ (catchup ++ notice) := by
      simpa only [storage.aligned, sameQueue] using later.queue
    have observed : (readout.tables after).val.map readout.birthShape =
        (readout.tables before).val.map readout.birthShape := by rwa [sameTables] at shape
    refine ⟨.of_no_births sameKeys queueEq noActivate, ?_, .inl sameKeys⟩
    intro slot old stored
    exact readout.birthShape_at (observed ▸ List.prefix_rfl) stored
  cases found : readout.mapping (readout.ids before) demand with
  | some prior =>
    have known := activated.2
    rw [found] at known
    exact quiet known.2.1 (by simpa only [storage.aligned] using known.2.2.2.2.1)
  | none =>
    cases selected with
    | none =>
      have rejected := activated.2
      rw [found] at rejected
      exact quiet rejected.1 (by simpa only [storage.aligned] using rejected.2.2.2.1)
    | some slot =>
      have opened := activated.2
      rw [found] at opened
      obtain ⟨atDirectory, index, ⟨initial, initialKey, initialized, appended⟩, _, issuedAt, _, _, _⟩ := opened
      have missing : (readout.tables before).val[slot.val]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [index])
      have initialAt : resolved.val[slot.val]? = some initial := by
        rw [appended, index, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      obtain ⟨work, activation, queue⟩ := RuntimeRegistry.new_table_queues_activation activated missing initialAt
      obtain rfl := activation_exact activation
      have stored : (readout.tables after).val.map readout.birthShape =
          ((readout.tables before).val.map readout.birthShape) ++ [readout.birthShape initial] := by
        rw [shape, appended, List.map_append, List.map_singleton]
      have bornKeys : readout.keys after = readout.keys before ++ [demand] := by
        rw [keys, appended, List.map_append, List.map_singleton, initialKey]
        rfl
      have bornQueue : pending after = pending before ++ (⟨allocated before, .Activate slot⟩ :: (catchup ++ notice)) := by
        have laterQueue := later.queue
        rw [queue, storage.aligned, storage.aligned, List.append_assoc, List.singleton_append] at laterQueue
        exact laterQueue
      have laterFrontier := later.frontier
      rw [issuedAt] at laterFrontier
      have keptShape : resolved.val.map readout.birthShape <+:
          (readout.tables after).val.map readout.birthShape := by rw [shape]
      have installed := readout.birthShape_at keptShape initialAt
      obtain ⟨current, atCurrent, named, retained, closed, cell⟩ := installed
      exact ⟨.of_birth (by simpa [Readout.keys] using index) bornKeys bornQueue noActivate,
        fun _ _ known => readout.birthShape_at ⟨[readout.birthShape initial], stored.symm⟩ known,
        .inr ⟨slot, catchup ++ notice,
          ⟨index, missing, found, atDirectory, current, initial, atCurrent, named.trans initialKey,
            (congrArg (fun p : producer.Producer => p.outstanding.val) cell).trans (readout.initialCell _ initialized),
            initialized, initialKey, retained, closed⟩, bornKeys, bornQueue, laterFrontier, noActivate⟩⟩

/-- The actual ordinary reader callback retains a fresh slot and its
activation even if reader registration returns an error. -/
theorem Readout.subscribe_births (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) (readout.keys before))
    (called : readout.SubscribeAt before after demand consumer outcome) :
    readout.BirthReceipt before after demand := by
  have receipt := readout.registry_call_with_shape readout.birthShape readout.reader_birth_shape before demand consumer known
  unfold SubscribeAt at called
  rw [called, WP.spec_ok] at receipt
  exact readout.births_of_agenda receipt.2 ⟨[], .nil_at rfl rfl, fun _ => rfl, .stable rfl⟩

/-- A probe notification may fail after registration. The exact native
notification suffix still preserves the earlier table and activation. -/
theorem Readout.probe_births (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) (readout.keys before))
    (called : readout.ProbeAt before after demand target outcome) :
    readout.BirthReceipt before after demand := by
  let agenda := SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized readout.birthShape demand
    (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
    (storage.storage before) (allocated before)
  have registered := readout.registry_call_with_shape readout.birthShape readout.reader_birth_shape before demand (.Probe target) known
  have receipt := RuntimeProducer.subscribe_probe_with_agenda_spec readout.copy readout.entry readout.ports
    readout.directory storage.fifo readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
    storage.fifoLaw readout.mapping demand target (readout.tables before) (readout.ids before) (storage.debt before)
    (storage.storage before) (storage.probe before) (allocated before) readout.portsLaw.closed agenda
    (WP.spec_mono registered (by
      rintro ⟨result, _, _, _, _, _⟩ ⟨⟨directory, semantic⟩, framed⟩
      exact ⟨⟨directory, by cases result <;> exact semantic⟩, framed⟩))
  unfold ProbeAt at called
  rw [called, WP.spec_ok] at receipt
  obtain ⟨_, _, _, registry, notice⟩ := receipt
  exact readout.births_of_agenda registry (notice_suffix notice)

private theorem Readout.registry_readers (readout : Readout service pending first allocated rows storage Demand)
    (before : S) (demand : Demand) (consumer : delivery.Consumer)
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (pristine : ∀ table, readout.initialized table → (readout.readersOf table).val = []) :
    registry.subscribe readout.copy readout.entry readout.ports readout.directory
      (activationWork Job Row Reduce Key) (deliveryWork Job Row Reduce Key) storage.fifo demand consumer
      (readout.tables before) (readout.ids before) (storage.debt before) (storage.storage before) (allocated before)
    ⦃ (result, finalTables, _, _, _, _) =>
      RuntimeRegistry.ReadersDelta readout.readersOf (readout.tables before).val finalTables.val result ∧
      ((readout.tables before).val.map readout.demandOf) <+: finalTables.val.map readout.demandOf ⦄ := by
  have activates : ∀ table, (activationWork Job Row Reduce Key).activate table ⦃ work =>
      activationTarget work = some table ⦄ := fun _ => (WP.spec_ok _).mpr rfl
  have dispatch : WakeWorkAt (deliveryWork Job Row Reduce Key) readerWork :=
    ⟨fun _ _ => (WP.spec_ok _).mpr rfl, fun _ _ _ => (WP.spec_ok _).mpr rfl⟩
  exact RuntimeRegistry.subscribe_readers_spec readout.copy readout.entry readout.ports
    readout.demandOf readout.rowsOf readout.closedOf readout.readersOf readout.initialized readout.entryLaw
    readout.portsLaw pristine readout.directory readout.mapping readout.maps
    (activationWork Job Row Reduce Key) activationTarget activates (deliveryWork Job Row Reduce Key) readerWork
    dispatch storage.fifo storage.entries storage.fifoLaw demand consumer (readout.tables before) (readout.ids before)
    (storage.debt before) (storage.storage before) (allocated before) known

/-- The live registry callback adds exactly its one successful receipt.
On an ordinary subscription error every reader is unchanged. Both outcomes
preserve every prior slot's raw demand. -/
theorem Readout.subscribe_readers (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (pristine : ∀ table, readout.initialized table → (readout.readersOf table).val = [])
    (called : readout.SubscribeAt before after demand consumer outcome) :
    RuntimeRegistry.ReadersDelta readout.readersOf (readout.tables before).val (readout.tables after).val outcome ∧
    ((readout.tables before).val.map readout.demandOf) <+:
      ((readout.tables after).val.map readout.demandOf) := by
  have receipt := readout.registry_readers before demand consumer known pristine
  unfold Readout.SubscribeAt at called
  rw [called, WP.spec_ok] at receipt
  exact receipt

/-- The probe registers its reader before attempting a close notice.
Even when the notice fails, a projection which ignores the Probe route
keeps exactly its prior values. Old raw demands persist
on both outcomes. -/
theorem Readout.probe_projected_slots {Value : Type}
    (project : delivery.Consumer → Option Value) (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (pristine : ∀ table, readout.initialized table → (readout.readersOf table).val = [])
    (ignored : project (.Probe target) = none)
    (called : readout.ProbeAt before after demand target outcome) :
    (∀ source cursor,
      RuntimeRegistry.projectedSlot project readout.readersOf (readout.tables after).val source cursor =
        RuntimeRegistry.projectedSlot project readout.readersOf (readout.tables before).val source cursor) ∧
    ((readout.tables before).val.map readout.demandOf) <+:
      ((readout.tables after).val.map readout.demandOf) := by
  let forwards := fun (tables : Vec readout.Table) (_ : readout.Index) (_ : Outstanding)
      (_ : storage.Queue) (_ : U64) =>
    (∀ source cursor, RuntimeRegistry.projectedSlot project readout.readersOf tables.val source cursor =
      RuntimeRegistry.projectedSlot project readout.readersOf (readout.tables before).val source cursor) ∧
    ((readout.tables before).val.map readout.demandOf) <+: tables.val.map readout.demandOf
  have registered := readout.registry_call before demand (.Probe target) known
  have readers := readout.registry_readers before demand (.Probe target) known pristine
  have probes := RuntimeProducer.subscribe_probe_with_agenda_spec readout.copy readout.entry readout.ports
    readout.directory storage.fifo readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
    storage.fifoLaw readout.mapping demand target (readout.tables before) (readout.ids before)
    (storage.debt before) (storage.storage before) (storage.probe before) (allocated before)
    readout.portsLaw.closed forwards (WP.spec_mono (WP.spec_and registered readers) (by
      rintro ⟨result, tables, directory, debt, queued, ticket⟩ ⟨⟨⟨registry, observed⟩, _⟩, delta, demands⟩
      refine ⟨⟨registry, ?_⟩, delta.projected_slots project ?_, demands⟩
      · cases result <;> exact observed
      · intro receipt issued
        subst result
        have attached : SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
            (readout.tables before).val tables.val demand (.Probe target) receipt := observed
        rw [attached.route]
        exact ignored))
  unfold Readout.ProbeAt at called
  rw [called, WP.spec_ok] at probes
  obtain ⟨_, _, frame, _⟩ := probes.2
  exact frame

/-- The probe registers its reader before attempting a close notice.
Even when the notice fails, any new reader has the Probe route and every
Forward slot retains exactly its prior target. Old raw demands persist
on both outcomes. -/
theorem Readout.probe_forward_slots (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (pristine : ∀ table, readout.initialized table → (readout.readersOf table).val = [])
    (called : readout.ProbeAt before after demand target outcome) :
    (∀ source cursor,
      RuntimeRegistry.forwardSlot readout.readersOf (readout.tables after).val source cursor =
        RuntimeRegistry.forwardSlot readout.readersOf (readout.tables before).val source cursor) ∧
    ((readout.tables before).val.map readout.demandOf) <+:
      ((readout.tables after).val.map readout.demandOf) :=
  readout.probe_projected_slots
    (fun consumer => match consumer with | .Forward target => some target | _ => none)
    known pristine rfl called

private theorem Readout.subscribe_effects (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    (Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
          (readout.tables before).val (readout.tables after).val demand consumer receipt)) ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) ∧ NoKernelOrReduction (pending before) (pending after) := by
  have receipt := readout.registry_call before demand consumer known
  unfold SubscribeAt at called
  rw [called, WP.spec_ok] at receipt
  have ⟨⟨trace, charge⟩, publications, _, jobs⟩ := readout.effects sameFirst sameRows receipt.2
    ⟨[], .nil_at rfl rfl, fun _ => rfl, .stable rfl⟩
  exact ⟨⟨trace, charge, receipt.1.2⟩, publications, jobs⟩

/-- Native active subscriptions preserve the agenda and row-work
invariant on both success and refusal, without queuing publications. -/
theorem Readout.subscribe_with_publications (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    (Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
          (readout.tables before).val (readout.tables after).val demand consumer receipt)) ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨framed, publications, _⟩ := readout.subscribe_effects known sameFirst sameRows called
  exact ⟨framed, publications⟩

/-- Subscriptions add activation and catch-up tickets without starting kernel work. -/
theorem Readout.subscribe_no_kernel_or_reduction (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    NoKernelOrReduction (pending before) (pending after) := (readout.subscribe_effects known sameFirst sameRows called).2.2

theorem Readout.subscribe_no_kernels (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    NoKernel (pending before) (pending after) := NoKernelOrReduction.noKernel (readout.subscribe_no_kernel_or_reduction known sameFirst sameRows called)

theorem Readout.subscribe_no_reductions (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    NoReduction (pending before) (pending after) := NoKernelOrReduction.noReduction (readout.subscribe_no_kernel_or_reduction known sameFirst sameRows called)

/-- Native active subscriptions preserve the exact agenda and row-work
invariant on both success and refusal. -/
theorem Readout.subscribe_steps (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.SubscribeAt before after demand consumer outcome) :
    Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        SubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf
          (readout.tables before).val (readout.tables after).val demand consumer receipt) :=
  (readout.subscribe_with_publications known sameFirst sameRows called).1

set_option maxHeartbeats 600000 in
private theorem Readout.probe_effects (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    (Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        ProbeSubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
          (readout.tables before).val (readout.tables after).val demand target receipt (storage.probe before)
          (storage.storage after) (allocated after))) ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) ∧
      NoResume (pending before) (pending after) ∧ NoKernelOrReduction (pending before) (pending after) := by
  have registered := readout.registry_call before demand (.Probe target) known
  let agenda := SubscriptionAgendaAt readout.mapping readout.demandOf readout.initialized readout.cellOf demand
    (readout.tables before) (readout.ids before) (storage.debt before) storage.entries activationTarget readerWork
    (storage.storage before) (allocated before)
  have receipt := RuntimeProducer.subscribe_probe_with_agenda_spec readout.copy readout.entry readout.ports
    readout.directory storage.fifo readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
    storage.fifoLaw readout.mapping demand target (readout.tables before) (readout.ids before) (storage.debt before)
    (storage.storage before) (storage.probe before) (allocated before) readout.portsLaw.closed agenda
    (WP.spec_mono registered (by
      rintro ⟨result, _, _, _, _, _⟩ ⟨⟨directory, semantic⟩, framed⟩
      refine ⟨⟨directory, ?_⟩, framed⟩
      cases result <;> exact semantic))
  unfold ProbeAt at called
  rw [called, WP.spec_ok] at receipt
  obtain ⟨⟨_, _, observed⟩, _, _, registry, notice⟩ := receipt
  have ⟨⟨trace, charge⟩, publications, resumes, jobs⟩ := readout.effects sameFirst sameRows registry (notice_suffix notice)
  exact ⟨⟨trace, charge, by cases outcome <;> exact observed⟩, publications, resumes, jobs⟩

/-- Probe subscriptions retain the native activation and catch-up
receipts even if the close notice fails. Every added ticket is an
activation, catch-up, or close notice. -/
theorem Readout.probe_with_publications (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    (Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        ProbeSubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
          (readout.tables before).val (readout.tables after).val demand target receipt (storage.probe before)
          (storage.storage after) (allocated after))) ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨changed, publications, _⟩ := readout.probe_effects known sameFirst sameRows called
  exact ⟨changed, publications⟩

/-- Probe notification can fail after the ordinary registration. Its
possible appended tickets are the activation, the catch-up and a close
notice, so every queued resume retains its previous exact receipt. -/
theorem Readout.probe_no_resumes (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    NoResume (pending before) (pending after) :=
  (readout.probe_effects known sameFirst sameRows called).2.2.1

/-- A probe may also queue a close notice. None of those writes starts kernel work. -/
theorem Readout.probe_no_kernel_or_reduction (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    NoKernelOrReduction (pending before) (pending after) := (readout.probe_effects known sameFirst sameRows called).2.2.2

theorem Readout.probe_no_kernels (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    NoKernel (pending before) (pending after) := NoKernelOrReduction.noKernel (readout.probe_no_kernel_or_reduction known sameFirst sameRows called)

theorem Readout.probe_no_reductions (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    NoReduction (pending before) (pending after) := NoKernelOrReduction.noReduction (readout.probe_no_kernel_or_reduction known sameFirst sameRows called)

theorem Readout.probe_steps (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} {demand : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration delivery.DeliveryError}
    (known : At (readout.mapping (readout.ids before)) ((readout.tables before).val.map readout.demandOf))
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (called : readout.ProbeAt before after demand target outcome) :
    Frame service pending first allocated rows before after ∧ readout.ActivationDelta before after ∧
      RuntimeRelay.OnSuccess outcome (fun receipt =>
        ProbeSubscribedAt readout.demandOf readout.rowsOf readout.closedOf readout.readersOf storage.entries
          (readout.tables before).val (readout.tables after).val demand target receipt (storage.probe before)
          (storage.storage after) (allocated after)) :=
  (readout.probe_with_publications known sameFirst sameRows called).1

theorem Readout.ActivationDelta.bounds (readout : Readout service pending first allocated rows storage Demand)
    {before after : S} (changed : readout.ActivationDelta before after) :
    (storage.debt before).activations.val ≤ (storage.debt after).activations.val ∧
      (storage.debt after).activations.val ≤ (storage.debt before).activations.val + 1 := by
  unfold ActivationDelta at changed
  split at changed <;> omega

end RwLogVerified.RuntimeSubscription
