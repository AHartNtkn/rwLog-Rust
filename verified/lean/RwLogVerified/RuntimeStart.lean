import RwLogVerified.RuntimeSealReadout

namespace RwLogVerified.RuntimeStart

open Aeneas Aeneas.Std rwlog_agenda alloc.vec
open RuntimeRegistry (At EntryLaws MapLaws ActivationAt)
open RuntimeQueue (Contiguous FifoAt)
open RuntimeProducer (Owed workOwner)
open queue (Ticketed)

abbrev Work := producer.Work

/-- The fresh engine has no work. The first owned activation supplies
the only debt charged by startup. -/
def initialDebt : Outstanding :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩

def startupQueue {Job Publish Reduce JoinKey : Type} (build : Bool) :
    List (Ticketed (Work Job Publish Reduce JoinKey)) :=
  [⟨0#u64, .Activate 0#usize⟩] ++ if build then [⟨1#u64, .BuildCompletion⟩] else []

def startupFrontier (build : Bool) : Nat := if build then 2 else 1

theorem startup_queue_aligned {Job Publish Reduce JoinKey : Type} (build : Bool) :
    Contiguous 0 (startupFrontier build) (startupQueue (Job := Job) (Publish := Publish)
      (Reduce := Reduce) (JoinKey := JoinKey) build) := by
  cases build with
  | false => exact .cons rfl (.empty 1)
  | true => exact .cons rfl (.cons rfl (.empty 2))

/-- The optional build ticket has no owner even though it is on the
same agenda as the root's first activation. -/
theorem startup_queue_owed {Job Publish Reduce JoinKey : Type} (build : Bool) (target : Usize) :
    Owed workOwner target (startupQueue (Job := Job) (Publish := Publish)
      (Reduce := Reduce) (JoinKey := JoinKey) build) none =
      if target = 0#usize then 1 else 0 := by
  by_cases root : target = 0#usize
  · subst target
    cases build <;> rfl
  · have other : 0#usize ≠ target := Ne.symm root
    cases build <;> simp [startupQueue, Owed, RuntimeProducer.queuedFor, workOwner, root, other]

private def activationTarget {Job Publish Reduce JoinKey : Type} :
    Work Job Publish Reduce JoinKey → Option Usize
  | .Activate table => some table
  | _ => none

private theorem activation_exact {Job Publish Reduce JoinKey : Type}
    {work : Work Job Publish Reduce JoinKey} {table : Usize}
    (same : activationTarget work = some table) : work = .Activate table := by
  cases work <;> simp_all [activationTarget]

/-- Native startup on a fresh engine either reserves and installs an
initialized root, or leaves the observable registry and queue empty. -/
def StartAt {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    (view : Index → Key → Option Usize) (demandOf : Table → Key) (initialized : Table → Prop)
    (observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey)))
    (key : Key) (build : Bool) (ids : Index)
    (result : Option Usize × core.result.Result Unit producer.ProducerError)
    (tables : Vec Table) (updated : Index) (debt : Outstanding) (pending : Queue) (issued : U64) : Prop :=
  At (view updated) (tables.val.map demandOf) ∧
  match result with
  | (none, .Err .Capacity) =>
    tables.val = [] ∧ view updated = view ids ∧ debt = initialDebt ∧ observe pending = [] ∧ issued = 0#u64
  | (some root, .Ok ()) =>
    root = 0#usize ∧ (∃ table, tables.val = [table] ∧ demandOf table = key ∧ initialized table) ∧
      view updated key = some root ∧ debt = { initialDebt with activations := 1#usize } ∧
      observe pending = startupQueue build ∧ issued.val = startupFrontier build
  | _ => False

/-- The startup result selects the same physical slot as the directory.
A failed fresh admission has no table to select. -/
theorem StartAt.root_selection {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))}
    {key : Key} {build : Bool} {ids updated : Index}
    {result : Option Usize × core.result.Result Unit producer.ProducerError}
    {tables : Vec Table} {debt : Outstanding} {pending : Queue} {issued : U64}
    (receipt : StartAt view demandOf initialized observe key build ids result tables updated debt pending issued) :
    At (view updated) (tables.val.map demandOf) ∧ view updated key = result.1 ∧
      match result.1 with
      | none => tables.val = []
      | some root => root = 0#usize ∧ ∃ table,
          tables.val[root.val]? = some table ∧ demandOf table = key ∧ initialized table := by
  refine ⟨receipt.1, ?_⟩
  obtain ⟨root, status⟩ := result
  cases root with
  | none =>
    cases status with
    | Ok completed => cases completed; exact False.elim receipt.2
    | Err error =>
      cases error with
      | Invalid => exact False.elim receipt.2
      | Capacity =>
        have empty : tables.val = [] := receipt.2.1
        refine ⟨?_, empty⟩
        cases located : view updated key with
        | none => rfl
        | some slot =>
          have present := (receipt.1 key slot).mp located
          simp [empty] at present
  | some root =>
    cases status with
    | Err error => cases error <;> exact False.elim receipt.2
    | Ok completed =>
      cases completed
      obtain ⟨zero, ⟨table, installed, demand, ready⟩, selected, _⟩ := receipt.2
      exact ⟨selected, zero, table, by simp [zero, installed], demand, ready⟩

/-- A refused startup has no table. A successful startup can only
expose the single table returned by the native fresh-entry callback. -/
theorem StartAt.no_closed {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))}
    {key : Key} {build : Bool} {ids updated : Index}
    {result : Option Usize × core.result.Result Unit producer.ProducerError}
    {tables : Vec Table} {debt : Outstanding} {pending : Queue} {issued : U64}
    (receipt : StartAt view demandOf initialized observe key build ids result tables updated debt pending issued)
    (closedOf : Table → Bool) (initializedOpen : ∀ table, initialized table → closedOf table = false) :
    ∀ (slot : Usize), ((tables.val[slot.val]?).map closedOf).getD false = false := by
  intro slot
  rcases result with ⟨root, status⟩
  cases root with
  | none =>
    have empty : tables.val = [] := receipt.root_selection.2.2
    simp [empty]
  | some root =>
    cases status with
    | Err error => cases error <;> exact receipt.2.elim
    | Ok done =>
      cases done
      obtain ⟨_, ⟨table, singleton, _, fresh⟩, _⟩ := receipt.2
      have openTable := initializedOpen table fresh
      cases slot.val <;> simp [singleton, openTable]

/-- Identify the initialized physical owner with its exact queue charge. -/
theorem StartAt.accounted {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))}
    {key : Key} {build : Bool} {ids updated : Index}
    {tables : Vec Table} {debt : Outstanding} {pending : Queue} {issued : U64} {root : Usize}
    (receipt : StartAt view demandOf initialized observe key build ids (some root, .Ok ())
      tables updated debt pending issued)
    (cell : Table → producer.Producer)
    (initializedCell : ∀ table, initialized table → cell table = ⟨false, 1#usize, 0#u64⟩) :
    Contiguous 0 issued.val (observe pending) ∧
      debt = { initialDebt with activations := 1#usize } ∧
      ∃ table, tables.val[root.val]? = some table ∧ demandOf table = key ∧ (cell table).closed = false ∧
        (cell table).outstanding.val = Owed workOwner root (observe pending) none ∧
        ∀ other, other ≠ root → Owed workOwner other (observe pending) none = 0 := by
  obtain ⟨_, rfl, ⟨table, singleton, demand, ready⟩, _, debtAt, waiting, allocated⟩ := receipt
  rw [waiting, allocated]
  refine ⟨startup_queue_aligned build, debtAt, table, by simp [singleton], demand, ?_, ?_, ?_⟩
  · rw [initializedCell _ ready]
  · rw [initializedCell _ ready, startup_queue_owed]
    rfl
  · intro other different
    simp only [startup_queue_owed, different, ite_false]

/-- At the first advance boundary, the physical directory cell supplies
the same count that the live scheduler reads when it retires work. -/
theorem StartAt.agenda {S Key Table Index Job Publish Reduce JoinKey Queue Effect Error : Type}
    {service : RuntimeProducer.ServiceView S (Work Job Publish Reduce JoinKey) Effect Error}
    {agenda : S → List (Ticketed (Work Job Publish Reduce JoinKey))} {first allocated : S → U64}
    {state : S} {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))}
    {key : Key} {build : Bool} {ids updated : Index}
    {tables : Vec Table} {debt : Outstanding} {pending : Queue} {issued : U64} {root : Usize}
    (receipt : StartAt view demandOf initialized observe key build ids (some root, .Ok ())
      tables updated debt pending issued)
    (cell : Table → producer.Producer)
    (initializedCell : ∀ table, initialized table → cell table = ⟨false, 1#usize, 0#u64⟩)
    (owner : ∀ work, service.owner work = workOwner work)
    (front : first state = 0#u64) (endAt : allocated state = issued)
    (queued : agenda state = observe pending)
    (reading : ∀ target, service.outstanding state target =
      (tables.val[target.val]?).map (fun table => (cell table).outstanding)) :
    RuntimeAdvance.AgendaAt service agenda first allocated state none := by
  obtain ⟨aligned, _, table, atRoot, _, _, charged, elsewhere⟩ := receipt.accounted cell initializedCell
  have rootZero : root = 0#usize := receipt.2.1
  obtain ⟨_, onlyRoot, _, _⟩ := receipt.2.2.1
  constructor
  · rw [front, endAt, queued, show (0#u64 : U64).val = 0 by decide]
    exact aligned
  · intro target
    change ((service.outstanding state target).map UScalar.val).getD 0 = Owed service.owner target (agenda state) none
    rw [funext owner, queued, reading]
    by_cases same : target = root
    · subst target
      simpa only [atRoot, Option.map_some, Option.getD_some] using charged
    · have nonzero : target.val ≠ 0 := by
        intro zero
        exact same ((UScalar.eq_of_val_eq (by simpa using zero)).trans rootZero.symm)
      have absent : tables.val[target.val]? = none := by
        rw [onlyRoot]
        exact List.getElem?_eq_none_iff.mpr (by simp only [List.length_singleton]; omega)
      simpa only [absent, Option.map_none, Option.getD_none] using (elsewhere target same).symm

theorem StartAt.capacity_empty {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    {view : Index → Key → Option Usize} {demandOf : Table → Key} {initialized : Table → Prop}
    {observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))}
    {key : Key} {build : Bool} {ids updated : Index}
    {tables : Vec Table} {debt : Outstanding} {pending : Queue} {issued : U64}
    (receipt : StartAt view demandOf initialized observe key build ids (none, .Err .Capacity)
      tables updated debt pending issued) :
    Contiguous 0 issued.val (observe pending) ∧ ∀ target, Owed workOwner target (observe pending) none = 0 := by
  obtain ⟨_, _, _, _, empty, rfl⟩ := receipt
  rw [empty]
  exact ⟨.empty 0, fun _ => rfl⟩

/-- Execute the native initial demand on the empty registry and then
schedule the optional build. At allocation one the second ticket cannot
overflow, so fresh startup can refuse only at root demand admission. -/
theorem start_query_spec {Key Table Index Job Publish Reduce JoinKey Queue : Type}
    (copy : core.marker.Copy Key) (entries : registry.TableEntry Table Key)
    (demandOf : Table → Key) (initialized : Table → Prop) (entry : EntryLaws entries demandOf initialized)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view)
    (fifo : queue.Fifo Queue (Ticketed (Work Job Publish Reduce JoinKey)))
    (observe : Queue → List (Ticketed (Work Job Publish Reduce JoinKey))) (laws : FifoAt fifo observe)
    (key : Key) (build : Bool) (tables : Vec Table) (ids : Index) (pending : Queue)
    (vacantTables : tables.val = []) (missing : ∀ prior, view ids prior = none) (vacantQueue : observe pending = []) :
    producer.start_query copy entries directory fifo key build tables ids initialDebt pending 0#u64 ⦃
      (result, installed, updated, debt, queued, issued) =>
        StartAt view demandOf initialized observe key build ids result installed updated debt queued issued ⦄ := by
  let activate := producer.Work.Insts.Rwlog_agendaRegistryActivateWork Job Publish Reduce JoinKey
  have activates : ∀ table, activate.activate table ⦃ work => activationTarget work = some table ⦄ :=
    fun _ => (WP.spec_ok _).mpr rfl
  have known : At (view ids) (tables.val.map demandOf) := by simp [At, vacantTables, missing]
  unfold producer.start_query
  refine WP.spec_bind (RuntimeRegistry.demand_active_spec copy entries demandOf initialized entry directory
    view maps activate activationTarget activates fifo observe laws key tables ids initialDebt.activations pending
    0#u64 known) ?_
  rintro ⟨selected, installed, updated, owed, waiting, issued⟩ receipt
  simp only [ActivationAt, missing] at receipt
  cases selected with
  | none =>
    obtain ⟨directoryAt, unchanged, directorySame, charge, waitingSame, ticketSame⟩ := receipt
    refine (WP.spec_ok _).mpr ⟨directoryAt, unchanged.trans vacantTables, directorySame, ?_,
      waitingSame.trans vacantQueue, ticketSame⟩
    rw [charge]
  | some root =>
    obtain ⟨directoryAt, rootAt, first, ⟨table, descriptor, ready, installedAt⟩,
      charge, advanced, work, activation, scheduled⟩ := receipt
    have rootZero : root = 0#usize := UScalar.eq_of_val_eq (by simpa [vacantTables] using first)
    subst root
    have singleton : installed.val = [table] := by simpa only [vacantTables, List.nil_append] using installedAt
    have charged : owed = 1#usize := UScalar.eq_of_val_eq (by simpa [initialDebt] using charge)
    have issuedOne : issued = 1#u64 := UScalar.eq_of_val_eq (by simpa using advanced)
    have activationQueued : observe waiting = [⟨0#u64, .Activate 0#usize⟩] := by
      rw [scheduled, vacantQueue, activation_exact activation, List.nil_append]
    cases build with
    | false =>
      exact (WP.spec_ok _).mpr ⟨directoryAt, rfl, ⟨table, singleton, descriptor, ready⟩,
        rootAt, by rw [charged], activationQueued, by rw [issuedOne]; rfl⟩
    | true =>
      simp only [ite_true]
      step with RuntimeQueue.schedule_spec fifo observe laws waiting issued
        (.BuildCompletion : Work Job Publish Reduce JoinKey) as ⟨next, queued, scheduledBuild⟩
      cases next with
      | none =>
        have overflow : U64.max < issued.val + 1 := scheduledBuild.1
        rw [issuedOne] at overflow
        scalar_tac
      | some next =>
        refine (WP.spec_ok _).mpr ⟨directoryAt, rfl, ⟨table, singleton, descriptor, ready⟩, rootAt, by rw [charged], ?_, ?_⟩
        · rw [scheduledBuild.2, activationQueued, issuedOne]
          rfl
        · rw [scheduledBuild.1, issuedOne]
          rfl

section Physical

open RuntimeConsume (StorageAt)
open RuntimeProducer (ServiceView)

variable {S Job Row Reduce JoinKey Effect Error : Type}
  {service : ServiceView S (RuntimeConsume.Work Job Row Reduce JoinKey) Effect Error}
  {pending : S → List (Ticketed (RuntimeConsume.Work Job Row Reduce JoinKey))}
  {first allocated : S → U64} {rows : S → List Row}
  {storage : StorageAt service pending}

/-- If the Engine exits while validating the root, its vacant registry
has no true seal bit. -/
theorem vacant_no_closed
    (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) {state : S}
    (vacant : (dispatch.subscription.tables state).val = []) :
    ∀ slot, RuntimeSealReadout.bit dispatch state slot = false := by
  intro slot
  simp [RuntimeSealReadout.bit, vacant]

/-- Native startup writes the returned table vector into the Engine.
The fresh-entry callback supplies its physical closed bit before any
scheduled activation or completion work can run. -/
theorem native_no_closed
    (dispatch : RuntimeRootDispatch.Readout storage first allocated rows)
    (entryOpen : ∀ key, dispatch.subscription.entry.empty key ⦃ table =>
      dispatch.subscription.closedOf table = false ⦄)
    {before after : S} {key : rwlog_graph.activation.Demand} {build : Bool}
    {result : Option Usize × core.result.Result Unit producer.ProducerError}
    (vacantTables : (dispatch.subscription.tables before).val = [])
    (vacantDirectory : ∀ prior, dispatch.subscription.mapping (dispatch.subscription.ids before) prior = none)
    (vacantQueue : storage.entries (storage.storage before) = [])
    (called : producer.start_query dispatch.subscription.copy dispatch.subscription.entry
      dispatch.subscription.directory storage.fifo key build
      (dispatch.subscription.tables before) (dispatch.subscription.ids before)
      initialDebt (storage.storage before) 0#u64 =
        .ok (result, dispatch.subscription.tables after, dispatch.subscription.ids after,
          storage.debt after, storage.storage after, allocated after)) :
    ∀ slot, RuntimeSealReadout.bit dispatch after slot = false := by
  let registry := dispatch.subscription
  let fresh : registry.Table → Prop := fun table =>
    registry.initialized table ∧ registry.closedOf table = false
  have entry : EntryLaws registry.entry registry.demandOf fresh :=
    { reserve := registry.entryLaw.reserve
      empty := fun key => WP.spec_mono (WP.spec_and (registry.entryLaw.empty key) (entryOpen key))
        (fun _ checked => ⟨checked.1.1, checked.1.2, checked.2⟩) }
  have started := start_query_spec registry.copy registry.entry registry.demandOf fresh entry
    registry.directory registry.mapping registry.maps storage.fifo storage.entries storage.fifoLaw
    key build (registry.tables before) (registry.ids before) (storage.storage before)
    vacantTables vacantDirectory vacantQueue
  rw [called, WP.spec_ok] at started
  exact started.no_closed registry.closedOf (fun _ initialized => initialized.2)

end Physical

end RwLogVerified.RuntimeStart
