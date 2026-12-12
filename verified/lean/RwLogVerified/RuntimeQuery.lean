import RwLogVerified.RuntimeRootDispatch
import RwlogGraph.Funs

namespace RwLogVerified.RuntimeQuery

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)

def CanComplete (snapshot : advance.QueryState) : Prop :=
  snapshot.root_closed = true ∧
    ((snapshot.queued = false ∧ RuntimeAgenda.NoObligations snapshot.outstanding ∧
        snapshot.first_ticket = snapshot.next_ticket) ∨
      (snapshot.queued = true ∧ snapshot.first_ticket < snapshot.next_ticket))

def StillPending (snapshot : advance.QueryState) : Prop :=
  snapshot.queued = true ∧ snapshot.first_ticket < snapshot.next_ticket ∧ snapshot.root_closed = false

open Classical in
noncomputable def outcome {Error : Type} (snapshot : advance.QueryState)
    (failure : Option Error) (unscheduled : Error) : core.result.Result Bool Error :=
  match failure with
  | some error => .Err error
  | none =>
    if CanComplete snapshot then .Ok true
    else if StillPending snapshot then .Ok false
    else .Err unscheduled

/-- The public status keeps the original latched error and distinguishes a
saved continuation from an open query without a runnable ticket. -/
theorem query_status_spec {Error : Type} (snapshot : advance.QueryState)
    (failure : Option Error) (invalid unscheduled : Error) :
    advance.query_status snapshot failure invalid unscheduled ⦃ result =>
      result = outcome snapshot failure unscheduled ⦄ := by
  classical
  unfold advance.query_status
  cases failure with
  | some error => exact (WP.spec_ok _).mpr rfl
  | none =>
    step with RuntimeCompletion.query_lifecycle_spec snapshot.queued snapshot.outstanding false
      snapshot.first_ticket snapshot.next_ticket snapshot.root_closed as ⟨status, complete, waiting, failed⟩
    cases status with
    | Pending =>
      have no : ¬ CanComplete snapshot := fun allowed =>
        Lifecycle.noConfusion (complete.mpr (by simpa [CanComplete] using allowed))
      have yes : StillPending snapshot := by
        simpa [StillPending] using waiting.mp rfl
      simp [WP.spec_ok, outcome, no, yes]
    | Complete =>
      have yes : CanComplete snapshot := by
        simpa [CanComplete] using complete.mp rfl
      simp [WP.spec_ok, outcome, yes]
    | Failed => cases failed.mp rfl
    | Unscheduled =>
      have no : ¬ CanComplete snapshot := fun allowed =>
        Lifecycle.noConfusion (complete.mpr (by simpa [CanComplete] using allowed))
      have done : ¬ StillPending snapshot := fun left =>
        Lifecycle.noConfusion (waiting.mpr (by simpa [StillPending] using left))
      simp [WP.spec_ok, outcome, no, done]

theorem outcome_complete {Error : Type} {snapshot : advance.QueryState} {failure : Option Error}
    {unscheduled : Error} (complete : outcome snapshot failure unscheduled = .Ok true) :
    snapshot.root_closed = true ∧ failure = none := by
  classical
  cases failure with
  | some _ => simp [outcome] at complete
  | none =>
    by_cases allowed : CanComplete snapshot
    · exact ⟨allowed.1, rfl⟩
    · by_cases waiting : StillPending snapshot <;> simp [outcome, allowed, waiting] at complete

section Observation

variable {S Job Row Reduce Key Effect Error Status : Type}
  {physical : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {storage : StorageAt physical pending}

def rootEntry (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S) :
    Option dispatch.subscription.Table :=
  (dispatch.root state).bind fun index => (dispatch.subscription.tables state).val[index.val]?

def rootClosed (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S) : Bool :=
  ((rootEntry dispatch state).map dispatch.subscription.closedOf).getD false

def rootRows (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S) : List Row :=
  ((rootEntry dispatch state).map dispatch.subscription.rowsOf).getD []

/-- Startup selects the unrestricted demand at the query instruction. The
directory can return no table when the initial demand was refused. -/
def RootRegisteredAt (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S)
    (instruction : Usize) : Prop :=
  let registry := dispatch.subscription
  RuntimeRegistry.At (registry.mapping (registry.ids state)) ((registry.tables state).val.map registry.demandOf) ∧
    registry.mapping (registry.ids state) ⟨instruction, rwlog_graph.demand.GroundKey.EMPTY⟩ = dispatch.root state

theorem RootRegisteredAt.selected {dispatch : RuntimeRootDispatch.Readout storage first allocated rows}
    {state : S} {instruction id : Usize} (registered : RootRegisteredAt dispatch state instruction)
    (root : dispatch.root state = some id) :
    ∃ table, (dispatch.subscription.tables state).val[id.val]? = some table ∧
      dispatch.subscription.demandOf table = ⟨instruction, rwlog_graph.demand.GroundKey.EMPTY⟩ := by
  have atId := (registered.1 _ id).mp (registered.2.trans root)
  rw [List.getElem?_map] at atId
  exact Option.map_eq_some_iff.mp atId

private def queryFields (storage : StorageAt physical pending) (first allocated : S → U64)
    (state : S) (closed : Bool) : advance.QueryState :=
  ⟨!(pending state).isEmpty, storage.debt state, first state, allocated state, closed⟩

/-- Public observations read the root through the very same registry and
table projection as activation, completion watches, and retained-row copy. -/
structure Readout (service : advance.Service S Status)
    (dispatch : RuntimeRootDispatch.Readout storage first allocated rows)
    (valid failed closed : S → Prop) where
  failure : S → Option Error
  failedAt : ∀ state, failed state ↔ (failure state).isSome = true
  render : core.result.Result Bool Error → Status
  completeResult : ∀ result, render result = render (.Ok true) → result = .Ok true
  unscheduled : Error
  instruction : S → Usize
  registered : ∀ state, valid state → RootRegisteredAt dispatch state (instruction state)
  selectedRows : ∀ state, rows state = rootRows dispatch state
  selectedSeal : ∀ state, closed state ↔ rootClosed dispatch state = true
  countCall : ∀ state, service.rows state = do
    let seen ← registry.query_progress dispatch.subscription.ports
      (dispatch.subscription.tables state).deref (dispatch.root state)
    match seen with
    | .Ok (_, count) => ok count
    | .Err _ => ok 0#usize
  statusCall : ∀ state, service.status state = do
    let seen ← registry.query_progress dispatch.subscription.ports
      (dispatch.subscription.tables state).deref (dispatch.root state)
    match seen with
    | .Ok (closed, _) =>
      let result ← advance.query_status (queryFields storage first allocated state closed)
        (failure state) dispatch.invalid unscheduled
      ok (render result)
    | .Err _ => .fail .panic

variable {service : advance.Service S Status}
  {dispatch : RuntimeRootDispatch.Readout storage first allocated rows} {valid failed closed : S → Prop}

noncomputable def Readout.status (readout : Readout service dispatch valid failed closed) (state : S) : Status :=
  readout.render (outcome (queryFields storage first allocated state (rootClosed dispatch state))
    (readout.failure state) readout.unscheduled)

private theorem Readout.progress (readout : Readout service dispatch valid failed closed) (state : S) (ready : valid state) :
    registry.query_progress dispatch.subscription.ports (dispatch.subscription.tables state).deref (dispatch.root state) ⦃ result =>
      ∃ count, result = .Ok (rootClosed dispatch state, count) ∧ count.val = (rows state).length ⦄ := by
  unfold registry.query_progress
  rw [readout.selectedRows state]
  cases selected : dispatch.root state with
  | none =>
    exact (WP.spec_ok _).mpr ⟨0#usize, by simp [rootClosed, rootEntry, selected],
      by simp [rootRows, rootEntry, selected]⟩
  | some id =>
    obtain ⟨table, installed, _⟩ := (readout.registered state ready).selected selected
    have ports := dispatch.subscription.portsLaw.toProgressPortAt
    apply WP.spec_mono (RuntimeRegistry.source_progress_spec _ _ _ ports _ id)
    intro result receipt
    cases result with
    | Err error =>
      have absent := receipt.2
      simp only [alloc.vec.Vec.deref, Slice.from_val] at absent
      rw [installed] at absent
      cases absent
    | Ok reading =>
      obtain ⟨flag, count⟩ := reading
      obtain ⟨actual, slot, sealed, length⟩ := receipt
      simp only [alloc.vec.Vec.deref, Slice.from_val] at slot
      rw [installed] at slot
      cases slot
      exact ⟨count, by simp [rootClosed, rootEntry, selected, installed, sealed],
        by simpa [rootRows, rootEntry, selected, installed] using length⟩

theorem Readout.count (readout : Readout service dispatch valid failed closed) (state : S) (ready : valid state) :
    service.rows state ⦃ count => count.val = (rows state).length ⦄ := by
  rw [readout.countCall]
  apply WP.spec_bind (readout.progress state ready)
  rintro _ ⟨count, rfl, length⟩
  exact (WP.spec_ok _).mpr length

theorem Readout.observe (readout : Readout service dispatch valid failed closed) (state : S) (ready : valid state) :
    service.status state ⦃ result => result = readout.status state ⦄ := by
  rw [readout.statusCall]
  apply WP.spec_bind (readout.progress state ready)
  rintro _ ⟨count, rfl, _⟩
  step with query_status_spec (queryFields storage first allocated state (rootClosed dispatch state))
    (readout.failure state) dispatch.invalid readout.unscheduled as ⟨result, classified⟩
  exact congrArg readout.render classified

theorem Readout.complete_seals (readout : Readout service dispatch valid failed closed)
    {state : S} (complete : readout.status state = readout.render (.Ok true)) : closed state ∧ ¬ failed state := by
  obtain ⟨sealed, clear⟩ := outcome_complete (readout.completeResult _ complete)
  refine ⟨(readout.selectedSeal state).mpr sealed, fun fault => ?_⟩
  have latched := (readout.failedAt state).mp fault
  simp [clear] at latched

end Observation
end RwLogVerified.RuntimeQuery
