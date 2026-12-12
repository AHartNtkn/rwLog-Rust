import RwLogVerified.RuntimeComponent
import RwLogVerified.RuntimeQuery
import RwLogVerified.RuntimeDemandDecoding

/-! Checked table frontiers and local operator receipts yield a saved
relation at the physically selected root. -/

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect DemandSemantics

namespace RwLogVerified.RuntimeComponentSettlement

open RuntimeComponent (ComponentSeal TableSnapshot registered)
open RuntimeDemand (decodeBindings)

/-- A prerequisite is the decoded demand of an actual registered input. -/
def InputAt (tables : TableSnapshot) (demand : Usize → Demand) (target : Usize) (needed : Demand) : Prop :=
  ∃ input ∈ registered tables target, demand input.source = needed

abbrev Active (tables : TableSnapshot) (checked : Set Usize) (demand : Usize → Demand) (wanted : Demand) : Prop :=
  ∃ id ∈ checked, tables.closed id = false ∧ demand id = wanted

abbrev Available (tables : TableSnapshot) (checked : Set Usize) (demand : Usize → Demand) (wanted : Demand) : Prop :=
  ∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demand id = wanted

/-- One physical producer's idle boundary. Operands are named by their
installed readers and the transfer observes the retained output rows. -/
inductive OperatorAt (plan : DecodedPlan) (M : Interp) (tables : TableSnapshot) (demand : Usize → Demand)
    (observed : Demand → Assignment → Prop) (target : Usize) : DecodedInstruction → Prop where
  | empty : OperatorAt plan M tables demand observed target .empty
  | pruned {op} : EmptyDemand plan M (demand target) → OperatorAt plan M tables demand observed target op
  | unit : (∀ σ, Holds (demand target).key σ → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target .unit
  | equation {lhs rhs} : (∀ σ, Holds (demand target).key σ → lhs.bind σ = rhs.bind σ → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.equation lhs rhs)
  | domain {guard} : (∀ σ, Holds (demand target).key σ → guard.bind σ ∈ M → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.domain guard)
  | choice {left right} :
      InputAt tables demand target ⟨left, (demand target).key⟩ →
      InputAt tables demand target ⟨right, (demand target).key⟩ →
      (∀ σ, observed ⟨left, (demand target).key⟩ σ ∨ observed ⟨right, (demand target).key⟩ σ →
        observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.choice left right)
  | both {left right leftFacts rightFacts leftKey rightKey} :
      Narrowed (demand target).key rightFacts leftKey → Narrowed (demand target).key leftFacts rightKey →
      (∀ depth σ, plan.DerivesWithin M depth left σ → Holds leftFacts σ) →
      (∀ depth σ, plan.DerivesWithin M depth right σ → Holds rightFacts σ) →
      InputAt tables demand target ⟨left, leftKey⟩ → InputAt tables demand target ⟨right, rightKey⟩ →
      (∀ σ, observed ⟨left, leftKey⟩ σ → observed ⟨right, rightKey⟩ σ → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.both left right)
  | hide {count body bodyKey} :
      Shifted count (demand target).key bodyKey → InputAt tables demand target ⟨body, bodyKey⟩ →
      (∀ σ (locals : Fin count → GTerm), observed ⟨body, bodyKey⟩ (σ.enter locals) → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.hide count body)
  | call {callee left right bodyKey} :
      ProjectsCall (demand target).key bodyKey left right → InputAt tables demand target ⟨callee, bodyKey⟩ →
      (∀ σ τ, Holds (demand target).key σ → τ 0 = σ left → τ 1 = σ right →
        observed ⟨callee, bodyKey⟩ τ → observed (demand target) σ) →
      OperatorAt plan M tables demand observed target (.call callee left right)

/-- The checked operators are interpreted at one retained snapshot, with
one receipt for each decoded instruction in an open checked table. -/
def LocalReceipts (plan : DecodedPlan) (M : Interp) (tables : TableSnapshot) (checked : Set Usize)
    (demand : Usize → Demand) (observed : Demand → Assignment → Prop) : Prop :=
  ∀ id ∈ checked, tables.closed id = false → ∀ op,
    plan.nodes[(demand id).pc]? = some op → OperatorAt plan M tables demand observed id op

private theorem available_input {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64}
    {checked : Set Usize} {demand : Usize → Demand} {id : Usize} {needed : Demand}
    (sealed : ComponentSeal tables marked root stamp checked) (member : id ∈ checked)
    (openTarget : tables.closed id = false) (input : InputAt tables demand id needed) :
    Available tables checked demand needed := by
  obtain ⟨registration, installed, same⟩ := input
  exact ⟨registration.source, ((sealed.readers id member openTarget).2 registration installed).2.symm, same⟩

/-- Follow only the installed readers. Their checked frontiers make the
source demands available for the scoped fixed-point completeness proof. -/
theorem progress {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64} {checked : Set Usize}
    (sealed : ComponentSeal tables marked root stamp checked) {plan : DecodedPlan} {M : Interp}
    {demand : Usize → Demand} {observed : Demand → Assignment → Prop}
    (locals : LocalReceipts plan M tables checked demand observed) :
    Progress plan M (Active tables checked demand) (fun _ => observed) (Available tables checked demand) := by
  refine ⟨by intros; assumption, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable .unit instruction with
    | pruned rejects => exact ⟨0, fun σ key => (rejects 0 σ ⟨key, .unit instruction⟩).elim⟩
    | unit covers => exact ⟨0, covers⟩
  · rintro _ lhs rhs ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.equation lhs rhs) instruction with
    | pruned rejects => exact ⟨0, fun σ key equal => (rejects 0 σ ⟨key, .equation instruction equal⟩).elim⟩
    | equation covers => exact ⟨0, covers⟩
  · rintro _ guard ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.domain guard) instruction with
    | pruned rejects => exact ⟨0, fun σ key fact => (rejects 0 σ ⟨key, .domain instruction fact⟩).elim⟩
    | domain covers => exact ⟨0, covers⟩
  · rintro _ left right ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.choice left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | choice lhs rhs covers => exact Or.inr ⟨available_input sealed member openTable lhs,
        available_input sealed member openTable rhs, fun _ => ⟨0, covers⟩⟩
  · rintro _ left right ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.both left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | both narrowedL narrowedR factsL factsR lhs rhs covers =>
      exact Or.inr ⟨_, _, _, _, narrowedL, narrowedR, factsL, factsR,
        available_input sealed member openTable lhs, available_input sealed member openTable rhs, fun _ => ⟨0, covers⟩⟩
  · rintro _ count body ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.hide count body) instruction with
    | pruned rejects => exact Or.inl rejects
    | hide shifted child covers => exact Or.inr ⟨_, shifted, available_input sealed member openTable child,
        fun _ => ⟨0, covers⟩⟩
  · rintro _ callee left right ⟨id, member, openTable, rfl⟩ instruction
    cases locals id member openTable (.call callee left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | call projected child covers => exact Or.inr ⟨_, projected, available_input sealed member openTable child,
        fun _ => ⟨0, covers⟩⟩

/-- A component seal uses already saved closed dependencies and the local
receipts of its checked open members. -/
theorem saved_root {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64} {checked : Set Usize}
    (sealed : ComponentSeal tables marked root stamp checked) {plan : DecodedPlan} {M : Interp}
    {demand : Usize → Demand} {observed : Demand → Assignment → Prop}
    (locals : LocalReceipts plan M tables checked demand observed)
    (earlier : ∀ id, tables.closed id = true → Saved (plan := plan) (M := M) (demand id) (fun _ => observed))
    (sound : Supported plan M (fun _ => observed)) :
    Saved (plan := plan) (M := M) (demand root) (fun _ => observed) := by
  refine ⟨0, fun depth σ allowed => ?_⟩
  exact (sealed.root_exact demand earlier (progress sealed locals) sound σ).mpr ⟨depth, allowed⟩

section PublishedRoot

open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)

variable {S Job Row Reduce Key Effect Error Status : Type}
  {physical : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {storage : StorageAt physical pending}
  {dispatch : RuntimeRootDispatch.Readout storage first allocated rows}
  {queryService : advance.Service S Status} {valid failed closed : S → Prop}

/-- Identify the actual producer selected by the public query readout and
read decoded demands from its native registry. -/
structure PublishedReadout (query : RuntimeQuery.Readout queryService dispatch valid failed closed)
    (state : S) (root : Usize) (plan : DecodedPlan) (identify : Usize → GTerm) (demand : Usize → Demand) : Prop where
  ready : valid state
  selected : dispatch.root state = some root
  address : (query.instruction state).val = plan.root
  demands : ∀ id table, (dispatch.subscription.tables state).val[id.val]? = some table →
    demand id = ⟨(dispatch.subscription.demandOf table).instruction.val,
      decodeBindings identify (dispatch.subscription.demandOf table).key⟩

/-- The query selects the unrestricted demand at its compiled root. -/
theorem PublishedReadout.root_demand {query : RuntimeQuery.Readout queryService dispatch valid failed closed}
    {state : S} {root : Usize} {plan : DecodedPlan} {identify : Usize → GTerm} {demand : Usize → Demand}
    (published : PublishedReadout query state root plan identify demand) : demand root = ⟨plan.root, []⟩ := by
  obtain ⟨table, stored, key⟩ := (query.registered state published.ready).selected published.selected
  rw [published.demands root table stored, key]
  simp [published.address, decodeBindings, RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]

/-- Transfer component completeness to the same unrestricted root read by
`RuntimeQuery`. Instantiate `observed` with the final retained registry. -/
theorem saved_at_published_root {query : RuntimeQuery.Readout queryService dispatch valid failed closed}
    {state : S} {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64} {checked : Set Usize}
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {demand : Usize → Demand} {observed : Demand → Assignment → Prop}
    (sealed : ComponentSeal tables marked root stamp checked)
    (published : PublishedReadout query state root plan identify demand)
    (locals : LocalReceipts plan M tables checked demand observed)
    (earlier : ∀ id, tables.closed id = true → Saved (plan := plan) (M := M) (demand id) (fun _ => observed))
    (sound : Supported plan M (fun _ => observed)) :
    Saved (plan := plan) (M := M) ⟨plan.root, []⟩ (fun _ => observed) :=
  published.root_demand ▸ saved_root sealed locals earlier sound

/-- A successful walk ends at the stamped snapshot returned by the native
visit, before release and the physical table seal. Operator receipts
interpret the settled frontiers against the public retained registry. -/
structure AtPublishedSeal (query : RuntimeQuery.Readout queryService dispatch valid failed closed)
    (native : completion.ComponentGraph S) (stamped released state : S)
    (finished : completion.ComponentProbe) (root : Usize)
    (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (observed : Demand → Assignment → Prop) where
  marks : S → Usize → U64
  dependencies : S → Usize → Option RuntimeComponent.Dependencies
  view : S → TableSnapshot
  initial : S
  graph : S
  stamp : U64
  probe : completion.ComponentProbe
  demand : Usize → Demand
  graphLaw : RuntimeComponent.GraphAt native marks dependencies
  host : RuntimeComponent.QuietHost native dependencies view
  fresh : ∀ id, marks initial id ≠ stamp
  began : completion.begin_component native initial root stamp = .ok (.Ok probe, graph)
  walk : RuntimeComponent.SuccessfulWalk native marks view graph probe root stamped finished
  releaseFrame : view released = view stamped
  closedAt : ∀ id, (view released).closed id =
    (((dispatch.subscription.tables released).val[id.val]?).map dispatch.subscription.closedOf).getD false
  opened : (view released).closed root = false
  published : PublishedReadout query state root plan identify demand
  locals : ∀ checked, ComponentSeal (view released) (marks stamped) root stamp checked →
    LocalReceipts plan M (view released) checked demand observed
  earlier : ∀ id, (view released).closed id = true → Saved (plan := plan) (M := M) (demand id) (fun _ => observed)

/-- Marked membership and current frontiers are derived from the actual
native walk. Only operators and already closed dependencies supply
semantic inputs to the component proof. -/
theorem AtPublishedSeal.saved {query : RuntimeQuery.Readout queryService dispatch valid failed closed}
    {native : completion.ComponentGraph S} {stamped released state : S}
    {finished : completion.ComponentProbe} {root : Usize}
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {observed : Demand → Assignment → Prop}
    (receipt : AtPublishedSeal query native stamped released state finished root plan M identify observed)
    (sound : Supported plan M (fun _ => observed)) :
    Saved (plan := plan) (M := M) ⟨plan.root, []⟩ (fun _ => observed) := by
  obtain ⟨_, checked, known⟩ :=
    RuntimeComponent.sealed_component_spec receipt.graphLaw receipt.host receipt.fresh receipt.began receipt.walk
  have sealed : ComponentSeal (receipt.view released) (receipt.marks stamped) root receipt.stamp checked := by
    rw [receipt.releaseFrame]
    exact known
  exact saved_at_published_root sealed receipt.published (receipt.locals checked sealed) receipt.earlier sound

end PublishedRoot

end RwLogVerified.RuntimeComponentSettlement
