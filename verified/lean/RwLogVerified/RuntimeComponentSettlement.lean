import RwLogVerified.RuntimeComponent
import RwLogVerified.RuntimeRootDispatch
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

/-- An operator receipt depends only on its own registration edges and
its retained output. The enclosing close supplies input availability. -/
theorem progress_of_operators {tables : TableSnapshot} {plan : DecodedPlan} {M : Interp}
    {demand : Usize → Demand} {observed : Demand → Assignment → Prop}
    {selected : Usize → Prop} {available : Demand → Prop}
    (locals : ∀ id, selected id → ∀ op, plan.nodes[(demand id).pc]? = some op →
      OperatorAt plan M tables demand observed id op)
    (inputs : ∀ id, selected id → ∀ {needed}, InputAt tables demand id needed → available needed) :
    Progress plan M (fun requested => ∃ id, selected id ∧ demand id = requested) (fun _ => observed) available := by
  refine ⟨by intros; assumption, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨id, active, rfl⟩ instruction
    cases locals id active .unit instruction with
    | pruned rejects => exact ⟨0, fun σ key => (rejects 0 σ ⟨key, .unit instruction⟩).elim⟩
    | unit covers => exact ⟨0, covers⟩
  · rintro _ lhs rhs ⟨id, active, rfl⟩ instruction
    cases locals id active (.equation lhs rhs) instruction with
    | pruned rejects => exact ⟨0, fun σ key equal => (rejects 0 σ ⟨key, .equation instruction equal⟩).elim⟩
    | equation covers => exact ⟨0, covers⟩
  · rintro _ guard ⟨id, active, rfl⟩ instruction
    cases locals id active (.domain guard) instruction with
    | pruned rejects => exact ⟨0, fun σ key fact => (rejects 0 σ ⟨key, .domain instruction fact⟩).elim⟩
    | domain covers => exact ⟨0, covers⟩
  · rintro _ left right ⟨id, active, rfl⟩ instruction
    cases locals id active (.choice left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | choice lhs rhs covers => exact Or.inr ⟨inputs id active lhs,
        inputs id active rhs, fun _ => ⟨0, covers⟩⟩
  · rintro _ left right ⟨id, active, rfl⟩ instruction
    cases locals id active (.both left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | both narrowedL narrowedR factsL factsR lhs rhs covers =>
      exact Or.inr ⟨_, _, _, _, narrowedL, narrowedR, factsL, factsR,
        inputs id active lhs, inputs id active rhs, fun _ => ⟨0, covers⟩⟩
  · rintro _ count body ⟨id, active, rfl⟩ instruction
    cases locals id active (.hide count body) instruction with
    | pruned rejects => exact Or.inl rejects
    | hide shifted child covers => exact Or.inr ⟨_, shifted, inputs id active child,
        fun _ => ⟨0, covers⟩⟩
  · rintro _ callee left right ⟨id, active, rfl⟩ instruction
    cases locals id active (.call callee left right) instruction with
    | pruned rejects => exact Or.inl rejects
    | call projected child covers => exact Or.inr ⟨_, projected, inputs id active child,
        fun _ => ⟨0, covers⟩⟩

/-- Follow only the installed readers. Their checked frontiers make the
source demands available for the scoped fixed-point completeness proof. -/
theorem progress {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64}
    {checked : Set Usize} (sealed : ComponentSeal tables marked root stamp checked) {plan : DecodedPlan} {M : Interp}
    {demand : Usize → Demand} {observed : Demand → Assignment → Prop}
    (locals : LocalReceipts plan M tables checked demand observed) :
    Progress plan M (Active tables checked demand) (fun _ => observed) (Available tables checked demand) := by
  have active : (fun wanted => ∃ id, (id ∈ checked ∧ tables.closed id = false) ∧ demand id = wanted) =
      Active tables checked demand := by
    funext wanted
    apply propext
    exact ⟨fun ⟨id, ⟨mem, openTable⟩, same⟩ => ⟨id, mem, openTable, same⟩,
      fun ⟨id, mem, openTable, same⟩ => ⟨id, ⟨mem, openTable⟩, same⟩⟩
  rw [← active]
  exact progress_of_operators (fun id selected => locals id selected.1 selected.2)
    (fun _ selected {_} edge => available_input sealed selected.1 selected.2 edge)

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

section ReleasedTable

open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)

variable {S Job Row Reduce Key Effect Error : Type}
  {physical : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {storage : StorageAt physical pending}

/-- Decode a demand directly from the native registry entry. -/
def registryDemand (identify : Usize → GTerm) (raw : rwlog_graph.activation.Demand) : Demand :=
  ⟨raw.instruction.val, decodeBindings identify raw.key⟩

/-- The visited component at the released snapshot, with exact native demand
reads at release and at the snapshot that observes its retained answers. -/
structure AtReleasedSeal (dispatch : RuntimeRootDispatch.Readout storage first allocated rows)
    (native : completion.ComponentGraph S) (stamped released state : S)
    (finished : completion.ComponentProbe) (target : Usize)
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
  began : completion.begin_component native initial target stamp = .ok (.Ok probe, graph)
  walk : RuntimeComponent.SuccessfulWalk native marks view graph probe target stamped finished
  releaseFrame : view released = view stamped
  closedAt : ∀ id, (view released).closed id =
    (((dispatch.subscription.tables released).val[id.val]?).map dispatch.subscription.closedOf).getD false
  opened : (view released).closed target = false
  releasedDemands : ∀ id entry, (dispatch.subscription.tables released).val[id.val]? = some entry →
    demand id = registryDemand identify (dispatch.subscription.demandOf entry)
  observedDemands : ∀ id entry, (dispatch.subscription.tables state).val[id.val]? = some entry →
    demand id = registryDemand identify (dispatch.subscription.demandOf entry)
  locals : ∀ checked, ComponentSeal (view released) (marks stamped) target stamp checked →
    LocalReceipts plan M (view released) checked demand observed

variable {dispatch : RuntimeRootDispatch.Readout storage first allocated rows}
  {native : completion.ComponentGraph S} {stamped released state : S}
  {finished : completion.ComponentProbe} {target : Usize} {plan : DecodedPlan}
  {M : Interp} {identify : Usize → GTerm} {observed : Demand → Assignment → Prop}

/-- Earlier completeness is used only for a closed slot actually read in the
released native registry. -/
def AtReleasedSeal.Earlier
    (receipt : AtReleasedSeal dispatch native stamped released state finished target plan M identify observed) : Prop :=
  ∀ id entry, (dispatch.subscription.tables released).val[id.val]? = some entry →
    (receipt.view released).closed id = true →
    Saved (plan := plan) (M := M) (registryDemand identify (dispatch.subscription.demandOf entry)) (fun _ => observed)

/-- A true closed bit at release certifies an occupied slot. -/
theorem AtReleasedSeal.closed_read
    (receipt : AtReleasedSeal dispatch native stamped released state finished target plan M identify observed)
    {id : Usize} (closed : (receipt.view released).closed id = true) :
    ∃ entry, (dispatch.subscription.tables released).val[id.val]? = some entry ∧ dispatch.subscription.closedOf entry = true := by
  rw [receipt.closedAt id] at closed
  cases stored : (dispatch.subscription.tables released).val[id.val]? with
  | none => simp [stored] at closed
  | some entry => exact ⟨entry, rfl, by simpa [stored] using closed⟩

/-- Transport a carried saved-slot invariant to an earlier input read at
release. The physical frame keeps the same occupied slot and native demand. -/
theorem AtReleasedSeal.earlier_of_slots
    (receipt : AtReleasedSeal dispatch native stamped released state finished target plan M identify observed)
    {prior : S}
    (kept : ∀ id entry, (dispatch.subscription.tables released).val[id.val]? = some entry →
      (receipt.view released).closed id = true → ∃ old,
        (dispatch.subscription.tables prior).val[id.val]? = some old ∧ dispatch.subscription.closedOf old = true ∧
        dispatch.subscription.demandOf old = dispatch.subscription.demandOf entry)
    (saved : ∀ (id : Usize) entry, (dispatch.subscription.tables prior).val[id.val]? = some entry →
      dispatch.subscription.closedOf entry = true →
      Saved (plan := plan) (M := M) (registryDemand identify (dispatch.subscription.demandOf entry)) (fun _ => observed)) :
    receipt.Earlier := by
  intro id entry stored closed
  obtain ⟨old, oldAt, oldClosed, sameDemand⟩ := kept id entry stored closed
  rw [← sameDemand]
  exact saved id old oldAt oldClosed

/-- A completed native component walk saves the scoped demand of its actual
released target. Prior closed inputs come from a separate saved-slot invariant. -/
theorem AtReleasedSeal.saved
    (receipt : AtReleasedSeal dispatch native stamped released state finished target plan M identify observed)
    {entry : dispatch.subscription.Table}
    (stored : (dispatch.subscription.tables state).val[target.val]? = some entry)
    (earlier : receipt.Earlier) (sound : Supported plan M (fun _ => observed)) :
    Saved (plan := plan) (M := M) (registryDemand identify (dispatch.subscription.demandOf entry)) (fun _ => observed) := by
  obtain ⟨_, checked, known⟩ :=
    RuntimeComponent.sealed_component_spec receipt.graphLaw receipt.host receipt.fresh receipt.began receipt.walk
  have sealed : ComponentSeal (receipt.view released) (receipt.marks stamped) target receipt.stamp checked := by
    rw [receipt.releaseFrame]
    exact known
  have inputs (id : Usize) (closed : (receipt.view released).closed id = true) :
      Saved (plan := plan) (M := M) (receipt.demand id) (fun _ => observed) := by
    obtain ⟨priorEntry, priorAt, _⟩ := receipt.closed_read closed
    rw [receipt.releasedDemands id priorEntry priorAt]
    exact earlier id priorEntry priorAt closed
  rw [← receipt.observedDemands target entry stored]
  exact saved_root sealed (receipt.locals checked sealed) inputs sound

end ReleasedTable

end RwLogVerified.RuntimeComponentSettlement
