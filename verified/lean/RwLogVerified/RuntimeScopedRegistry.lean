import RwLogVerified.RuntimeActivationDispatch
import RwLogVerified.RuntimeOpenCalls
import RwLogVerified.RuntimePublication

/-! A scoped reader records the source demand it watches and the decoded
call or hide that installed it. Its mapped draft uses the same row. -/

namespace RwLogVerified.RuntimeScopedRegistry

open Aeneas Aeneas.Std alloc.vec RwLog RwLog.Runtime RwLog.Runtime.ScopedEngineCorrect
open DemandSemantics
open RwLogAnswers.ScopeAssembly (TransferMeaningInterp)
open RuntimeDemand (decodeBindings)
open RuntimeActivation (ActivationAt Subscribes)
open RuntimePublication (scopedConsumer)
open rwlog_graph
open rwlog_agenda
open rwlog_answers.assemble (PortMap)

def decodeDemand (identify : Usize → GTerm) (demand : activation.Demand) : Demand :=
  ⟨demand.instruction.val, decodeBindings identify demand.key⟩

def portMap : activation.Route → Option PortMap
  | .Forward => none
  | .Transport left right => some (.Transport left right)
  | .Hide count => some (.Hide count)

/-- An installed scoped reader follows the effective instruction. A
resumed activation also carries the resolution back to its owner. -/
def RouteAt (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (source owner : activation.Demand) (route : PortMap) : Prop :=
  ∃ effective : Usize,
    (match route with
    | .Hide count => plan.nodes[effective.val]? = some (.hide count.val source.instruction.val) ∧
        Shifted count.val (decodeBindings identify owner.key) (decodeBindings identify source.key)
    | .Transport left right => plan.nodes[effective.val]? = some (.call source.instruction.val left.val right.val) ∧
        ProjectsCall (decodeBindings identify owner.key) (decodeBindings identify source.key) left.val right.val) ∧
    (effective = owner.instruction ∨ Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective))

theorem RouteAt.of_subscription {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {owner : activation.Demand} {resolved : Option Usize}
    {event : activation.Activation} {edge : activation.Subscription} {route : PortMap}
    (selected : ActivationAt plan M pattern identify valid (resolved.getD owner.instruction) owner.key (.Ok event))
    (part : Subscribes event edge) (mapped : portMap edge.route = some route)
    (backed : ∀ address, resolved = some address →
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction address)) :
    RouteAt plan M identify edge.demand owner route := by
  have resolution : resolved.getD owner.instruction = owner.instruction ∨
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction (resolved.getD owner.instruction)) := by
    cases chosen : resolved with
    | none => exact .inl rfl
    | some address => exact .inr (backed address chosen)
  cases event <;> try contradiction
  case Subscribe first second =>
    cases second with
    | none =>
      obtain rfl : edge = first := by simpa [Subscribes] using part
      cases native : edge.route with
      | Forward => simp [portMap, native] at mapped
      | Transport left right =>
        have same : PortMap.Transport left right = route := by simpa [portMap, native] using mapped
        subst route
        simp only [ActivationAt, native] at selected
        exact ⟨_, ⟨selected.1, selected.2.2.2⟩, resolution⟩
      | Hide count =>
        have same : PortMap.Hide count = route := by simpa [portMap, native] using mapped
        subst route
        simp only [ActivationAt, native] at selected
        exact ⟨_, ⟨selected.1, selected.2.2.2⟩, resolution⟩
    | some second =>
      obtain ⟨firstForward, secondForward, _, _, _⟩ := selected
      rcases (show edge = first ∨ some second = some edge from part) with rfl | same
      · simp [portMap, firstForward] at mapped
      · obtain rfl := Option.some.inj same
        simp [portMap, secondForward] at mapped

theorem RouteAt.extend {before after : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {source owner : activation.Demand} {route : PortMap} (registered : RouteAt before M identify source owner route)
    (kept : before.nodes.toList <+: after.nodes.toList) : RouteAt after M identify source owner route := by
  obtain ⟨effective, selected, resolution⟩ := registered
  have keep {code : DecodedInstruction} (read : before.nodes[effective.val]? = some code) :
      after.nodes[effective.val]? = some code := by
    obtain ⟨tail, appended⟩ := kept
    have stored : before.nodes.toList[effective.val]? = some code := by simpa using read
    have final : after.nodes.toList[effective.val]? = some code := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
    simpa using final
  refine ⟨effective, ?_, ?_⟩
  · cases route <;> exact ⟨keep selected.1, selected.2⟩
  · rcases resolution with same | resumed
    · exact .inl same
    · obtain ⟨resume⟩ := resumed
      exact .inr ⟨resume.extend kept⟩

theorem portMap_consumer {target : Usize} {route : PortMap} {native : activation.Route}
    (mapped : portMap native = some route) :
    RuntimeActivationDispatch.consumerFor target native = scopedConsumer target route := by
  cases native with
  | Forward => cases mapped
  | Transport left right => cases Option.some.inj mapped; rfl
  | Hide count => cases Option.some.inj mapped; rfl

theorem consumer_portMap {target : Usize} {route : PortMap} {native : activation.Route}
    (mapped : RuntimeActivationDispatch.consumerFor target native = scopedConsumer target route) :
    portMap native = some route := by
  cases native <;> cases route <;> cases mapped <;> rfl

/-- The registered slot has the observed scope operation and the source
and owner are the exact native demands at the two physical addresses. -/
def InstalledAt {Table : Type} (demandOf : Table → activation.Demand)
    (readers : Table → Vec (delivery.Reader delivery.Consumer)) (tables : List Table)
    (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (source cursor target : Usize) (route : PortMap) : Prop :=
  ∃ child owner,
    (tables[source.val]?).map demandOf = some child ∧
    (tables[target.val]?).map demandOf = some owner ∧
    ((RuntimeRegistry.readerList readers tables source.val)[cursor.val]?).map delivery.Reader.route =
      some (scopedConsumer target route) ∧
    RouteAt plan M identify child owner route

/-- Turn the actual registry receipt into a usable scoped reader.
The caller supplies the retained owner table after the write. -/
theorem InstalledAt.of_registered {Table Row : Type}
    {demandOf : Table → activation.Demand} {rowsOf : Table → List Row} {closedOf : Table → Bool}
    {readers : Table → Vec (delivery.Reader delivery.Consumer)} {before after : List Table}
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {edge : activation.Subscription} {owner : activation.Demand} {target : Usize}
    {receipt : registry.Registration} {route : PortMap}
    (registered : RuntimeRegistry.SubscribedAt demandOf rowsOf closedOf readers before after edge.demand
      (RuntimeActivationDispatch.consumerFor target edge.route) receipt)
    (ownerAt : (after[target.val]?).map demandOf = some owner)
    (mapped : portMap edge.route = some route)
    (checked : RouteAt plan M identify edge.demand owner route) :
    InstalledAt demandOf readers after plan M identify receipt.source receipt.reader target route := by
  obtain ⟨entry, stored, child, cursor, _⟩ := registered.selected
  refine ⟨edge.demand, owner, ?_, ownerAt, ?_, checked⟩
  · simp [stored, child]
  · simp only [RuntimeRegistry.readerList, stored, Option.map_some, Option.getD_some, cursor]
    rw [portMap_consumer mapped]

theorem InstalledAt.extend {Table : Type} {demandOf : Table → activation.Demand}
    {readers : Table → Vec (delivery.Reader delivery.Consumer)} {tables : List Table}
    {before after : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {source cursor target : Usize} {route : PortMap}
    (installed : InstalledAt demandOf readers tables before M identify source cursor target route)
    (kept : before.nodes.toList <+: after.nodes.toList) :
    InstalledAt demandOf readers tables after M identify source cursor target route := by
  obtain ⟨child, owner, childAt, ownerAt, cursorAt, checked⟩ := installed
  exact ⟨child, owner, childAt, ownerAt, cursorAt, checked.extend kept⟩

section Consumption

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (RuntimeConsume.Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row Reduce Key))}
variable {first allocated : S → U64} {rows : S → List Row}

def mappedJob (readout : RuntimeConsume.Readout service pending first allocated rows) (row : Row) :
    PortMap → Job
  | .Transport left right => readout.transportJob row left right
  | .Hide count => readout.hideJob row count

def mappedEnforce (readout : RuntimeConsume.Readout service pending first allocated rows)
    (state : S) (target : Usize) : PortMap → Bool
  | .Transport _ _ => readout.enforceKey state target
  | .Hide _ => false

/-- The kernel born from a scoped reader retains the exact physical row,
operation, and native key flag. The stored reader proves which source
and owner demands authorize that operation. -/
theorem InstalledAt.consume_kernel
    {readout : RuntimeConsume.Readout service pending first allocated rows}
    {Table : Type} {demandOf : Table → activation.Demand} {rowsOf : Table → List Row}
    {readers : Table → Vec (delivery.Reader delivery.Consumer)} {tables : List Table}
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {before : S}
    {source cursor target : Usize} {route : PortMap}
    {ticket : queue.Ticketed (RuntimeConsume.Work Job Row Reduce Key)}
    (installed : InstalledAt demandOf readers tables plan M identify source cursor target route)
    (readerRead : (readout.read.readers before source).val = RuntimeRegistry.readerList readers tables source.val)
    (rowRead : (readout.read.rows before source).val = (tables[source.val]?.map rowsOf).getD [])
    (origin : readout.ConsumeKernelOrigin before source cursor ticket) :
    ∃ (child owner : activation.Demand) (entry : Table) (delivered : delivery.Delivered delivery.Consumer Row)
      (updated : Vec (delivery.Reader delivery.Consumer)),
      tables[source.val]? = some entry ∧ demandOf entry = child ∧
      (tables[target.val]?).map demandOf = some owner ∧
      (rowsOf entry)[delivered.consumed.position.row.val]? = some delivered.row ∧
      RouteAt plan M identify child owner route ∧
      readout.native.take_payload before source cursor = .ok (.Ok delivered, readout.read.install before source updated) ∧
      let submittedFrom := readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt
      ticket = ⟨allocated before, .Kernel target (allocated before)
        (mappedJob readout delivered.row route) (mappedEnforce readout submittedFrom target route)⟩ := by
  obtain ⟨child, owner, childAt, ownerAt, readerAt, checked⟩ := installed
  obtain ⟨entry, stored, named⟩ := Option.map_eq_some_iff.mp childAt
  obtain ⟨delivered, updated, called, payload, queued⟩ := origin
  have selected := payload.2.2.1
  rw [readerRead] at selected
  have same := Option.some.inj (selected.symm.trans readerAt)
  have retained := payload.2.1
  rw [rowRead, stored] at retained
  refine ⟨child, owner, entry, delivered, updated, stored, named, ownerAt, retained, checked, called, ?_⟩
  cases route <;> simpa only [same, scopedConsumer, mappedJob, mappedEnforce] using queued

end Consumption

private theorem enter_from_outer (outer inner : Optimized.Assignment) (count : Nat)
    (slots : ∀ slot, inner (slot + count) = outer slot) :
    outer.enter (fun slot : Fin count => inner slot.val) = inner := by
  funext slot
  by_cases localSlot : slot < count
  · simp [Optimized.Assignment.enter, localSlot]
  · have index : slot - count + count = slot := Nat.sub_add_cancel (Nat.le_of_not_gt localSlot)
    simpa [Optimized.Assignment.enter, localSlot, index] using (slots (slot - count)).symm

/-- A mapped kernel may produce an assignment before the outer key is
checked. Its exact Hide or Call derivation already holds. -/
theorem RouteAt.derives {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {source owner : activation.Demand} {route : PortMap}
    (registered : RouteAt plan M identify source owner route)
    {row : RwLogAnswers.Row} {σ : Optimized.Assignment}
    (input : ∀ τ, row.ValidInterp M τ → ∃ depth, plan.DerivesWithin M depth source.instruction.val τ)
    (transferred : TransferMeaningInterp M route row σ) :
    ∃ depth, plan.DerivesWithin M depth owner.instruction.val σ := by
  obtain ⟨effective, selected, resolution⟩ := registered
  have found : ∃ depth, plan.DerivesWithin M depth effective.val σ := by
    cases route with
    | Hide count =>
      obtain ⟨inner, valid, agrees⟩ := transferred
      obtain ⟨depth, child⟩ := input inner valid
      have same := enter_from_outer σ inner count.val agrees
      exact ⟨depth, .hide (χ := fun slot : Fin count.val => inner slot.val) selected.1 (same.symm ▸ child)⟩
    | Transport left right =>
      obtain ⟨inner, valid, lhs, rhs⟩ := transferred
      obtain ⟨depth, child⟩ := input inner valid
      exact ⟨depth + 1, .call selected.1 lhs rhs child⟩
  rcases resolution with rfl | resumed
  · exact found
  · obtain ⟨resume⟩ := resumed
    obtain ⟨depth, produced⟩ := found
    exact resume.backing [] σ depth ⟨by simp [DemandSemantics.Holds], produced⟩

/-- Hide inherits the original key from the shifted source demand. -/
theorem RouteAt.hide_key {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {source owner : activation.Demand} {count : Usize}
    (registered : RouteAt plan M identify source owner (.Hide count))
    {row : RwLogAnswers.Row} {σ : Optimized.Assignment}
    (input : ∀ τ, row.ValidInterp M τ → Holds (decodeBindings identify source.key) τ)
    (transferred : TransferMeaningInterp M (.Hide count) row σ) :
    Holds (decodeBindings identify owner.key) σ := by
  obtain ⟨_, selected, _⟩ := registered
  obtain ⟨inner, valid, agrees⟩ := transferred
  have aligned := enter_from_outer σ inner count.val agrees
  have keyed := input inner valid
  rw [← aligned] at keyed
  exact (shifted_holds selected.2 σ _).mp keyed

end RwLogVerified.RuntimeScopedRegistry
