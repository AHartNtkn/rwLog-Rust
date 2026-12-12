import RwLogVerified.RuntimeJoinService
import RwLogVerified.RuntimeSealPrefix
import RwLogVerified.RuntimeSealTrace
import RwLogVerified.RuntimeComponentSettlement

/-! Ordinary completion uses the registered input frontiers and their
saved buffers. An empty join input refutes the restricted conjunction. -/

namespace RwLogVerified.RuntimeOrdinarySeal

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open rwlog_agenda
open completion (Input InputProgress ReaderFrontier)
open RuntimeCompletion (Drained ProgressAt Ready RegisteredInputAt RegisteredProgressAt)

/-- The installed inputs and conjunction flag read by the native Engine. -/
def inputLayout : RuntimeActivationDispatch.Inputs → Bool × Option Input × Option Input
  | .independent => (false, none, none)
  | .forward first second => (false, some first, second)
  | .join left right => (true, some left, some right)
  | .probe input _ => (false, some input, none)

section NativeInputs

open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSnapshot (TableRead registryTables)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {physical : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  (readout : PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)

/-- The ordinary closure callback reads installed slots and calls the
extracted registered-reader progress check. -/
structure NativeInputs where
  native : completion.ReaderFrontiers S Error
  read : S → Input → core.result.Result ReaderFrontier Error
  frontier : ∀ state input, native.reader_frontier state input ⦃ out => out = read state input ⦄
  call : ∀ state target,
    let (join, left, right) := inputLayout (readout.activation.inputs state target)
    completion.registered_progress native state join left right = .ok (physical.closure.inputs state target)
  stored : ∀ state input cursor, read state input = .Ok cursor →
    ∃ entry : TableRead, (registryTables readout.rootDispatch state)[input.source.val]? = some entry ∧
      cursor.closed = RuntimeSealReadout.bit readout.rootDispatch state input.source ∧ cursor.rows.val = entry.rows.length

theorem NativeInputs.registered (inputs : NativeInputs readout)
    {state : S} {table : Usize} {join : Bool} {left right : InputProgress}
    (called : physical.closure.inputs state table = .Ok (join, left, right)) :
    let layout := inputLayout (readout.activation.inputs state table)
    RegisteredProgressAt (inputs.read state) layout.1 layout.2.1 layout.2.2 (.Ok (join, left, right)) := by
  generalize fields : inputLayout (readout.activation.inputs state table) = layout
  obtain ⟨nativeJoin, first, second⟩ := layout
  have read := inputs.call state table
  rw [fields] at read
  dsimp only at read
  have exactRead := RuntimeCompletion.registered_progress_spec inputs.native state (inputs.read state)
    (inputs.frontier state) nativeJoin first second
  rw [read, called, WP.spec_ok] at exactRead
  exact exactRead

end NativeInputs

/-- An absent reader does not grant availability of a source relation. -/
def InputDemand (slotDemand : Usize → Option Demand) (input : Option Input) (demand : Demand) : Prop :=
  ∃ actual, input = some actual ∧ slotDemand actual.source = some demand

def Available (slotDemand : Usize → Option Demand) (target : Demand)
    (left right : Option Input) (demand : Demand) : Prop :=
  demand = target ∨ InputDemand slotDemand left demand ∨ InputDemand slotDemand right demand

/-- The native observation reads one source slot and its retained rows.
The empty-buffer implication is a physical row readout. -/
structure FrontierReads {Error : Type} (read : Input → core.result.Result ReaderFrontier Error)
    (slotDemand : Usize → Option Demand) (closed : Usize → Bool) (rows : Demand → Assignment → Prop) : Prop where
  closed : ∀ input frontier, read input = .Ok frontier → frontier.closed = closed input.source
  empty : ∀ input frontier demand, read input = .Ok frontier → slotDemand input.source = some demand →
    frontier.closed = true → frontier.rows.val = 0 → rows demand = (∅ : Set Assignment)

section Snapshots

variable {Error : Type} {read : Input → core.result.Result ReaderFrontier Error}
variable {slotDemand : Usize → Option Demand} {closed : Usize → Bool} {plan : DecodedPlan} {M : Interp}
variable {rows : Demand → Assignment → Prop}

/-- Such a source was already sealed, and its exact saved rows can be
read at the current report snapshot. -/
def ClosedSaved (plan : DecodedPlan) (M : Interp) (slotDemand : Usize → Option Demand)
    (closed : Usize → Bool) (rows : Demand → Assignment → Prop) : Prop :=
  ∀ source demand, closed source = true → slotDemand source = some demand →
    Saved (plan := plan) (M := M) demand (fun _ => rows)

theorem FrontierReads.saved_of_drained {input : Option Input} {progress : InputProgress} {demand : Demand}
    (fields : FrontierReads read slotDemand closed rows)
    (ported : RegisteredInputAt read input (.Ok progress)) (drained : Drained progress)
    (named : InputDemand slotDemand input demand) (saved : ClosedSaved plan M slotDemand closed rows) :
    Saved (plan := plan) (M := M) demand (fun _ => rows) := by
  obtain ⟨input, rfl, named⟩ := named
  obtain ⟨frontier, actual, scanned⟩ := ported
  have close := fields.closed input frontier actual
  rcases drained with rfl | rfl <;> exact saved input.source demand (close.symm.trans scanned.1) named

theorem FrontierReads.empty_input {input : Option Input} {demand : Demand}
    (fields : FrontierReads read slotDemand closed rows)
    (ported : RegisteredInputAt read input (.Ok .Empty)) (named : InputDemand slotDemand input demand)
    (saved : ClosedSaved plan M slotDemand closed rows) :
    ∃ delivered, RuntimeCompletion.InputAt (rows demand) delivered .Empty ∧
      Saved (plan := plan) (M := M) demand (fun _ => rows) := by
  obtain ⟨input, rfl, named⟩ := named
  obtain ⟨frontier, actual, scanned⟩ := ported
  have empty := fields.empty input frontier demand actual named scanned.1 scanned.2
  exact ⟨∅, ⟨fun _ => empty.symm, fun _ => empty⟩,
    saved input.source demand ((fields.closed input frontier actual).symm.trans scanned.1) named⟩

/-- The ordinary seal has one active producer. The scoped progress proof
uses the complete retained families of exactly its installed dependencies. -/
theorem exact_if_dependencies_saved {target : Demand} {first second : Option Input}
    (progress : Progress plan M (· = target) (fun _ => rows) (Available slotDemand target first second))
    (firstSaved : ∀ d, InputDemand slotDemand first d → Saved (plan := plan) (M := M) d (fun _ => rows))
    (secondSaved : ∀ d, InputDemand slotDemand second d → Saved (plan := plan) (M := M) d (fun _ => rows))
    (sound : Supported plan M (fun _ => rows)) :
    Saved (plan := plan) (M := M) target (fun _ => rows) := by
  have routes : ReadyProducers (plan := plan) (M := M) (· = target)
      (Available slotDemand target first second) (fun _ => rows) := by
    rintro demand (rfl | left | right)
    · exact .inl rfl
    · exact .inr (firstSaved _ left)
    · exact .inr (secondSaved _ right)
  exact ⟨0, fun depth σ allowed =>
    (component_exact progress routes sound (demand := target) (Or.inl rfl) σ).mpr ⟨depth, allowed⟩⟩

/-- The ordered installed operands of the checked keyed conjunction. -/
def JoinAt (plan : DecodedPlan) (M : Interp) (slotDemand : Usize → Option Demand)
    (target : Demand) (left right : Option Input) : Prop :=
  ∃ (identify : Usize → GTerm) (valid : Usize → Prop) (pc lhs rhs : Nat)
      (incoming leftKey rightKey : RuntimeDemand.Key),
    target = ⟨pc, RuntimeDemand.decodeBindings identify incoming⟩ ∧
    RuntimeRoutes.PairAt plan M identify valid pc lhs rhs incoming (some (leftKey, rightKey)) ∧
    InputDemand slotDemand left ⟨lhs, RuntimeDemand.decodeBindings identify leftKey⟩ ∧
    InputDemand slotDemand right ⟨rhs, RuntimeDemand.decodeBindings identify rightKey⟩

/-- The physically installed inputs and the receiving operator's coverage.
Saved relations of earlier producers are carried separately. -/
structure LocalProduction (plan : DecodedPlan) (M : Interp) (rows : Demand → Assignment → Prop)
    (slotDemand : Usize → Option Demand) (closed : Usize → Bool) (target : Demand) (work : Nat) (join : Bool) (leftStatus rightStatus : InputProgress) : Prop where
  readback : ∃ (read : Input → core.result.Result ReaderFrontier Error) (left right : Option Input),
    FrontierReads read slotDemand closed rows ∧
    RegisteredProgressAt read join left right (.Ok (join, leftStatus, rightStatus)) ∧
    (work = 0 → Drained leftStatus → Drained rightStatus →
      Progress plan M (· = target) (fun _ => rows) (Available slotDemand target left right)) ∧
    (join = true → JoinAt plan M slotDemand target left right)

/-- Recover ordinary local progress from the exact installed reader list
and the same per-operator receipt used by a checked component. -/
theorem LocalProduction.of_operator {target : Demand} {join : Bool} {leftStatus rightStatus : InputProgress}
    {work : Nat} {left right : Option Input} {table : Usize}
    (fields : FrontierReads read slotDemand closed rows)
    (registered : RegisteredProgressAt read join left right (.Ok (join, leftStatus, rightStatus)))
    (snapshot : RuntimeComponent.TableSnapshot) (demand : Usize → Demand)
    (layout : snapshot.inputs table = (left, right)) (targetAt : demand table = target)
    (installed : ∀ input ∈ RuntimeComponent.registered snapshot table,
      slotDemand input.source = some (demand input.source))
    (operators : work = 0 → Drained leftStatus → Drained rightStatus → ∀ op,
      plan.nodes[(demand table).pc]? = some op →
      RuntimeComponentSettlement.OperatorAt plan M snapshot demand rows table op)
    (joined : join = true → JoinAt plan M slotDemand target left right) :
    LocalProduction (Error := Error) plan M rows slotDemand closed target work join leftStatus rightStatus := by
  refine ⟨read, left, right, fields, registered, ?_, joined⟩
  intro idle drainedL drainedR
  have locals : ∀ id, id = table → ∀ op, plan.nodes[(demand id).pc]? = some op →
      RuntimeComponentSettlement.OperatorAt plan M snapshot demand rows id op := by
    rintro _ rfl
    exact operators idle drainedL drainedR
  have available : ∀ id, id = table → ∀ {needed}, RuntimeComponentSettlement.InputAt snapshot demand id needed →
      Available slotDemand target left right needed := by
    rintro _ rfl needed ⟨input, member, rfl⟩
    have named := installed input member
    simp only [RuntimeComponent.registered, layout, List.mem_append, Option.mem_toList] at member
    exact .inr (member.imp (fun found => ⟨input, found, named⟩) (fun found => ⟨input, found, named⟩))
  have active : (fun requested => ∃ id, id = table ∧ demand id = requested) = (· = target) := by
    funext requested
    apply propext
    simp only [exists_eq_left', targetAt, eq_comm]
  rw [← active]
  exact RuntimeComponentSettlement.progress_of_operators locals available

/-- The local operator receipt at the installed inputs. Reader progress
and empty-slot observations come from the native readout. -/
def OperatorsAt (plan : DecodedPlan) (M : Interp) (rows : Demand → Assignment → Prop)
    (slots : Usize → Option Demand) (table : Usize) (target : Demand)
    (layout : Bool × Option Input × Option Input) (work : Nat) (left right : InputProgress) : Prop :=
  ∃ (snapshot : RuntimeComponent.TableSnapshot) (demand : Usize → Demand),
    snapshot.inputs table = layout.2 ∧ demand table = target ∧
    (∀ input ∈ RuntimeComponent.registered snapshot table, slots input.source = some (demand input.source)) ∧
    (work = 0 → Drained left → Drained right → ∀ op, plan.nodes[(demand table).pc]? = some op →
      op ≠ .unit → op ≠ .empty → RuntimeComponentSettlement.OperatorAt plan M snapshot demand rows table op) ∧
    (layout.1 = true → JoinAt plan M slots target layout.2.1 layout.2.2)

theorem OperatorsAt.production {target : Demand} {table : Usize} {join : Bool}
    {layout : Bool × Option Input × Option Input} {work : Nat} {left right : InputProgress}
    (operators : OperatorsAt plan M rows slotDemand table target layout work left right)
    (fields : FrontierReads read slotDemand closed rows)
    (registered : RegisteredProgressAt read layout.1 layout.2.1 layout.2.2 (.Ok (join, left, right)))
    (independent : ∀ (snapshot : RuntimeComponent.TableSnapshot) (demand : Usize → Demand),
      demand table = target → ∀ op, plan.nodes[(demand table).pc]? = some op →
      (op = .unit ∨ op = .empty) → RuntimeComponentSettlement.OperatorAt plan M snapshot demand rows table op) :
    LocalProduction (Error := Error) plan M rows slotDemand closed target work join left right := by
  have atJoin : join = layout.1 := registered.1
  subst join
  obtain ⟨snapshot, demand, installed, named, slots, receipt, joined⟩ := operators
  apply LocalProduction.of_operator fields registered snapshot demand installed named slots _ joined
  intro idle leftDrained rightDrained op code
  by_cases primitive : op = .unit ∨ op = .empty
  · exact independent snapshot demand named op code primitive
  · exact receipt idle leftDrained rightDrained op code (fun unit => primitive (.inl unit))
      (fun empty => primitive (.inr empty))

/-- The two drained inputs use their saved families. In the early join
case, the one empty operand suffices while its sibling can remain open. -/
theorem LocalProduction.saved_at_ready {target : Demand} {join : Bool} {leftStatus rightStatus : InputProgress} {work : Nat}
    (productionAt : LocalProduction (Error := Error) plan M rows slotDemand closed target work join leftStatus rightStatus)
    (ready : Ready work join leftStatus rightStatus)
    (saved : ClosedSaved plan M slotDemand closed rows) (sound : Supported plan M (fun _ => rows)) :
    Saved (plan := plan) (M := M) target (fun _ => rows) := by
  obtain ⟨read, left, right, fields, ⟨_, frontierL, frontierR⟩, production, joined⟩ := productionAt.readback
  rcases ready.2 with ⟨drainedL, drainedR⟩ | ⟨joinFlag, empty⟩
  · exact exact_if_dependencies_saved (production ready.1 drainedL drainedR)
      (fun _ named => fields.saved_of_drained frontierL drainedL named saved)
      (fun _ named => fields.saved_of_drained frontierR drainedR named saved) sound
  · obtain ⟨identify, valid, pc, lhs, rhs, incoming, leftKey, rightKey, rfl, routed, namedL, namedR⟩ := joined joinFlag
    have pruned := RuntimeJoinService.joined_empty_input routed rows (by
      rcases empty with rfl | rfl
      · exact .inl (fields.empty_input frontierL namedL saved)
      · exact .inr (fields.empty_input frontierR namedR saved))
    exact ⟨0, fun depth σ allowed => (pruned depth σ allowed).elim⟩

end Snapshots

end RwLogVerified.RuntimeOrdinarySeal
