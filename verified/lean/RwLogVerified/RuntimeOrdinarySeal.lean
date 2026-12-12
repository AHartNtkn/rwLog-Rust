import RwLogVerified.RuntimeJoinService
import RwLogVerified.RuntimeSealTrace
import RwLogVerified.RuntimeComponentSettlement

/-! Ordinary completion uses the registered input frontiers and their
saved buffers. An empty join input refutes the restricted conjunction. -/

namespace RwLogVerified.RuntimeOrdinarySeal

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open rwlog_agenda
open completion (Input InputProgress ReaderFrontier)
open RuntimeCompletion (ClosureView Drained ProgressAt Ready RegisteredInputAt RegisteredProgressAt)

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
    frontier.rows.val = 0 → rows demand = (∅ : Set Assignment)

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
  have empty := fields.empty input frontier demand actual named scanned.2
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

/-- The root observer leaves the table to the native local check, and
that check invokes its seal using the same input read. -/
def SealInvocation {S Error : Type} (view : ClosureView S Error) (before : S)
    (table : Usize) (result : core.result.Result Unit Error) (after : S) : Prop :=
  ∃ observed join left right, view.observeRoot before table (.Ok false) observed ∧
    view.localProbe observed table = .Ok none ∧ view.inputs observed table = .Ok (join, left, right) ∧
    Ready (view.pending observed table).val join left right ∧ view.sealTable observed table result after

/-- The actual ordinary local seal case gives the observed slot reads
without any obligation for the other branches of `check_table`. -/
theorem SealInvocation.of_local {S Error : Type} {view : ClosureView S Error}
    {before observed after : S} {table : Usize} {result : core.result.Result Unit Error}
    {join : Bool} {left right : InputProgress}
    (unhandled : view.observeRoot before table (.Ok false) observed)
    (noProbe : view.localProbe observed table = .Ok none)
    (inputs : view.inputs observed table = .Ok (join, left, right))
    (ready : Ready (view.pending observed table).val join left right)
    (sealed : view.sealTable observed table result after) :
    SealInvocation view before table result after :=
  ⟨observed, join, left, right, unhandled, noProbe, inputs, ready, sealed⟩

/-- Project the host's retained snapshot at the very input reads that
caused the successful ordinary closure. -/
structure SealReadout {S Error : Type} (view : ClosureView S Error) (before : S)
    (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (plan : DecodedPlan) (M : Interp) (rows : Demand → Assignment → Prop)
    (slotDemand : Usize → Option Demand) (closed : S → Usize → Bool) (target : Demand) : Prop where
  targetAt : slotDemand table = some target
  producing : ∀ observed join left right, view.observeRoot before table (.Ok false) observed →
    view.localProbe observed table = .Ok none → view.inputs observed table = .Ok (join, left, right) →
    view.sealTable observed table result after →
    LocalProduction (Error := Error) plan M rows slotDemand (closed observed) target
      (view.pending observed table).val join left right

theorem SealInvocation.saved {S Error : Type} {view : ClosureView S Error}
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    {plan : DecodedPlan} {M : Interp} {rows : Demand → Assignment → Prop} {target : Demand}
    {slotDemand : Usize → Option Demand} {closed : S → Usize → Bool}
    (decision : SealInvocation view before table result after)
    (receipt : SealReadout view before table result after plan M rows slotDemand closed target)
    (earlier : ∀ observed, view.observeRoot before table (.Ok false) observed →
      ClosedSaved plan M slotDemand (closed observed) rows)
    (sound : Supported plan M (fun _ => rows)) :
    Saved (plan := plan) (M := M) target (fun _ => rows) := by
  obtain ⟨observed, join, left, right, unhandled, noProbe, inputs, ready, sealed⟩ := decision
  exact (receipt.producing observed join left right unhandled noProbe inputs sealed).saved_at_ready
    ready (earlier observed unhandled) sound

end RwLogVerified.RuntimeOrdinarySeal

namespace RwLogVerified.RuntimeSealTrace

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open rwlog_agenda
open RuntimeOrdinarySeal (ClosedSaved SealReadout)
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)

/-- Use the observed slot bits of this native ordinary seal, after the
root observer has declined the table. The target is any physical producer. -/
theorem OrdinaryAt.saved {S Job ReductionState Key Effect Error : Type}
    {pump : queue.Pump S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
    {service : ServiceView S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
    {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))}
    {first allocated : S → U64} {rows : S → List rwlog_answers.Answer}
    {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    {before opened after : S} {table : Usize} {plan : DecodedPlan} {M : Interp}
    {observed : Demand → Assignment → Prop} {slotDemand : Usize → Option Demand} {target : Demand}
    (ordinary : OrdinaryAt readout before opened after table)
    (receipt : SealReadout service.closure before table (.Ok ()) after plan M observed slotDemand
      (RuntimeSealReadout.bit readout.rootDispatch) target)
    (earlier : ClosedSaved plan M slotDemand (RuntimeSealReadout.bit readout.rootDispatch opened) observed)
    (sound : Supported plan M (fun _ => observed)) :
    Saved (plan := plan) (M := M) target (fun _ => observed) := by
  obtain ⟨join, left, right, inputs, ready⟩ := ordinary.ready
  exact (receipt.producing opened join left right ordinary.observed ordinary.noProbe inputs ordinary.sealed).saved_at_ready
    ready earlier sound

end RwLogVerified.RuntimeSealTrace
