import RwLogVerified.RuntimeJoinService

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

/-- This receipt names the actual installed inputs, their saved rows,
and the receiving operator's coverage of their serviced prefixes. -/
structure LocalProduction (plan : DecodedPlan) (M : Interp) (rows : Demand → Assignment → Prop)
    (target : Demand) (work : Nat) (join : Bool) (leftStatus rightStatus : InputProgress) : Prop where
  readback : ∃ (slotDemand : Usize → Option Demand) (closed : Usize → Bool)
      (read : Input → core.result.Result ReaderFrontier Error) (left right : Option Input),
    FrontierReads read slotDemand closed rows ∧
    RegisteredProgressAt read join left right (.Ok (join, leftStatus, rightStatus)) ∧
    ClosedSaved plan M slotDemand closed rows ∧
    (work = 0 → Drained leftStatus → Drained rightStatus →
      Progress plan M (· = target) (fun _ => rows) (Available slotDemand target left right)) ∧
    (join = true → JoinAt plan M slotDemand target left right)

/-- The two drained inputs use their saved families. In the early join
case, the one empty operand suffices while its sibling can remain open. -/
theorem LocalProduction.saved_at_ready {target : Demand} {join : Bool} {leftStatus rightStatus : InputProgress} {work : Nat}
    (productionAt : LocalProduction (Error := Error) plan M rows target work join leftStatus rightStatus)
    (ready : Ready work join leftStatus rightStatus) (sound : Supported plan M (fun _ => rows)) :
    Saved (plan := plan) (M := M) target (fun _ => rows) := by
  obtain ⟨slots, closed, read, left, right, fields, ⟨_, frontierL, frontierR⟩, saved, production, joined⟩ := productionAt.readback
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
def SealReadout {S Error : Type} (view : ClosureView S Error) (before : S)
    (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (plan : DecodedPlan) (M : Interp) (rows : Demand → Assignment → Prop) (target : Demand) : Prop :=
  ∀ observed join left right, view.observeRoot before table (.Ok false) observed →
    view.localProbe observed table = .Ok none → view.inputs observed table = .Ok (join, left, right) →
    view.sealTable observed table result after →
    LocalProduction (Error := Error) plan M rows target (view.pending observed table).val join left right

theorem SealInvocation.saved {S Error : Type} {view : ClosureView S Error}
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    {plan : DecodedPlan} {M : Interp} {rows : Demand → Assignment → Prop} {target : Demand}
    (decision : SealInvocation view before table result after)
    (receipt : SealReadout view before table result after plan M rows target)
    (sound : Supported plan M (fun _ => rows)) :
    Saved (plan := plan) (M := M) target (fun _ => rows) := by
  obtain ⟨observed, join, left, right, unhandled, noProbe, inputs, ready, sealed⟩ := decision
  exact (receipt observed join left right unhandled noProbe inputs sealed).saved_at_ready ready sound

end RwLogVerified.RuntimeOrdinarySeal
