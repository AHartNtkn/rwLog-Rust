import RwLogVerified.CombinedService

/-! Converse of the source relation as observed through checked public service. -/

namespace RwLogVerified.RelationalConverse

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open DirectReference (PublicContract sourceProgram sourceRel publishedPairs)
open SourceCertificate (RawExpr RawProgram)

/-- Exchanging the public endpoints keeps the program and its recursive
least fixed point in the same interpretation. -/
theorem source_converse_at (program : Program) (M : Interp) (query : RawExpr) :
    program.semAt M (sourceRel (.Conv query)) = (program.semAt M (sourceRel query)).inv := rfl

theorem source_converse_well_formed (program : Program) (query : RawExpr) :
    program.WellFormed (sourceRel (.Conv query)) ↔ program.WellFormed (sourceRel query) := Iff.rfl

/-- Ground pairs that appear along a finite public run. -/
def observed {State : Type} (run : State → Nat → State → Prop)
    (pairs : State → PRel) (started : State) : PRel :=
  {point | ∃ after spent, run started spent after ∧ point ∈ pairs after}

private theorem observed_exact {program : Program} {query : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs : State → PRel}
    {finished : State → Prop} {started : State}
    (checked : PublicContract program query run pairs finished started) :
    observed run pairs started = program.pairs query :=
  checked.equivalent.trans (Optimized.EpochTrace.allEmittedPairs_eq_pairs checked.wellFormed)

theorem all_observations {program : Program} {query : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs oppositePairs : State → PRel}
    {finished : State → Prop} {started opposite : State}
    (forward : PublicContract program query run pairs finished started)
    (backward : PublicContract program (.conv query) run oppositePairs finished opposite) :
    observed run oppositePairs opposite = (observed run pairs started).inv := by
  rw [observed_exact backward, observed_exact forward]
  rfl

private theorem membership_stabilizes {program : Program} {query : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs : State → PRel}
    {finished : State → Prop} {started : State}
    (checked : PublicContract program query run pairs finished started) (point : GTerm × GTerm) :
    ∃ required : Nat, ∀ {after spent}, run started spent after → required ≤ spent →
      (point ∈ pairs after ↔ point ∈ program.pairs query) := by
  by_cases member : point ∈ program.pairs query
  · obtain ⟨required, appears⟩ := checked.complete point member
    exact ⟨required, fun actual enough => ⟨fun seen => checked.sound actual seen, fun _ => appears actual enough⟩⟩
  · exact ⟨0, fun actual _ => ⟨fun seen => checked.sound actual seen, fun impossible => (member impossible).elim⟩⟩

/-- Each pair has a common charge threshold. Beyond it the two observations
agree after swapping endpoints for every choice of successful public runs. -/
theorem eventual_membership {program : Program} {query : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs oppositePairs : State → PRel}
    {finished : State → Prop} {started opposite : State}
    (forward : PublicContract program query run pairs finished started)
    (backward : PublicContract program (.conv query) run oppositePairs finished opposite)
    (left right : GTerm) :
    ∃ required : Nat, ∀ {after mirrored spent mirroredSpent},
      run started spent after → run opposite mirroredSpent mirrored →
      required ≤ spent → required ≤ mirroredSpent →
      ((right, left) ∈ oppositePairs mirrored ↔ (left, right) ∈ pairs after) := by
  obtain ⟨first, readFirst⟩ := membership_stabilizes forward (left, right)
  obtain ⟨second, readSecond⟩ := membership_stabilizes backward (right, left)
  refine ⟨max first second, ?_⟩
  intro after mirrored spent mirroredSpent traced mirroredTrace enough mirroredEnough
  exact (readSecond mirroredTrace ((le_max_right first second).trans mirroredEnough)).trans
    (readFirst traced ((le_max_left first second).trans enough)).symm

/-- Once both cursors report completion, their entire cumulative relations
are converse without any requirement on their service budgets. -/
theorem completed_observations {program : Program} {query : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs oppositePairs : State → PRel}
    {finished : State → Prop} {started opposite after mirrored : State} {spent mirroredSpent : Nat}
    (forward : PublicContract program query run pairs finished started)
    (backward : PublicContract program (.conv query) run oppositePairs finished opposite)
    (traced : run started spent after) (mirroredTrace : run opposite mirroredSpent mirrored)
    (complete : finished after) (mirroredComplete : finished mirrored) :
    oppositePairs mirrored = (pairs after).inv := by
  rw [backward.completeReport mirroredTrace mirroredComplete, forward.completeReport traced complete]
  rfl

/-- The pair relation read from the protected observation of a combined cursor. -/
abbrev mixedPairs (raw : RawProgram) (spell : Nat → Sym) (state : CombinedService.State) : PRel :=
  publishedPairs spell (CombinedService.protectedState state) (sourceProgram raw).sorts.interp

abbrev mixedComplete (state : CombinedService.State) : Prop :=
  (CombinedService.protectedState state).status = .Complete

abbrev CheckedService (raw : RawProgram) (query : RawExpr) (spell : Nat → Sym)
    (started : CombinedService.State) : Prop :=
  PublicContract (sourceProgram raw) (sourceRel query) Gate.BudgetRun
    (fun state => publishedPairs spell state (sourceProgram raw).sorts.interp)
    (fun state => state.status = .Complete) (CombinedService.protectedState started)

/-- A successful checked source startup and extracted cursor initialization
supply the contract for the actual mixed service. -/
theorem checked_mixed_start {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {started : CombinedService.State}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : rwlog_driver.Cursor.start CombinedService.protectedPort CombinedService.relationalPort
      ⟨admitted⟩ = .ok started)
    (room : DirectReference.GateRoom (CombinedService.protectedState started)) :
    ∃ spell, DirectReference.CheckedGate raw query (Gate.inputTape input claims) spell
      (CombinedService.protectedState started) ∧ CheckedService raw query spell started := by
  obtain ⟨spell, checked, _, contract⟩ :=
    CombinedService.checked_combined_service bytesAt structureRun pendingRun finished initialized
  exact ⟨spell, checked, contract room⟩

/-- The endpoint-swapped membership agrees along every pair of sufficiently
charged successful mixed runs, regardless of the budgets of individual calls. -/
theorem mixed_membership {raw : RawProgram} {query : RawExpr} {spell oppositeSpell : Nat → Sym}
    {started opposite : CombinedService.State}
    (forward : CheckedService raw query spell started)
    (backward : CheckedService raw (.Conv query) oppositeSpell opposite)
    (left right : GTerm) :
    ∃ required : Nat, ∀ {after mirrored spent mirroredSpent},
      CombinedService.Run started spent after → CombinedService.Run opposite mirroredSpent mirrored →
      required ≤ spent → required ≤ mirroredSpent →
      ((right, left) ∈ mixedPairs raw oppositeSpell mirrored ↔ (left, right) ∈ mixedPairs raw spell after) := by
  obtain ⟨required, membership⟩ := eventual_membership forward backward left right
  exact ⟨required, fun traced mirroredTrace enough mirroredEnough =>
    membership traced.protected_run mirroredTrace.protected_run enough mirroredEnough⟩

/-- Completed observations of the checked expression and its source converse
give converse cumulative relations on any actual successful mixed traces. -/
theorem mixed_completed {raw : RawProgram} {query : RawExpr} {spell oppositeSpell : Nat → Sym}
    {started opposite after mirrored : CombinedService.State} {spent mirroredSpent : Nat}
    (forward : CheckedService raw query spell started)
    (backward : CheckedService raw (.Conv query) oppositeSpell opposite)
    (traced : CombinedService.Run started spent after)
    (mirroredTrace : CombinedService.Run opposite mirroredSpent mirrored)
    (complete : mixedComplete after) (mirroredComplete : mixedComplete mirrored) :
    mixedPairs raw oppositeSpell mirrored = (mixedPairs raw spell after).inv :=
  completed_observations (run := Gate.BudgetRun)
    (after := CombinedService.protectedState after) (mirrored := CombinedService.protectedState mirrored)
    forward backward traced.protected_run mirroredTrace.protected_run complete mirroredComplete

/-- If both checked cursors admit a complete mixed run, their sets of
observations over all finite successful mixed runs are converse. -/
theorem mixed_all_observations_of_complete {raw : RawProgram} {query : RawExpr}
    {spell oppositeSpell : Nat → Sym}
    {started opposite after mirrored : CombinedService.State} {spent mirroredSpent : Nat}
    (forward : CheckedService raw query spell started)
    (backward : CheckedService raw (.Conv query) oppositeSpell opposite)
    (traced : CombinedService.Run started spent after)
    (mirroredTrace : CombinedService.Run opposite mirroredSpent mirrored)
    (complete : mixedComplete after) (mirroredComplete : mixedComplete mirrored) :
    observed CombinedService.Run (mixedPairs raw oppositeSpell) opposite =
      (observed CombinedService.Run (mixedPairs raw spell) started).inv := by
  have first := CombinedService.observations_eq_of_progress forward (.inr ⟨after, spent, traced, complete⟩)
  have second := CombinedService.observations_eq_of_progress backward
    (.inr ⟨mirrored, mirroredSpent, mirroredTrace, mirroredComplete⟩)
  change observed CombinedService.Run (mixedPairs raw spell) started = _ at first
  change observed CombinedService.Run (mixedPairs raw oppositeSpell) opposite = _ at second
  rw [first, second, Optimized.EpochTrace.allEmittedPairs_eq_pairs forward.wellFormed,
    Optimized.EpochTrace.allEmittedPairs_eq_pairs backward.wellFormed]
  rfl

end RwLogVerified.RelationalConverse
