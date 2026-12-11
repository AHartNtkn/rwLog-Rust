import RwLogVerified.SynthesisResume.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisResume

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator Table behavior evaluationInput numeral)
open SynthesisObservation (OutcomeAt Retained pointBudget singletonProvenance)
open SynthesisBuckets (PackedAt BucketAt)
open SynthesisIndex (maxCells)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def CreditsAt {slots : Nat} (nil : Sym) (names : Nat → Name) (P : Program) (state : State)
    (os : List (Observation slots)) (p : Syntax slots) (limits : synthesis_resume.Limits)
    (credit : Nat) : Prop :=
  List.Forall₂ (fun raw o => pointBudget nil P (source names state) (evaluationInput p.encode o)
    (numeral raw.result.val) limits.depth limits.scans ≤ credit) state.observations.val os

def PublishedAt {slots : Nat} (state : State) (p : Syntax slots) (os : List (Observation slots))
    (output : synthesis_resume.Completed) : Prop :=
  output.provenance = state.provenance ∧
  OutcomeAt state.provenance.val state.candidate.root [] os p (.Verified output.verified)

def PendingAt (before after : State) : synthesis_resume.Pending → Prop
  | .NextPoint => after.position.val = before.position.val + 1 ∧
      after.position.val < before.observations.val.length ∧ after.prepared.val = []
  | .ConstructionLimit => after = before
  | .EvaluationLimit | .EvaluationPending => before.position = after.position ∧ after.prepared.val ≠ []
  | .InvalidRoot => after = before ∧ before.provenance.val.length ≤ before.candidate.root.val
  | .InvalidProgram => False
  | .ObservationLimit => after = before ∧ maxCells < before.observations.val.length

def RefusedAt {slots : Nat} (state : State) (p : Syntax slots) (os : List (Observation slots))
    (i : Usize) : Prop :=
  i = state.position ∧ ∃ raw o, state.observations.val[i.val]? = some raw ∧
    os[i.val]? = some o ∧ raw.result.val ≠ p.eval o

def StepAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (before : State) (p : Syntax slots) (os : List (Observation slots)) :
    synthesis_resume.Step → Prop
  | .Pending after why => StateAt nm names P after p os ∧ SameCandidate before after ∧ PendingAt before after why
  | .Absent after i => StateAt nm names P after p os ∧ SameCandidate before after ∧
      Checkpoints before after ∧ RefusedAt before p os i
  | .Complete output => PublishedAt before p os output

def finalSession : synthesis_resume.Step → eval.Unfolding
  | .Pending state _ | .Absent state _ => state.session
  | .Complete output => output.session

/-- The two tick counts meet at the construction-to-evaluation boundary. -/
def TickSplit (before after : eval.Unfolding) (charges : synthesis_resume.Charges) : Prop :=
  ∃ middle : Nat,
    charges.construction.val = middle - before.arena.ticks.val ∧
    charges.evaluation.val = after.arena.ticks.val - middle

structure Advanced {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (before : State) (p : Syntax slots) (os : List (Observation slots))
    (limits : synthesis_resume.Limits) (credit : Nat) (out : synthesis_resume.Step)
    (charges : synthesis_resume.Charges) : Prop where
  result : StepAt nm names P before p os out
  retained : Retained nm names P before.session (finalSession out) (ConstructionBudget before limits.construction + credit)
  construction : charges.construction.val ≤ ConstructionBudget before limits.construction
  evaluation : charges.evaluation.val ≤ credit
  measured : TickSplit before.session (finalSession out) charges

theorem max_points_spec : synthesis_resume.MAX_POINTS ⦃ n => n.val = maxCells ⦄ := by
  simpa only [synthesis_resume.MAX_POINTS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

theorem delta_spec (before after : U64) :
    synthesis_resume.delta before after ⦃ out => out.val = after.val - before.val ⦄ := by
  unfold synthesis_resume.delta
  split
  · step with U64.sub_spec (x := after) (y := before) (by scalar_tac) as ⟨out, hout, _⟩
    exact hout
  · rw [WP.spec_ok]
    scalar_tac

theorem publish_spec {slots : Nat} (P : Program) (state : State)
    (p : Syntax slots) (os : List (Observation slots))
    (hs : StateAt nm names P state p os)
    (hroot : state.candidate.root.val < state.provenance.val.length)
    (hcomplete : state.position.val = state.observations.val.length) :
    synthesis_resume.publish state ⦃ out =>
      ∃ output, out = .Complete output ∧ PublishedAt state p os output ∧ output.session = state.session ⦄ := by
  unfold synthesis_resume.publish
  rw [WP.spec_ok]
  have hlen : state.position.val = (behavior os p).length := by
    simpa only [behavior, List.length_map, ← hs.observations.length_eq] using hcomplete
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, hroot, by simpa only [hlen, List.take_length] using hs.values⟩, rfl⟩

/-- The usual grouping entry can consume a completed vector with the original
packed syntax root. Its exact table contains the single source syntax. -/
theorem published_bucket {slots : Nat} {state : State} {p : Syntax slots}
    {os : List (Observation slots)} {output : synthesis_resume.Completed}
    (h : PublishedAt state p os output)
    (hroot : PackedAt slots state.provenance.val state.candidate.root.val (singletonProvenance p)) :
    let bucket : RwLog.Optimized.Synthesis.Bucket slots := ⟨behavior os p, singletonProvenance p⟩
    BucketAt output.provenance.val output.verified.values.val os.length output.verified.bucket bucket ∧
      Table.Exact os (fun q => q = p) [bucket] := by
  rw [h.1]
  exact SynthesisObservation.verified_bucket h.2 hroot

end RwLogVerified.SynthesisResume
