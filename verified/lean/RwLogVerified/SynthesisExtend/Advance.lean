import RwLogVerified.SynthesisExtend.Model
import RwLogVerified.SynthesisExtend.Append

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisExtend

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator behavior behavior_append)
open SynthesisResume (CreditsAt PendingAt SameCandidate RefusedAt TickSplit ConstructionBudget)
open SynthesisObservation (Retained)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def StepAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (before : State) (p : Syntax slots) (earlier additional : List (Observation slots)) :
    synthesis_extend.Step → Prop
  | .Pending after reason => ExtensionAt nm names P after p earlier additional ∧
      after.candidate = before.candidate ∧ after.prefix = before.prefix ∧
      SameCandidate before.suffix after.suffix ∧ PendingAt before.suffix after.suffix reason
  | .Absent old absolute => CertifiedAt nm names P old p earlier ∧ old.candidate = before.candidate ∧
      old.completed.provenance = before.suffix.provenance ∧
      old.completed.verified.values = before.prefix ∧
      ∃ coordinate : Usize, absolute.val = before.prefix.val.length + coordinate.val ∧
        RefusedAt before.suffix p additional coordinate
  | .Complete result => CertifiedAt nm names P result p (earlier ++ additional) ∧
      result.candidate = before.candidate ∧ result.completed.provenance = before.suffix.provenance ∧
      result.completed.verified.values.val.take before.prefix.val.length = before.prefix.val

def finalSession : synthesis_extend.Step → eval.Unfolding
  | .Pending state _ => state.suffix.session
  | .Absent result _ | .Complete result => result.completed.session

structure Advanced {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (state : State) (p : Syntax slots) (earlier additional : List (Observation slots))
    (limits : synthesis_resume.Limits) (credit : Nat)
    (out : synthesis_extend.Step) (charges : synthesis_resume.Charges) : Prop where
  result : StepAt nm names P state p earlier additional out
  retained : Retained nm names P state.suffix.session (finalSession out)
    (ConstructionBudget state.suffix limits.construction + credit)
  construction : charges.construction.val ≤ ConstructionBudget state.suffix limits.construction
  evaluation : charges.evaluation.val ≤ credit
  measured : TickSplit state.suffix.session (finalSession out) charges

/-- The underlying resumable evaluator sees just the added observations.
On success the full published vector is exactly the old prefix followed by
their checked signature. Refusal preserves the earlier certificate. -/
theorem advance_spec {slots : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (state : State) (limits : synthesis_resume.Limits) (P : Program)
    (p : Syntax slots) (earlier additional : List (Observation slots)) (credit : Nat)
    (cert : SourceEvaluator d P (SynthesisResume.source names state.suffix))
    (hp : Syntax.Allowed d.atoms d.depth p)
    (hs : ExtensionAt nm names P state p earlier additional)
    (hcredits : CreditsAt (nm none) names P state.suffix additional p limits credit)
    (hroom : Room state.suffix.session.arena (ConstructionBudget state.suffix limits.construction + credit)) :
    synthesis_extend.advance state limits ⦃ out charges =>
      Advanced nm names P state p earlier additional limits credit out charges ⦄ := by
  unfold synthesis_extend.advance
  step with SynthesisResume.advance_spec hnm state.suffix limits P p additional credit
    cert hp hs.suffix hcredits hroom as ⟨step, charges, hadvanced⟩
  cases step with
  | Pending suffix reason =>
    obtain ⟨hsuffix, hsame, hpending⟩ := hadvanced.result
    have hnext : ExtensionAt nm names P { state with suffix } p earlier additional :=
      ⟨hsuffix, hs.candidate.trans hsame.1, by rw [← hsame.2.1]; exact hs.root,
        hs.values, by rw [← hsame.2.2]; exact hs.room⟩
    rw [WP.spec_ok]
    exact ⟨⟨hnext, rfl, rfl, hsame, hpending⟩, hadvanced.retained, hadvanced.construction,
      hadvanced.evaluation, hadvanced.measured⟩
  | Absent suffix position =>
    obtain ⟨_, hsame, _, hbad⟩ := hadvanced.result
    obtain ⟨raw, _, hraw, _, _⟩ := hbad.2
    have hi : position.val < state.suffix.observations.val.length := (List.getElem?_eq_some_iff.mp hraw).1
    have hsum : state.prefix.val.length + position.val ≤ Usize.max := by
      exact (Nat.add_le_add_left hi.le _).trans hs.room
    step with Usize.add_spec (x := state.prefix.len) (y := position) (by scalar_tac) as ⟨absolute, habsolute⟩
    step with SynthesisResume.release_spec suffix as ⟨session, provenance, hsession, hprovenance⟩
    subst session
    subst provenance
    have hkeep : Retained nm names P state.suffix.session suffix.session _ := hadvanced.retained
    have hprog : SynthesisPoint.GroundAt nm suffix.session.arena state.candidate.program p.encode := by
      rw [hs.candidate]
      exact hkeep.nodes.repr hs.suffix.program
    have hsy : SynthesisPoint.SymbolsAt nm state.candidate.symbols := by
      rw [hs.candidate]
      exact hs.suffix.symbols
    have hroot : state.candidate.root.val < suffix.provenance.val.length := by
      rw [← hsame.2.1]
      exact hs.root
    exact ⟨⟨⟨hkeep.state, hprog, hsy, rfl, rfl, hroot, hs.values⟩, rfl, hsame.2.1.symm, rfl,
      position, habsolute, hbad⟩, hkeep, hadvanced.construction, hadvanced.evaluation, hadvanced.measured⟩
  | Complete completed =>
    obtain ⟨hprov, hstart, hrootEq, hroot, hvalues⟩ := hadvanced.result
    have hlen : completed.verified.values.val.length = state.suffix.observations.val.length := by
      rw [hs.suffix.observations.length_eq]
      simpa only [behavior, List.length_map] using congrArg List.length hvalues
    have hsum : state.prefix.val.length + completed.verified.values.deref.val.length ≤ Usize.max := by
      simpa only [Vec.deref, Slice.from_val, hlen] using hs.room
    step with append_values_spec state.prefix completed.verified.values.deref hsum as ⟨values, happended⟩
    have hkeep : Retained nm names P state.suffix.session completed.session _ := hadvanced.retained
    have hprog : SynthesisPoint.GroundAt nm completed.session.arena state.candidate.program p.encode := by
      rw [hs.candidate]
      exact hkeep.nodes.repr hs.suffix.program
    have hsy : SynthesisPoint.SymbolsAt nm state.candidate.symbols := by
      rw [hs.candidate]
      exact hs.suffix.symbols
    have hfull : values.val = state.prefix.val ++ completed.verified.values.val := by
      simpa only [Vec.deref, Slice.from_val] using happended
    have hbehavior : values.val.map (fun x => x.val) = behavior (earlier ++ additional) p := by
      rw [hfull, List.map_append, hs.values, hvalues, behavior_append]
    have hprefix : values.val.take state.prefix.val.length = state.prefix.val := by
      simp [hfull]
    have hroot' : state.candidate.root.val < completed.provenance.val.length := by
      rw [hprov]
      exact hs.root
    have hrootEq' : completed.verified.bucket.root = state.candidate.root := hrootEq.trans
      (congrArg synthesis_resume.Candidate.root hs.candidate.symm)
    exact ⟨⟨⟨hkeep.state, hprog, hsy, hstart, hrootEq', hroot', hbehavior⟩, rfl, hprov, hprefix⟩,
      hkeep, hadvanced.construction, hadvanced.evaluation, hadvanced.measured⟩

end RwLogVerified.SynthesisExtend
