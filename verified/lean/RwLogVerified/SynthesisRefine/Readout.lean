import RwLogVerified.SynthesisRefine.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.SynthesisRefine

open RwLog.Optimized.Synthesis (Example Provenance Demand Syntax Satisfies SourceSatisfies behavior
  exampleInputs exampleOutputs satisfies_append satisfies_iff_behavior)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (call)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The stored earlier examples are the exact earlier vector of the selected
syntax in either suffix outcome. -/
theorem earlier_signature {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {earlier additional : List (Example slots)}
    {p : Syntax slots} {before : State} {limits : synthesis_batch.Limits} {result : Completed}
    (h : Advanced nm names P d cap model grammar earlier additional p before limits (.Complete result)) :
    behavior (exampleInputs earlier) p = exampleOutputs earlier := by
  obtain ⟨_, _, _, _, _, _, hprevious, _⟩ := h.progress
  exact (satisfies_iff_behavior earlier p).mp hprevious

/-- A successful refinement gives the new exact vector and accepts the same
source syntax for the concatenated examples. -/
theorem accepted_source {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {earlier additional : List (Example slots)}
    {p : Syntax slots} {before : State} {limits : synthesis_batch.Limits} {result : Completed}
    (h : Advanced nm names P d cap model grammar earlier additional p before limits (.Complete result))
    (haccepted : result.outcome = .Accepted) :
    behavior (exampleInputs additional) p = exampleOutputs additional ∧
      SourceSatisfies P (call names result.previous.released.plan) (earlier ++ additional) p.encode := by
  obtain ⟨hs, _, _, _, _, hselected, _, hresult⟩ := h.progress
  rw [haccepted] at hresult
  have hfull : Satisfies (earlier ++ additional) p := hresult
  have hnew := ((satisfies_append earlier additional p).mp hfull).2
  refine ⟨(satisfies_iff_behavior additional p).mp hnew, ?_⟩
  intro e he
  exact (hs.plan.evaluator.exactEval p (hs.plan.allowed p hselected.member) e.observation e.expected).mpr (hfull e he)

theorem refuted_source {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {earlier additional : List (Example slots)}
    {p : Syntax slots} {before : State} {limits : synthesis_batch.Limits} {result : Completed} {absolute : Usize}
    (h : Advanced nm names P d cap model grammar earlier additional p before limits (.Complete result))
    (hrefuted : result.outcome = .Refuted absolute) :
    ¬SourceSatisfies P (call names result.previous.released.plan) (earlier ++ additional) p.encode := by
  obtain ⟨hs, _, _, _, _, hselected, _, hresult⟩ := h.progress
  rw [hrefuted] at hresult
  obtain ⟨_, e, _, he, _, hfail⟩ := hresult
  intro hsource
  have hmember := List.mem_append_right earlier (List.mem_of_getElem? he)
  exact hfail ((hs.plan.evaluator.exactEval p (hs.plan.allowed p hselected.member) e.observation e.expected).mp
    (hsource e hmember))

end RwLogVerified.SynthesisRefine
