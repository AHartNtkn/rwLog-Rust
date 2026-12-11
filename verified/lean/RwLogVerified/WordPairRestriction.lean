import RwLogVerified.WordPairSource
import RwLogVerified.WordPairProjection

/-! # Exact native restrictions and source-facing projections -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.WordPairRestriction

open RwLog.Optimized.WordAutomata (DFA)
open RwLog.Optimized.WordPair (language)
open WordAutomata (RustDfa Valid model)
open WordAutomataIntersection (left)
open WordAutomataSource (AlphabetAt GroundAt)
open WordPairSource (borrowed)
open WordPairProjection (select)

variable {nm : Option Nat → Sym}

abbrev Native := word_pair_source.Report

/-- A report denotes the supplied relation. The relation can include any
regular restrictions applied after initial source recognition. -/
structure ReportAt (nm : Option Nat → Sym) (relation : PRel) (report : Native) : Prop where
  checked : WordPair.Checked (borrowed report)
  alphabet : AlphabetAt nm report.alphabet
  exact : relation = (WordPair.model (borrowed report) checked).den

theorem ReportAt.of_source {P : Program} {q : Rel} {report : Native}
    (h : WordPairSource.ExactAt (nm := nm) P q report) : ReportAt nm (P.pairs q) report :=
  ⟨h.checked, h.alphabet, h.exact⟩

def restrictDen {S : Type} (relation : PRel) (endpoint : word_pair.Endpoint) (guard : DFA S) : PRel :=
  {p | p ∈ relation ∧ select endpoint p ∈ language guard}

private theorem first_dfa_spec (p : word_automata.Intersection) :
    word_automata.Intersection.first_dfa p ⦃ dfa => dfa = left p ⦄ := by
  unfold word_automata.Intersection.first_dfa word_automata.Intersection.view
  exact (WP.spec_ok _).mpr rfl

private theorem materialized_language {l r : RustDfa} {hl : Valid l} {hr : Valid r}
    {out : word_automata.Intersection} (h : WordPairRows.MaterializedAt l r hl hr out) :
    language (model (left out) h.checked.left_valid) = language ((model l hl).intersection (model r hr)) := by
  ext t
  simp only [language, Set.mem_ofPred_eq, h.accepts]

private theorem refineLeft_exact {relation : PRel} (report : Native) (h : ReportAt nm relation report)
    (guard : RustDfa) (hg : Valid guard) (out : word_automata.Intersection)
    (hm : WordPairRows.MaterializedAt (left report.left) guard h.checked.left hg out) :
    ReportAt nm (restrictDen relation .Left (model guard hg)) { report with left := out } := by
  let replaced : Native := { report with left := out }
  have hv : WordPair.Checked (borrowed replaced) := ⟨hm.checked.left_valid, h.checked.right⟩
  refine ⟨hv, h.alphabet, ?_⟩
  have hLang := materialized_language hm
  calc
    restrictDen relation .Left (model guard hg) =
        ((WordPair.model (borrowed report) h.checked).restrictLeft (model guard hg)).den := by
          ext p
          rw [RwLog.Optimized.WordPair.Report.mem_restrictLeft, restrictDen, Set.mem_ofPred_eq]
          exact and_congr (Iff.of_eq (congrArg (fun r : PRel => p ∈ r) h.exact)) Iff.rfl
    _ = (WordPair.model (borrowed replaced) hv).den := by
          ext p
          change (_ ∧ p.1 ∈ language ((model (left report.left) h.checked.left).intersection (model guard hg)) ∧
              p.2 ∈ language (model (left report.right) h.checked.right)) ↔
            (_ ∧ p.1 ∈ language (model (left out) hm.checked.left_valid) ∧
              p.2 ∈ language (model (left report.right) h.checked.right))
          rw [hLang]
          rfl

private theorem refineRight_exact {relation : PRel} (report : Native) (h : ReportAt nm relation report)
    (guard : RustDfa) (hg : Valid guard) (out : word_automata.Intersection)
    (hm : WordPairRows.MaterializedAt (left report.right) guard h.checked.right hg out) :
    ReportAt nm (restrictDen relation .Right (model guard hg)) { report with right := out } := by
  let replaced : Native := { report with right := out }
  have hv : WordPair.Checked (borrowed replaced) := ⟨h.checked.left, hm.checked.left_valid⟩
  refine ⟨hv, h.alphabet, ?_⟩
  have hLang := materialized_language hm
  calc
    restrictDen relation .Right (model guard hg) =
        ((WordPair.model (borrowed report) h.checked).restrictRight (model guard hg)).den := by
          ext p
          rw [RwLog.Optimized.WordPair.Report.mem_restrictRight, restrictDen, Set.mem_ofPred_eq]
          exact and_congr (Iff.of_eq (congrArg (fun r : PRel => p ∈ r) h.exact)) Iff.rfl
    _ = (WordPair.model (borrowed replaced) hv).den := by
          ext p
          change (_ ∧ p.1 ∈ language (model (left report.left) h.checked.left) ∧
              p.2 ∈ language ((model (left report.right) h.checked.right).intersection (model guard hg))) ↔
            (_ ∧ p.1 ∈ language (model (left report.left) h.checked.left) ∧
              p.2 ∈ language (model (left out) hm.checked.left_valid))
          rw [hLang]
          rfl

/-- A bounded conversion either preserves the input exactly or intersects
its denotation with the selected regular endpoint and preserves the link. -/
theorem restrict_spec {relation : PRel} (report : Native) (h : ReportAt nm relation report)
    (endpoint : word_pair.Endpoint) (guard : RustDfa) (hg : Valid guard) (capacity : Usize) :
    word_pair_source.Report.restrict report endpoint guard capacity ⦃ result =>
      match result with
      | .Exact refined => refined.mode = report.mode ∧ ReportAt nm (restrictDen relation endpoint (model guard hg)) refined
      | .Limited original _ => original = report ⦄ := by
  unfold word_pair_source.Report.restrict
  cases endpoint with
  | Left =>
    step with first_dfa_spec report.left as ⟨view, hview⟩
    subst view
    step with WordPairRows.materialize_spec (left report.left) guard h.checked.left hg capacity as ⟨result, hm⟩
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr rfl
    | Ok out => exact (WP.spec_ok _).mpr ⟨rfl, refineLeft_exact report h guard hg out hm⟩
  | Right =>
    step with first_dfa_spec report.right as ⟨view, hview⟩
    subst view
    step with WordPairRows.materialize_spec (left report.right) guard h.checked.right hg capacity as ⟨result, hm⟩
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr rfl
    | Ok out => exact (WP.spec_ok _).mpr ⟨rfl, refineRight_exact report h guard hg out hm⟩

/-- A borrowed view denotes an exact source projection, including empty
independent domains and the shared-word requirement of linked domains. -/
structure ProjectionAt (nm : Option Nat → Sym) (terms : Set GTerm) (p : word_pair.Projection) : Prop where
  checked : WordPairProjection.Checked p
  alphabet : AlphabetAt nm p.alphabet
  exact : terms = (WordPairProjection.model p checked).den

theorem project_spec {relation : PRel} (report : Native) (h : ReportAt nm relation report)
    (endpoint : word_pair.Endpoint) : word_pair_source.Report.project report endpoint ⦃ out =>
      ProjectionAt nm (select endpoint '' relation) out ⦄ := by
  unfold word_pair_source.Report.project
  step with WordPairSource.view_spec report as ⟨view, hview⟩
  subst view
  step with WordPairProjection.project_spec (borrowed report) endpoint as ⟨out, hout⟩
  subst out
  refine ⟨WordPairProjection.ofChecked _ h.checked endpoint, ?_, ?_⟩
  · cases endpoint <;> exact h.alphabet
  · exact (congrArg (fun r : PRel => select endpoint '' r) h.exact).trans
      (WordPairProjection.projected_exact (borrowed report) h.checked endpoint).symm

theorem projection_contains_spec {terms : Set GTerm} (p : word_pair.Projection) (hp : ProjectionAt nm terms p)
    (s : store.Store) (term : store.TermId) (g : GTerm) (capacity : Usize) (hnm : Function.Injective nm)
    (hi : Inv s) (hg : GroundAt nm s term g) (hr : Room s (WordPairProjection.containsBudget g)) :
    word_pair.Projection.contains p s term capacity ⦃ result out =>
      FiniteSource.ReadPost s out (WordPairProjection.containsBudget g) ∧
        match result with
        | .Ok o => (o.accepted = true ↔ g ∈ terms) ∧ WordPairProjection.MembershipAt p hp.checked g o
        | .Err _ => True ⦄ := by
  refine WP.spec_mono (WordPairProjection.contains_spec p hp.checked s term g capacity hnm hp.alphabet hi hg hr) ?_
  rintro ⟨result, out⟩ ⟨hread, h⟩
  refine ⟨hread, ?_⟩
  cases result with
  | Err _ => trivial
  | Ok o => exact ⟨hp.exact.symm ▸ h.1, h⟩

theorem projection_check_spec {terms : Set GTerm} (p : word_pair.Projection) (hp : ProjectionAt nm terms p)
    (capacity : Usize) : word_pair.Projection.check p capacity ⦃ result =>
      match result with
      | .Ok c => (c.empty = true ↔ terms = ∅) ∧ WordPairProjection.CheckAt p hp.checked c
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (WordPairProjection.check_spec p hp.checked capacity) ?_
  intro result h
  cases result with
  | Err _ => trivial
  | Ok c => exact ⟨hp.exact.symm ▸ h.2, h.1⟩

end RwLogVerified.WordPairRestriction
