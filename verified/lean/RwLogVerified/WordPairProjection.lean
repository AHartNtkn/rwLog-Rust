import RwLogVerified.WordPair

/-! # Native existential projections of binary-word pairs -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.WordPairProjection

open RwLog.Optimized.WordAutomata (DFA classify)
open WordAutomata (Valid States)
open WordAutomataSource (AlphabetAt GroundAt spineReads)
open FiniteSource (ReadPost)

abbrev Native := word_pair.Projection

structure Checked (p : Native) : Prop where
  here : Valid p.here
  there : Valid p.there

def model (p : Native) (h : Checked p) : RwLog.Optimized.WordPair.Projection (States p.here) (States p.there) :=
  ⟨WordPair.mode p.mode, WordAutomata.model p.here h.here, WordAutomata.model p.there h.there⟩

/-- The selected endpoint stays in front of the other endpoint's domain. -/
def projected (report : word_pair.Report) : word_pair.Endpoint → Native
  | .Left => ⟨report.mode, report.alphabet, report.left, report.right⟩
  | .Right => ⟨report.mode, report.alphabet, report.right, report.left⟩

def select : word_pair.Endpoint → GTerm × GTerm → GTerm
  | .Left => Prod.fst
  | .Right => Prod.snd

theorem ofChecked (report : word_pair.Report) (h : WordPair.Checked report) (endpoint : word_pair.Endpoint) :
    Checked (projected report endpoint) :=
  match endpoint with
  | .Left => ⟨h.left, h.right⟩
  | .Right => ⟨h.right, h.left⟩

theorem project_spec (report : word_pair.Report) (endpoint : word_pair.Endpoint) :
    word_pair.project report endpoint ⦃ out => out = projected report endpoint ⦄ := by
  unfold word_pair.project
  cases endpoint <;> exact (WP.spec_ok _).mpr rfl

theorem projected_exact (report : word_pair.Report) (h : WordPair.Checked report) (endpoint : word_pair.Endpoint) :
    (model (projected report endpoint) (ofChecked report h endpoint)).den =
      select endpoint '' (WordPair.model report h).den := by
  cases endpoint
  · exact RwLog.Optimized.WordPair.Report.projectLeft_exact (WordPair.model report h)
  · exact RwLog.Optimized.WordPair.Report.projectRight_exact (WordPair.model report h)

private theorem classify_intersection {L R : Type} (a : DFA L) (b : DFA R) (g : GTerm) :
    (classify (a.intersection b) g).getD false = ((classify a g).getD false && (classify b g).getD false) := by
  unfold classify
  cases RwLog.Optimized.WordAutomata.decode g <;> simp

variable {nm : Option Nat → Sym}

def containsBudget (g : GTerm) : Nat := spineReads g + spineReads g

/-- Native membership observes the projected language and records remote
state transitions only for independent references. -/
def MembershipAt (p : Native) (hp : Checked p) (g : GTerm) (o : word_pair.Membership) : Prop :=
  (o.accepted = true ↔ g ∈ (model p hp).den) ∧
    match p.mode with
    | .Linked => o.remote_visits.val = 0
    | .Independent => o.remote_visits.val = (model p hp).there.reachable.card

theorem contains_spec (p : Native) (hp : Checked p) (s : store.Store) (term : store.TermId)
    (g : GTerm) (capacity : Usize) (hnm : Function.Injective nm) (ha : AlphabetAt nm p.alphabet)
    (hi : Inv s) (hg : GroundAt nm s term g) (hr : Room s (containsBudget g)) :
    word_pair.Projection.contains p s term capacity ⦃ result out =>
      ReadPost s out (containsBudget g) ∧
        match result with
        | .Ok o => MembershipAt p hp g o
        | .Err _ => True ⦄ := by
  obtain ⟨mode, alphabet, here, there⟩ := p
  unfold word_pair.Projection.contains
  cases mode with
  | Linked =>
    have hlocal : Room s (spineReads g) := hr.mono (Nat.le_add_right _ _)
    step with WordPair.accepts_term_spec here hp.here alphabet s term g hnm ha hi hg hlocal
      as ⟨a, t, hA, ha'⟩
    have hcontains : ∀ b : Bool,
        (b = true ↔ g ∈ (model ⟨.Linked, alphabet, here, there⟩ hp).den) ↔
        (b = true ↔ (classify (WordAutomata.model here hp.here) g).getD false = true ∧
          (classify (WordAutomata.model there hp.there) g).getD false = true) := by
      intro b
      have h := RwLog.Optimized.WordPair.Projection.contains_exact (model ⟨.Linked, alphabet, here, there⟩ hp) g
      change (classify ((WordAutomata.model here hp.here).intersection (WordAutomata.model there hp.there)) g).getD false = true ↔ _ at h
      rw [classify_intersection, Bool.and_eq_true] at h
      exact iff_congr Iff.rfl h.symm
    split
    · rename_i haTrue
      step with WordPair.accepts_term_spec there hp.there alphabet t term g hnm ha hA.inv
        (by simpa only [GroundAt, hA.nodes] using hg) (hA.room hr) as ⟨b, out, hB, hb⟩
      refine ⟨hA.trans hB, (hcontains _).mpr ?_, by simp⟩
      simp only [← ha', ← hb, haTrue, true_and]
    · rename_i haFalse
      refine (WP.spec_ok _).mpr ⟨hA.weaken (Nat.le_add_right _ _), (hcontains _).mpr ?_, by simp⟩
      simp only [← ha', Bool.eq_false_of_not_eq_true haFalse, Bool.false_eq_true, false_and]
  | Independent =>
    have hcontains : ∀ b : Bool,
        (b = true ↔ g ∈ (model ⟨.Independent, alphabet, here, there⟩ hp).den) ↔
        (b = true ↔ (classify (WordAutomata.model here hp.here) g).getD false = true ∧
          (WordAutomata.model there hp.there).isEmpty = false) := by
      intro b
      have h := RwLog.Optimized.WordPair.Projection.contains_exact (model ⟨.Independent, alphabet, here, there⟩ hp) g
      change ((classify (WordAutomata.model here hp.here) g).getD false && !(WordAutomata.model there hp.there).isEmpty) = true ↔ _ at h
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact iff_congr Iff.rfl h.symm
    step with WordPair.scan_diagonal_spec there hp.there capacity as ⟨scanned, hscan⟩
    cases scanned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same, ReadPost.refl s hi]
    | Ok scanned =>
      obtain ⟨empty, visits⟩ := scanned
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      change (if empty = true then ok (core.result.Result.Ok (word_pair.Membership.mk false visits), s) else do
          let (accepted, out) ← word_pair.accepts_term here alphabet s term
          ok (core.result.Result.Ok (word_pair.Membership.mk accepted visits), out)) ⦃ _ ⦄
      split
      · rename_i hempty
        refine (WP.spec_ok _).mpr ⟨ReadPost.refl s hi _, (hcontains _).mpr ?_, hscan.2⟩
        simp only [← hscan.1, hempty, Bool.true_eq_false, Bool.false_eq_true, and_false]
      · rename_i hnonempty
        have hempty : empty = false := Bool.eq_false_of_not_eq_true hnonempty
        step with WordPair.accepts_term_spec here hp.here alphabet s term g hnm ha hi hg
          (hr.mono (Nat.le_add_right _ _)) as ⟨b, out, hB, hb⟩
        refine ⟨hB.weaken (Nat.le_add_right _ _), (hcontains _).mpr ?_, hscan.2⟩
        simp only [← hb, ← hscan.1, hempty, and_true]

private def base (p : Native) : word_pair.Report := ⟨p.mode, p.alphabet, p.here, p.there⟩

/-- The sparse scan on a projection uses the same state accounting as its
underlying linked or independent pair. -/
def CheckAt (p : Native) (hp : Checked p) (check : word_pair.Check) : Prop :=
  WordPair.CheckAt (base p) ⟨hp.here, hp.there⟩ check

theorem check_spec (p : Native) (hp : Checked p) (capacity : Usize) :
    word_pair.Projection.check p capacity ⦃ result =>
      match result with
      | .Ok c => CheckAt p hp c ∧ (c.empty = true ↔ (model p hp).den = ∅)
      | .Err _ => True ⦄ := by
  unfold word_pair.Projection.check
  step with WordPair.report_spec p.mode p.alphabet p.here p.there hp.here hp.there as ⟨pair, hpair, _⟩
  subst pair
  refine WP.spec_mono (WordPair.check_spec (base p) ⟨hp.here, hp.there⟩ capacity) ?_
  intro result h
  cases result with
  | Err _ => trivial
  | Ok c =>
    refine ⟨h, ?_⟩
    rw [h.1]
    exact RwLog.Optimized.WordPair.Projection.check_empty (model p hp)

end RwLogVerified.WordPairProjection
