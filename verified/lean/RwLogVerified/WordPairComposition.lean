import RwLogVerified.WordPairRestriction
import RwLogVerified.WordPairRows

/-!
# Direct composition and converse of regular word reports

The two middle endpoints refer to the same word. Independent middle
constraints need only a shared witness. A link transports the middle
language to an outer endpoint.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPairComposition

open RwLog.Optimized.WordAutomata (DFA encode)
open RwLog.Optimized.WordPair (Mode language)
open WordAutomata (RustDfa States model Valid)
open WordAutomataIntersection (left)
open WordPairSource (borrowed)
open WordPairRestriction (ReportAt)
open WordPairRows (MaterializedAt)

abbrev Report := word_pair_source.Report
private abbrev leftD (report : Report) : RustDfa := left report.left
private abbrev rightD (report : Report) : RustDfa := left report.right

private def frame (mode : Mode) (A B : Set GTerm) : PRel :=
  {p | mode.accepts p = true ∧ p.1 ∈ A ∧ p.2 ∈ B}

private theorem middle_empty (m n : Mode) (A B C D : Set GTerm) (h : B ∩ C = ∅) :
    (frame m A B).comp (frame n C D) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨middle, ⟨_, _, hb⟩, ⟨_, hc, _⟩⟩
  have hm : middle ∈ B ∩ C := ⟨hb, hc⟩
  rw [h] at hm
  exact hm

private theorem middle_independent (A B C D : Set GTerm) (h : (B ∩ C).Nonempty) :
    (frame .independent A B).comp (frame .independent C D) = frame .independent A D := by
  ext ⟨l, r⟩
  simp only [PRel.comp, frame, Set.mem_ofPred_eq, Mode.accepts, true_and]
  constructor
  · rintro ⟨_, ⟨hL, _⟩, _, hR⟩
    exact ⟨hL, hR⟩
  · rintro ⟨hL, hR⟩
    obtain ⟨middle, hB, hC⟩ := h
    exact ⟨middle, ⟨hL, hB⟩, ⟨hC, hR⟩⟩

private theorem middle_linked_left (n : Mode) (A B C D : Set GTerm) :
    (frame .linked A B).comp (frame n C D) = frame n (A ∩ (B ∩ C)) D := by
  ext ⟨l, r⟩
  simp only [PRel.comp, frame, Set.mem_ofPred_eq, Mode.accepts, decide_eq_true_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨middle, ⟨rfl, hA, hB⟩, hN, hC, hD⟩
    exact ⟨hN, ⟨hA, hB, hC⟩, hD⟩
  · rintro ⟨hN, ⟨hA, hB, hC⟩, hD⟩
    exact ⟨l, ⟨rfl, hA, hB⟩, ⟨hN, hC, hD⟩⟩

private theorem middle_linked_right (A B C D : Set GTerm) :
    (frame .independent A B).comp (frame .linked C D) = frame .independent A (D ∩ (B ∩ C)) := by
  ext ⟨l, r⟩
  simp only [PRel.comp, frame, Set.mem_ofPred_eq, Mode.accepts, true_and, decide_eq_true_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨middle, ⟨hA, hB⟩, rfl, hC, hD⟩
    exact ⟨hA, hD, hB, hC⟩
  · rintro ⟨hA, hD, hB, hC⟩
    exact ⟨r, ⟨hA, hB⟩, ⟨rfl, hC, hD⟩⟩

private theorem language_intersection {A B : Type} (left : DFA A) (right : DFA B) :
    language (left.intersection right) = language left ∩ language right := by
  ext g
  simp only [language, Set.mem_ofPred_eq, Set.mem_inter_iff, DFA.intersection_accepts, Bool.and_eq_true]
  constructor
  · rintro ⟨w, h, hl, hr⟩
    exact ⟨⟨w, h, hl⟩, ⟨w, h, hr⟩⟩
  · rintro ⟨⟨l, heL, hL⟩, ⟨r, heR, hR⟩⟩
    obtain rfl := RwLog.Optimized.WordAutomata.encode_injective (heL.trans heR.symm)
    exact ⟨l, heL, hL, hR⟩

private theorem scan_language {S : Type} [DecidableEq S] [Fintype S] (dfa : DFA S) :
    dfa.isEmpty = true ↔ language dfa = ∅ := by
  exact RwLog.Optimized.WordPair.scan_empty dfa

/-- Swapping the checked endpoint tables denotes source converse. -/
theorem converse_spec {nm : Option Nat → Sym} {relation : PRel} (report : Report) (h : ReportAt nm relation report) :
    word_pair_source.Report.converse report ⦃ out => ReportAt nm relation.inv out ⦄ := by
  unfold word_pair_source.Report.converse
  rw [WP.spec_ok]
  refine ⟨⟨h.checked.right, h.checked.left⟩, h.alphabet, ?_⟩
  refine (congrArg PRel.inv h.exact).trans ?_
  ext p
  exact (RwLog.Optimized.WordPair.Report.mem_swap (WordPair.model (borrowed report) h.checked) p).symm

private theorem first_dfa_spec (table : word_automata.Intersection) :
    word_automata.Intersection.first_dfa table ⦃ view => view = left table ⦄ := by
  unfold word_automata.Intersection.first_dfa word_automata.Intersection.view
  exact (WP.spec_ok _).mpr rfl

private theorem table_size_spec (table : RustDfa) : word_automata.state_count table ⦃ size =>
    size.val = table.rows.val.length ⦄ := by
  unfold word_automata.state_count
  exact (WP.spec_ok _).mpr rfl

private theorem alphabets_total (a b : word_automata.Alphabet) :
    word_automata.same_alphabet a b ⦃ result => result = true ↔ a = b ⦄ := by
  cases a
  cases b
  unfold word_automata.same_alphabet
  dsimp only
  split
  · split <;> simp_all [WP.spec_ok]
  · simp_all [WP.spec_ok]

private abbrev middleModel (a b : Report) (ha : WordPair.Checked (borrowed a)) (hb : WordPair.Checked (borrowed b)) :=
  WordAutomataProduct.product (rightD a) (leftD b) ha.right hb.left

private abbrev MiddleAt (a b : Report) (ha : WordPair.Checked (borrowed a)) (hb : WordPair.Checked (borrowed b)) :=
  MaterializedAt (rightD a) (leftD b) ha.right hb.left

private def PlanAt (a b : Report) (ha : WordPair.Checked (borrowed a)) (hb : WordPair.Checked (borrowed b)) :
    word_pair_source.CompositionPlan → Prop
  | .Empty visits => visits.val = (middleModel a b ha hb).reachable.card ∧
      (middleModel a b ha hb).isEmpty = true
  | .Independent visits => visits.val = (middleModel a b ha hb).reachable.card ∧
      (middleModel a b ha hb).isEmpty = false ∧ a.mode = .Independent ∧ b.mode = .Independent
  | .RefineLeft outer visits => visits.val = (middleModel a b ha hb).reachable.card ∧ a.mode = .Linked ∧
      ∃ mid, ∃ hm : MiddleAt a b ha hb mid,
        MaterializedAt (leftD a) (left mid) ha.left hm.checked.left_valid outer
  | .RefineRight outer visits => visits.val = (middleModel a b ha hb).reachable.card ∧
      a.mode = .Independent ∧ b.mode = .Linked ∧ ∃ mid, ∃ hm : MiddleAt a b ha hb mid,
        MaterializedAt (rightD b) (left mid) hb.right hm.checked.left_valid outer

private theorem reached_empty_spec (l r : RustDfa) (hl : Valid l) (hr : Valid r) (queue : Vec WordAutomata.Pair)
    (h : WordAutomataProduct.Complete l r hl hr queue) : word_automata.scan_reached_view l r queue.deref ⦃ empty =>
      empty = (WordAutomataProduct.product l r hl hr).isEmpty ⦄ := by
  have hbound : ∀ p ∈ queue.deref.val, WordAutomata.InBounds l r p := by
    simpa only [Vec.deref, Slice.from_val] using h.2.1
  refine WP.spec_mono (WordAutomata.scan_reached_view_spec l r queue.deref hbound) ?_
  intro empty checked
  apply Bool.eq_iff_iff.mpr
  rw [DFA.isEmpty_iff]
  refine Iff.trans ?_ (WordAutomataProduct.complete_rejected_iff l r hl hr queue h)
  simpa only [Vec.deref, Slice.from_val] using checked

private theorem compose_plan_spec (a b : Report) (ha : WordPair.Checked (borrowed a))
    (hb : WordPair.Checked (borrowed b)) (capacity : Usize) :
    word_pair_source.compose_plan a b capacity ⦃ result =>
      match result with
      | .Ok plan => PlanAt a b ha hb plan
      | .Err _ => True ⦄ := by
  unfold word_pair_source.compose_plan
  step with first_dfa_spec a.right as ⟨middleLeft, hleft⟩
  step with first_dfa_spec b.left as ⟨middleRight, hright⟩
  subst middleLeft middleRight
  step with WordAutomataProduct.intersection_reachable_spec (rightD a) (leftD b) ha.right hb.left capacity
    as ⟨result, hreach⟩
  cases result with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
  | Ok reached =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    have visits := WordPair.complete_card (rightD a) (leftD b) ha.right hb.left reached hreach
    step with reached_empty_spec (rightD a) (leftD b) ha.right hb.left reached hreach as ⟨empty, he⟩
    split
    · rename_i hempty
      exact (WP.spec_ok _).mpr ⟨visits, he.symm.trans hempty⟩
    · rename_i hnonempty
      have hn := he.symm.trans (Bool.eq_false_of_not_eq_true hnonempty)
      split
      · rename_i hm
        split
        · rename_i hmode
          exact (WP.spec_ok _).mpr ⟨visits, hn, hm, hmode⟩
        · rename_i hmode
          step with WordPairRows.materialize_reached_spec (rightD a) (leftD b) ha.right hb.left reached hreach
            as ⟨reified, hreified⟩
          cases reified with
          | Err error => simp [WordAutomataIndex.residual_same]
          | Ok mid =>
            step with first_dfa_spec b.right as ⟨r, hr⟩
            step with first_dfa_spec mid as ⟨m, hp⟩
            subst r m
            step with WordPairRows.materialize_spec (rightD b) (left mid) hb.right hreified.checked.left_valid capacity
              as ⟨out, hout⟩
            cases out with
            | Err error => simp [WordAutomataIndex.residual_same]
            | Ok outer =>
              simp only [bind_ok, WP.spec_ok]
              exact ⟨visits, hm, hmode, mid, hreified, hout⟩
      · rename_i hmode
        step with WordPairRows.materialize_reached_spec (rightD a) (leftD b) ha.right hb.left reached hreach
          as ⟨reified, hreified⟩
        cases reified with
        | Err error => simp [WordAutomataIndex.residual_same]
        | Ok mid =>
          step with first_dfa_spec a.left as ⟨l, hl⟩
          step with first_dfa_spec mid as ⟨m, hp⟩
          subst l m
          step with WordPairRows.materialize_spec (leftD a) (left mid) ha.left hreified.checked.left_valid capacity
            as ⟨out, hout⟩
          cases out with
          | Err error => simp [WordAutomataIndex.residual_same]
          | Ok outer =>
            simp only [bind_ok, WP.spec_ok]
            exact ⟨visits, hmode, mid, hreified, hout⟩

variable {nm : Option Nat → Sym}

private abbrev langL (a : Report) (ha : WordPair.Checked (borrowed a)) := language (model (leftD a) ha.left)
private abbrev langR (a : Report) (ha : WordPair.Checked (borrowed a)) := language (model (rightD a) ha.right)

private theorem materialized_language {l r : RustDfa} {hl : Valid l} {hr : Valid r}
    {out : word_automata.Intersection} (h : MaterializedAt l r hl hr out) :
    language (model (left out) h.checked.left_valid) = language (model l hl) ∩ language (model r hr) := by
  rw [← language_intersection]
  ext g
  simp only [language, Set.mem_ofPred_eq, h.accepts]

private theorem frame_report {R : PRel} {a : Report} (ha : ReportAt nm R a) :
    R = frame (WordPair.mode a.mode) (langL a ha.checked) (langR a ha.checked) := ha.exact

private theorem frame_composed {R S : PRel} {a b : Report} (ha : ReportAt nm R a) (hb : ReportAt nm S b) :
    R.comp S = (frame (WordPair.mode a.mode) (langL a ha.checked) (langR a ha.checked)).comp
      (frame (WordPair.mode b.mode) (langL b hb.checked) (langR b hb.checked)) :=
  congrArg₂ PRel.comp (frame_report ha) (frame_report hb)

private theorem exact_empty {R S : PRel} {a b : Report} (ha : ReportAt nm R a) (hb : ReportAt nm S b)
    (hempty : (middleModel a b ha.checked hb.checked).isEmpty = true) : R.comp S = ∅ := by
  have hm : langR a ha.checked ∩ langL b hb.checked = ∅ :=
    (language_intersection _ _).symm.trans ((scan_language _).mp hempty)
  exact (frame_composed ha hb).trans (middle_empty _ _ _ _ _ _ hm)

private theorem exact_independent {R S : PRel} {a b : Report} (ha : ReportAt nm R a) (hb : ReportAt nm S b)
    (hma : a.mode = .Independent) (hmb : b.mode = .Independent)
    (h : (middleModel a b ha.checked hb.checked).isEmpty = false) :
    ReportAt nm (R.comp S) { a with mode := .Independent, right := b.right } := by
  refine ⟨⟨ha.checked.left, hb.checked.right⟩, ha.alphabet, ?_⟩
  have hframe := frame_composed ha hb
  rw [hma, hmb] at hframe
  obtain ⟨word, hw⟩ := (middleModel a b ha.checked hb.checked).exists_accepted_of_nonempty h
  have hm : (language (middleModel a b ha.checked hb.checked)).Nonempty := ⟨encode word, word, rfl, hw⟩
  have hmid : (langR a ha.checked ∩ langL b hb.checked).Nonempty := language_intersection _ _ ▸ hm
  exact hframe.trans (middle_independent _ _ _ _ hmid)

private theorem exact_left {R S : PRel} {a b : Report} (ha : ReportAt nm R a) (hb : ReportAt nm S b)
    (hma : a.mode = .Linked) {mid outer : word_automata.Intersection}
    (hm : MiddleAt a b ha.checked hb.checked mid)
    (ho : MaterializedAt (leftD a) (left mid) ha.checked.left hm.checked.left_valid outer) :
    ReportAt nm (R.comp S) { b with alphabet := a.alphabet, left := outer } := by
  refine ⟨⟨ho.checked.left_valid, hb.checked.right⟩, ha.alphabet, ?_⟩
  have hframe := frame_composed ha hb
  rw [hma] at hframe
  have hcarried : language (model (left outer) ho.checked.left_valid) =
      langL a ha.checked ∩ (langR a ha.checked ∩ langL b hb.checked) :=
    (materialized_language ho).trans (congrArg (fun terms => langL a ha.checked ∩ terms) (materialized_language hm))
  exact hframe.trans ((middle_linked_left _ _ _ _ _).trans
    (congrArg (fun terms => frame (WordPair.mode b.mode) terms (langR b hb.checked)) hcarried.symm))

private theorem exact_right {R S : PRel} {a b : Report} (ha : ReportAt nm R a) (hb : ReportAt nm S b)
    (hma : a.mode = .Independent) (hmb : b.mode = .Linked) {mid outer : word_automata.Intersection}
    (hm : MiddleAt a b ha.checked hb.checked mid)
    (ho : MaterializedAt (rightD b) (left mid) hb.checked.right hm.checked.left_valid outer) :
    ReportAt nm (R.comp S) { a with mode := .Independent, right := outer } := by
  refine ⟨⟨ha.checked.left, ho.checked.left_valid⟩, ha.alphabet, ?_⟩
  have hframe := frame_composed ha hb
  rw [hma, hmb] at hframe
  have hcarried : language (model (left outer) ho.checked.left_valid) =
      langR b hb.checked ∩ (langR a ha.checked ∩ langL b hb.checked) :=
    (materialized_language ho).trans (congrArg (fun terms => langR b hb.checked ∩ terms) (materialized_language hm))
  exact hframe.trans ((middle_linked_right _ _ _ _).trans
    (congrArg (frame .independent (langL a ha.checked)) hcarried.symm))

private def resultMode (a b : Report) : word_pair.Mode :=
  match a.mode with
  | .Linked => b.mode
  | .Independent => .Independent

private def outerRows (a b out : Report) : Nat :=
  match a.mode, b.mode with
  | .Linked, _ => out.left.rows.val.length
  | .Independent, .Linked => out.right.rows.val.length
  | .Independent, .Independent => 0

/-- Completion denotes the exact composition. The counters give the
reached middle product and any retained outer refinement. Declines return
both original symbolic operands. -/
def CompositionAt {nm : Option Nat → Sym} {R S : PRel} {a b : Report}
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) : word_pair_source.Composition → Prop
  | .Exact out work => ReportAt nm (R.comp S) out ∧ out.mode = resultMode a b ∧
      work.middle_visits.val = (middleModel a b ha.checked hb.checked).reachable.card ∧
        work.outer_visits.val = outerRows a b out
  | .Empty work => R.comp S = ∅ ∧
      work.middle_visits.val = (middleModel a b ha.checked hb.checked).reachable.card ∧ work.outer_visits.val = 0
  | .IncompatibleAlphabets a' b' => a' = a ∧ b' = b ∧ a.alphabet ≠ b.alphabet
  | .Limited a' b' _ => a' = a ∧ b' = b

theorem compose_spec {nm : Option Nat → Sym} {R S : PRel} (a b : Report)
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) (capacity : Usize) :
    word_pair_source.Report.compose a b capacity ⦃ result => CompositionAt ha hb result ⦄ := by
  unfold word_pair_source.Report.compose
  step with alphabets_total a.alphabet b.alphabet as ⟨compatible, hcompatible⟩
  split
  · step with compose_plan_spec a b ha.checked hb.checked capacity as ⟨result, hplan⟩
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    | Ok plan =>
      cases plan with
      | Empty visits => exact (WP.spec_ok _).mpr ⟨exact_empty ha hb hplan.2, hplan.1, by simp⟩
      | Independent visits =>
        obtain ⟨hvisits, hnonempty, hma, hmb⟩ := hplan
        exact (WP.spec_ok _).mpr
          ⟨exact_independent ha hb hma hmb hnonempty, by simp [resultMode, hma], hvisits, by simp [outerRows, hma, hmb]⟩
      | RefineLeft out visits =>
        obtain ⟨hvisits, hmode, mid, hmid, hout⟩ := hplan
        step with first_dfa_spec out as ⟨view, hview⟩
        subst view
        step with table_size_spec (left out) as ⟨outerVisits, hcount⟩
        exact ⟨exact_left ha hb hmode hmid hout, by simp [resultMode, hmode], hvisits,
          by simpa [outerRows, hmode, WordAutomataIntersection.left, Vec.deref] using hcount⟩
      | RefineRight out visits =>
        obtain ⟨hvisits, hma, hmb, mid, hmid, hout⟩ := hplan
        step with first_dfa_spec out as ⟨view, hview⟩
        subst view
        step with table_size_spec (left out) as ⟨outerVisits, hcount⟩
        exact ⟨exact_right ha hb hma hmb hmid hout, by simp [resultMode, hma], hvisits,
          by simpa [outerRows, hma, hmb, WordAutomataIntersection.left, Vec.deref] using hcount⟩
  · rename_i hfalse
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun he => hfalse (hcompatible.mpr he)⟩

end RwLogVerified.WordPairComposition
