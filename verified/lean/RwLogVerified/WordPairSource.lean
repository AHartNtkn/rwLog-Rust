import RwLogVerified.WordPairRows
import RwLogVerified.WordGrammarNative

/-! # Native recognition of equality-linked and independent source pairs -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.WordPairSource

open RwLog.Optimized.WordAutomata (DFA)
open WordPlan (Reads SymbolsAt)
open WordAutomataSource (AlphabetAt)
open WordAutomataIntersection (left right)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def identity : Span := ⟨.var 0, .var 0, []⟩

private def shape (m : word_pair.Mode) (l r : Rel) : Rel :=
  match m with
  | .Independent => .seq (.conv l) r
  | .Linked => .and (.seq (.conv l) r) (.span identity)

private def SourceAt (s : store.Store) (query : Rel) : Option (word_pair.Mode × eval.Expr × eval.Expr) → Prop
  | none => True
  | some (mode, left, right) => ∃ l r,
      ExprAt nm names s left l ∧ ExprAt nm names s right r ∧ query = shape mode l r

private theorem read_source_spec (arena : store.Store) (query : eval.Expr) {q : Rel}
    (hq : ExprAt nm names arena query q) (hi : Inv arena) (hr : Room arena 3) :
    word_pair_source.read_source arena query ⦃ result out =>
      Reads arena out 3 ∧ SourceAt (nm := nm) (names := names) out q result ⦄ := by
  unfold word_pair_source.read_source
  cases hq with
  | zero | span _ | or _ _ | conv _ | call _ => exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
  | seq hleft hright =>
    cases hleft with
    | zero | span _ | or _ _ | seq _ _ | and _ _ | call _ =>
      exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
    | conv hleft => exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, _, _, hleft, hright, rfl⟩
  | and hcore hguard =>
    cases hguard with
    | zero | or _ _ | seq _ _ | and _ _ | conv _ | call _ =>
      exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
    | @span guard source hguard =>
      step with WordPlan.variable_zero_spec arena guard.l hi (hr.mono (by omega)) as ⟨l, now, hL, hl⟩
      split
      · rename_i hyesL
        step with WordPlan.variable_zero_spec now guard.r hL.inv (hL.room (hr.mono (by omega)))
          as ⟨r, next, hR, hright⟩
        have hLR := hL.trans hR
        split
        · rename_i hyesR
          step with WordPlan.empty_constraints_spec next guard.c hR.inv (hLR.room hr)
            as ⟨clear, out, hC, hclear⟩
          have hreads := hLR.trans hC
          split
          · rename_i hyesC
            have hleft : source.l = .var 0 := hguard.l.unique (.var (.zero (hl.mp hyesL)))
            have hright : source.r = .var 0 := hguard.r.unique (.var (.zero ((hL.lookup _ _).mp (hright.mp hyesR))))
            have hclear := hguard.c.unique (.nil ((hLR.lookup _ _).mp (hclear.mp hyesC)))
            have hnil : source.c = [] := by cases hs : source.c <;> simp_all [encList]
            have hs : source = identity := by cases source; simp_all [identity]
            cases hcore with
            | zero | span _ | or _ _ | and _ _ | conv _ | call _ =>
              exact (WP.spec_ok _).mpr ⟨hreads, trivial⟩
            | seq hL hR =>
              cases hL with
              | zero | span _ | or _ _ | seq _ _ | and _ _ | call _ =>
                exact (WP.spec_ok _).mpr ⟨hreads, trivial⟩
              | conv hl =>
                exact (WP.spec_ok _).mpr ⟨hreads, _, _, hl.extends hreads.extends, hR.extends hreads.extends,
                  by rw [hs]; rfl⟩
          · exact (WP.spec_ok _).mpr ⟨hreads, trivial⟩
        · exact (WP.spec_ok _).mpr ⟨hLR.mono (by omega), trivial⟩
      · exact (WP.spec_ok _).mpr ⟨hL.mono (by omega), trivial⟩

private def toMode : word_pair.Mode → RwLog.Optimized.WordPair.Mode
  | .Independent => .independent
  | .Linked => .linked

def borrowed (report : word_pair_source.Report) : word_pair.Report :=
  ⟨report.mode, report.alphabet, left report.left, left report.right⟩

/-- Complete source representation for the single native report. -/
structure ExactAt (P : Program) (q : Rel) (report : word_pair_source.Report) : Prop where
  checked : WordPair.Checked (borrowed report)
  alphabet : AlphabetAt nm report.alphabet
  exact : P.pairs q = (WordPair.model (borrowed report) checked).den

private theorem compose_exact (P : Program) (m : word_pair.Mode) (l r : Rel)
    {L R : Type} (leftModel : DFA L) (rightModel : DFA R)
    (hl : P.pairs l = {p | p.1 = .sym "nil" ∧ p.2 ∈ RwLog.Optimized.WordPair.language leftModel})
    (hr : P.pairs r = {p | p.1 = .sym "nil" ∧ p.2 ∈ RwLog.Optimized.WordPair.language rightModel}) :
    P.pairs (shape m l r) = (RwLog.Optimized.WordPair.Report.mk (toMode m) leftModel rightModel).den := by
  have hbase (p : GTerm × GTerm) :
      p ∈ P.pairs (.seq (.conv l) r) ↔
        p.1 ∈ RwLog.Optimized.WordPair.language leftModel ∧ p.2 ∈ RwLog.Optimized.WordPair.language rightModel := by
    change (∃ mid, (mid, p.1) ∈ P.pairs l ∧ (mid, p.2) ∈ P.pairs r) ↔ _
    rw [hl, hr]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨_, hl⟩, _, hr⟩
      exact ⟨hl, hr⟩
    · rintro ⟨hl, hr⟩
      exact ⟨.sym "nil", ⟨rfl, hl⟩, ⟨rfl, hr⟩⟩
  ext p
  cases m with
  | Independent => simpa only [shape, toMode, RwLog.Optimized.WordPair.Report.mem_independent] using hbase p
  | Linked =>
    change (p ∈ P.pairs (.seq (.conv l) r) ∧ p ∈ identity.denAt P.sorts.interp) ↔
      p ∈ (RwLog.Optimized.WordPair.Report.mk .linked leftModel rightModel).den
    have hEq : p ∈ identity.denAt P.sorts.interp ↔ p.1 = p.2 := by
      constructor
      · rintro ⟨σ, hl, hr, _⟩
        exact hl.trans hr.symm
      · intro h
        exact ⟨fun _ => p.1, rfl, h.symm, by simp [identity]⟩
    rw [hbase p, hEq]
    simp only [RwLog.Optimized.WordPair.Report.den, Set.mem_ofPred_eq, RwLog.Optimized.WordPair.Mode.accepts,
      decide_eq_true_eq]
    tauto

private theorem views_spec (report : word_grammar.Report) : word_grammar.Report.views report ⦃ a l r =>
    a = report.alphabet ∧ l = left report.language ∧ r = right report.language ⦄ := by
  unfold word_grammar.Report.views word_automata.Intersection.first_dfa word_automata.Intersection.second_dfa
    word_automata.Intersection.view
  simp

private theorem materialized_endpoint (P : Program) (q : Rel) (input : word_grammar.Report)
    (hi : WordGrammarNative.ExactAt nm P q input) (out : word_automata.Intersection)
    (ho : WordPairRows.MaterializedAt (left input.language) (right input.language)
      hi.checked.left_valid hi.checked.right_valid out) :
    P.pairs q = {p | p.1 = .sym "nil" ∧
      p.2 ∈ RwLog.Optimized.WordPair.language (WordAutomata.model (left out) ho.checked.left_valid)} := by
  rw [hi.exact]
  ext p
  rw [WordGrammarNative.reportModel, RwLog.Optimized.WordAnswer.Report.mem_fromNil]
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  simp only [RwLog.Optimized.WordAnswer.Family.words, RwLog.Optimized.WordPair.language, Set.mem_ofPred_eq,
    ho.accepts, WordAutomataProduct.product, DFA.intersection_accepts, Bool.and_eq_true,
    WordAutomataIntersection.family]

private theorem make_exact (P : Program) (l r : Rel) (mode : word_pair.Mode)
    (lInput rInput : word_grammar.Report)
    (hl : WordGrammarNative.ExactAt nm P l lInput) (hr : WordGrammarNative.ExactAt nm P r rInput)
    (lOutput rOutput : word_automata.Intersection)
    (hlo : WordPairRows.MaterializedAt (left lInput.language) (right lInput.language)
      hl.checked.left_valid hl.checked.right_valid lOutput)
    (hro : WordPairRows.MaterializedAt (left rInput.language) (right rInput.language)
      hr.checked.left_valid hr.checked.right_valid rOutput) :
    ExactAt (nm := nm) P (shape mode l r) ⟨mode, lInput.alphabet, lOutput, rOutput⟩ := by
  refine ⟨⟨hlo.checked.left_valid, hro.checked.left_valid⟩, hl.alphabet, ?_⟩
  have h := compose_exact P mode l r (WordAutomata.model (left lOutput) hlo.checked.left_valid)
    (WordAutomata.model (left rOutput) hro.checked.left_valid) (materialized_endpoint P l lInput hl lOutput hlo)
    (materialized_endpoint P r rInput hr rOutput hro)
  cases mode <;> exact h

/-- Source checking reads a possible identity guard and both validated
ordered grammar tables. Reachability acts on the returned immutable rows. -/
def compileBudget (states : Nat) : Nat := 3 + 13 * states + 13 * states

def Compiles (P : Program) (q : Rel) : word_pair_source.Compilation → Prop
  | .Exact report => ExactAt (nm := nm) P q report
  | .Unsupported | .StateLimit | .ProductLimit => True

theorem try_report_spec (arena : store.Store) (definitions : Slice eval.Expr) (query : eval.Expr)
    (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize)
    (P : Program) (q : Rel) (hi : Inv arena) (hP : ProgramAt nm names arena definitions P)
    (hq : ExprAt nm names arena query q) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room arena (compileBudget states.val.length)) :
    word_pair_source.try_report arena definitions query states symbols rowLimit pairLimit ⦃ result out =>
      Reads arena out (compileBudget states.val.length) ∧ Compiles (nm := nm) P q result ⦄ := by
  unfold word_pair_source.try_report
  have hr0 : 3 ≤ compileBudget states.val.length := by unfold compileBudget; omega
  have hr1 : 3 + 13 * states.val.length ≤ compileBudget states.val.length := Nat.le_add_right _ _
  step with read_source_spec arena query hq hi (hroom.mono hr0) as ⟨shapeOut, a, hA, hshape⟩
  cases shapeOut with
  | none => exact (WP.spec_ok _).mpr ⟨hA.mono hr0, trivial⟩
  | some shapeOut =>
    obtain ⟨m, rawL, rawR⟩ := shapeOut
    obtain ⟨l, r, hL, hR, rfl⟩ := hshape
    step with WordGrammarNative.try_report_spec a definitions P rawL l states symbols rowLimit hnames hA.inv
      (hP.extends hA.extends) hL hs (hA.room (hroom.mono hr1)) as ⟨left, b, hB, hleft⟩
    have hAB := hA.trans hB
    cases left with
    | Unsupported | StateLimit => exact (WP.spec_ok _).mpr ⟨hAB.mono hr1, trivial⟩
    | Exact left =>
      have hLeft : WordGrammarNative.ExactAt nm P l left := hleft
      step with WordGrammarNative.try_report_spec b definitions P rawR r states symbols rowLimit hnames hB.inv
        (hP.extends hAB.extends) (hR.extends hB.extends) hs (hAB.room hroom) as ⟨right, out, hC, hright⟩
      have hABC := hAB.trans hC
      cases right with
      | Unsupported | StateLimit => exact (WP.spec_ok _).mpr ⟨hABC, trivial⟩
      | Exact right =>
        have hRight : WordGrammarNative.ExactAt nm P r right := hright
        step with views_spec left as ⟨alphabet, first, second, ha, hfirst, hsecond⟩
        subst alphabet first second
        step with WordPairRows.materialize_spec (WordAutomataIntersection.left left.language)
          (WordAutomataIntersection.right left.language) hLeft.checked.left_valid hLeft.checked.right_valid pairLimit
          as ⟨lOut, hl⟩
        cases lOut with
        | Err _ => exact (WP.spec_ok _).mpr ⟨hABC, trivial⟩
        | Ok lOut =>
          step with views_spec right as ⟨_, first, second, _, hfirst, hsecond⟩
          subst first second
          step with WordPairRows.materialize_spec (WordAutomataIntersection.left right.language)
            (WordAutomataIntersection.right right.language) hRight.checked.left_valid hRight.checked.right_valid pairLimit
            as ⟨rOut, hr⟩
          cases rOut with
          | Err _ => exact (WP.spec_ok _).mpr ⟨hABC, trivial⟩
          | Ok rOut => exact (WP.spec_ok _).mpr ⟨hABC, make_exact P l r m left right hLeft hRight lOut rOut hl hr⟩

theorem view_spec (report : word_pair_source.Report) : word_pair_source.Report.view report ⦃ out =>
    out = borrowed report ⦄ := by
  unfold word_pair_source.Report.view word_automata.Intersection.first_dfa word_automata.Intersection.view
    word_pair.report
  simp [borrowed, WordAutomataIntersection.left]

theorem contains_spec (report : word_pair_source.Report) (arena : store.Store)
    (left right : store.TermId) (l r : GTerm) (P : Program) (q : Rel)
    (ha : ExactAt (nm := nm) P q report) (hi : Inv arena) (hnm : Function.Injective nm)
    (hl : WordAutomataSource.GroundAt nm arena left l) (hr : WordAutomataSource.GroundAt nm arena right r)
    (hroom : Room arena (WordPair.containsBudget l r)) :
    word_pair_source.Report.contains report arena left right ⦃ accepts out =>
      FiniteSource.ReadPost arena out (WordPair.containsBudget l r) ∧ (accepts = true ↔ (l, r) ∈ P.pairs q) ⦄ := by
  unfold word_pair_source.Report.contains
  step with view_spec report as ⟨view, hv⟩
  subst view
  rw [ha.exact]
  exact WordPair.contains_source_spec _ ha.checked arena left right l r hnm ha.alphabet hi hl hr hroom

theorem check_spec (report : word_pair_source.Report) (capacity : Usize) (P : Program) (q : Rel)
    (ha : ExactAt (nm := nm) P q report) : word_pair_source.Report.check report capacity ⦃ result =>
      match result with
      | .Ok check => WordPair.CheckAt (borrowed report) ha.checked check ∧ (check.empty = true ↔ P.pairs q = ∅)
      | .Err _ => True ⦄ := by
  unfold word_pair_source.Report.check
  step with view_spec report as ⟨view, hv⟩
  subst view
  refine WP.spec_mono (WordPair.check_spec _ ha.checked capacity) ?_
  intro result h
  cases result with
  | Err _ => trivial
  | Ok check => exact ⟨h, ha.exact.symm ▸ WordPair.CheckAt.empty_iff h⟩

private theorem recordedVisits (pair : word_pair.Report) (hv : WordPair.Checked pair) (check : word_pair.Check)
    (h : WordPair.CheckAt pair hv check) :
    check.first_visits.val + check.second_visits.val ≤ (WordPair.model pair hv).visitCapacity := by
  have he : check.first_visits.val + check.second_visits.val = (WordPair.model pair hv).check.visited := by
    obtain ⟨mode, alphabet, left, right⟩ := pair
    cases mode with
    | Independent =>
      change check.first_visits.val + check.second_visits.val =
        (WordAutomata.model left hv.left).reachable.card + (WordAutomata.model right hv.right).reachable.card
      rw [h.2.1, h.2.2]
      rfl
    | Linked =>
      change check.first_visits.val + check.second_visits.val =
        ((WordAutomata.model left hv.left).intersection (WordAutomata.model right hv.right)).reachable.card
      rw [h.2.1, h.2.2, Nat.add_zero]
      rfl
  rw [he]
  exact (WordPair.model pair hv).check_cost.1

/-- A decided attempt gives exact source emptiness and an exact accounting
of the queued states within the corresponding finite carrier. -/
def AttemptAt (nm : Option Nat → Sym) (P : Program) (q : Rel) : word_pair_source.Attempt → Prop
  | .Checked check => (check.empty = true ↔ P.pairs q = ∅) ∧
      ∃ report, ∃ h : ExactAt (nm := nm) P q report,
        WordPair.CheckAt (borrowed report) h.checked check ∧
          check.first_visits.val + check.second_visits.val ≤ (WordPair.model (borrowed report) h.checked).visitCapacity
  | .NotAttempted | .Unsupported | .StateLimit | .ProductLimit => True

theorem try_empty_spec (arena : store.Store) (definitions : Slice eval.Expr) (query : eval.Expr)
    (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize)
    (P : Program) (q : Rel) (hi : Inv arena) (hP : ProgramAt nm names arena definitions P)
    (hq : ExprAt nm names arena query q) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room arena (compileBudget states.val.length)) :
    word_pair_source.try_empty arena definitions query states symbols rowLimit pairLimit ⦃ attempt out =>
      Reads arena out (compileBudget states.val.length) ∧ AttemptAt nm P q attempt ⦄ := by
  unfold word_pair_source.try_empty
  step with try_report_spec arena definitions query states symbols rowLimit pairLimit P q hi hP hq hnames hs hroom
    as ⟨compiled, out, hreads, hcompiles⟩
  cases compiled with
  | Unsupported | StateLimit | ProductLimit => exact (WP.spec_ok _).mpr ⟨hreads, trivial⟩
  | Exact report =>
    step with check_spec report pairLimit P q hcompiles as ⟨result, checked⟩
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr ⟨hreads, trivial⟩
    | Ok check =>
      exact (WP.spec_ok _).mpr ⟨hreads, checked.2, report, hcompiles, checked.1, recordedVisits _ _ _ checked.1⟩

end RwLogVerified.WordPairSource
