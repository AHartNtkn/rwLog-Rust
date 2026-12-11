import RwLogVerified.WordPairComposition

/-!
# Intersection of checked regular word reports

Corresponding endpoint automata are intersected over their reachable products.
The result requires endpoint equality whenever either operand requires it.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPairIntersection

open RwLog.Optimized.WordPair (Mode language)
open WordAutomata (RustDfa Valid model)
open WordAutomataIntersection (left)
open WordAutomataProduct (product)
open WordPairSource (borrowed)
open WordPairRestriction (ReportAt)
open WordPairRows (MaterializedAt materialize_bounded_spec)
open WordPairComposition (alphabets_total first_dfa_spec materialized_language table_size_spec)

abbrev Report := word_pair_source.Report
private abbrev Table := word_automata.Intersection
private abbrev leftD (report : Report) : RustDfa := left report.left
private abbrev rightD (report : Report) : RustDfa := left report.right

/-- The equality requirement for the intersection. -/
def intersectionMode : word_pair.Mode → word_pair.Mode → word_pair.Mode
  | .Independent, .Independent => .Independent
  | _, _ => .Linked

private theorem mode_spec (a b : word_pair.Mode) :
    word_pair_source.intersection_mode a b ⦃ out => out = intersectionMode a b ⦄ := by
  cases a <;> cases b <;> exact (WP.spec_ok _).mpr rfl

private theorem mode_accepts (a b : word_pair.Mode) (p : GTerm × GTerm) :
    (WordPair.mode (intersectionMode a b)).accepts p = true ↔
      (WordPair.mode a).accepts p = true ∧ (WordPair.mode b).accepts p = true := by
  cases a <;> cases b <;> simp [intersectionMode, WordPair.mode, Mode.accepts]

private def TablesAt (a b : Report) (ha : WordPair.Checked (borrowed a)) (hb : WordPair.Checked (borrowed b))
    (capacity : Usize) :
    core.result.Result (Table × Table) word_automata.CapacityError → Prop
  | .Ok (first, second) => MaterializedAt (leftD a) (leftD b) ha.left hb.left first ∧
      MaterializedAt (rightD a) (rightD b) ha.right hb.right second ∧
      first.rows.val.length ≤ capacity.val ∧ second.rows.val.length ≤ capacity.val
  | .Err _ => True

private theorem intersect_tables_spec (a b : Report) (ha : WordPair.Checked (borrowed a))
    (hb : WordPair.Checked (borrowed b)) (capacity : Usize) :
    word_pair_source.intersect_tables a b capacity ⦃ TablesAt a b ha hb capacity ⦄ := by
  unfold word_pair_source.intersect_tables
  step with first_dfa_spec a.left as ⟨aLeft, haLeft⟩
  step with first_dfa_spec b.left as ⟨bLeft, hbLeft⟩
  subst aLeft bLeft
  step with materialize_bounded_spec (leftD a) (leftD b) ha.left hb.left capacity as ⟨first, hfirst⟩
  cases first with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same, TablesAt]
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with first_dfa_spec a.right as ⟨aRight, haRight⟩
    step with first_dfa_spec b.right as ⟨bRight, hbRight⟩
    subst aRight bRight
    step with materialize_bounded_spec (rightD a) (rightD b) ha.right hb.right capacity as ⟨second, hsecond⟩
    cases second with
    | Err _ => simp [WordAutomataIndex.residual_same, TablesAt]
    | Ok second =>
      simp only [bind_ok, WP.spec_ok]
      exact ⟨hfirst.1, hsecond.1, hfirst.2, hsecond.2⟩

private theorem exact_intersection {nm : Option Nat → Sym} {R S : PRel} {a b : Report}
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) {first second : Table}
    (hfirst : MaterializedAt (leftD a) (leftD b) ha.checked.left hb.checked.left first)
    (hsecond : MaterializedAt (rightD a) (rightD b) ha.checked.right hb.checked.right second) :
    ReportAt nm (R ∩ S) ⟨intersectionMode a.mode b.mode, a.alphabet, first, second⟩ := by
  refine ⟨⟨hfirst.checked.left_valid, hsecond.checked.left_valid⟩, ha.alphabet, ?_⟩
  refine (congrArg₂ (fun l r : PRel => l ∩ r) ha.exact hb.exact).trans ?_
  ext p
  change ((WordPair.mode a.mode).accepts p = true ∧ p.1 ∈ language (model (leftD a) ha.checked.left) ∧
      p.2 ∈ language (model (rightD a) ha.checked.right)) ∧
    ((WordPair.mode b.mode).accepts p = true ∧ p.1 ∈ language (model (leftD b) hb.checked.left) ∧
      p.2 ∈ language (model (rightD b) hb.checked.right)) ↔
    (WordPair.mode (intersectionMode a.mode b.mode)).accepts p = true ∧
      p.1 ∈ language (model (left first) hfirst.checked.left_valid) ∧
      p.2 ∈ language (model (left second) hsecond.checked.left_valid)
  rw [mode_accepts, materialized_language hfirst, materialized_language hsecond]
  simp only [Set.mem_inter_iff]
  tauto

private theorem visits_of_size {a b : RustDfa} {ha : Valid a} {hb : Valid b} {out : Table}
    (h : MaterializedAt a b ha hb out) {count : Usize} (hc : count.val = (left out).rows.val.length) :
    count.val = (product a b ha hb).reachable.card := by
  rw [hc]
  simpa [WordAutomataIntersection.left, Vec.deref] using h.rows_count

/-- Success denotes the exact intersection and records each reached product size.
Either refusal preserves both complete reports. -/
def IntersectionAt {nm : Option Nat → Sym} {R S : PRel} {a b : Report}
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) : word_pair_source.ReportIntersection → Prop
  | .Exact out work => ReportAt nm (R ∩ S) out ∧ out.mode = intersectionMode a.mode b.mode ∧
      work.left_visits.val = (product (leftD a) (leftD b) ha.checked.left hb.checked.left).reachable.card ∧
      work.right_visits.val = (product (rightD a) (rightD b) ha.checked.right hb.checked.right).reachable.card
  | .IncompatibleAlphabets a' b' => a' = a ∧ b' = b ∧ a.alphabet ≠ b.alphabet
  | .Limited a' b' _ => a' = a ∧ b' = b

/-- Borrowed inputs remain available on either refusal. -/
def BorrowedIntersectionAt {nm : Option Nat → Sym} {R S : PRel} {a b : Report}
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) (capacity : Usize) : word_pair_source.IntersectionResult → Prop
  | .Exact out work => IntersectionAt ha hb (.Exact out work) ∧
      work.left_visits.val ≤ capacity.val ∧ work.right_visits.val ≤ capacity.val
  | .IncompatibleAlphabets => a.alphabet ≠ b.alphabet
  | .Limited _ => True

/-- Reachable endpoint products preserve membership under borrowed input. -/
theorem intersect_ref_spec {nm : Option Nat → Sym} {R S : PRel} (a b : Report)
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) (capacity : Usize) :
    word_pair_source.Report.intersect_ref a b capacity ⦃ BorrowedIntersectionAt ha hb capacity ⦄ := by
  unfold word_pair_source.Report.intersect_ref
  step with alphabets_total a.alphabet b.alphabet as ⟨compatible, hcompatible⟩
  split
  · step with intersect_tables_spec a b ha.checked hb.checked capacity as ⟨tables, htables⟩
    cases tables with
    | Err _ => exact (WP.spec_ok _).mpr trivial
    | Ok tables =>
      obtain ⟨first, second⟩ := tables
      obtain ⟨hfirst, hsecond, hfirstCap, hsecondCap⟩ := htables
      step with first_dfa_spec first as ⟨firstView, hfirstView⟩
      subst firstView
      step with table_size_spec (left first) as ⟨leftVisits, hleftVisits⟩
      step with first_dfa_spec second as ⟨secondView, hsecondView⟩
      subst secondView
      step with table_size_spec (left second) as ⟨rightVisits, hrightVisits⟩
      step with mode_spec a.mode b.mode as ⟨mode, hmode⟩
      subst mode
      refine ⟨⟨exact_intersection ha hb hfirst hsecond, rfl, visits_of_size hfirst hleftVisits,
        visits_of_size hsecond hrightVisits⟩, ?_, ?_⟩
      · simpa [hleftVisits, WordAutomataIntersection.left, Vec.deref] using hfirstCap
      · simpa [hrightVisits, WordAutomataIntersection.left, Vec.deref] using hsecondCap
  · rename_i hfalse
    exact (WP.spec_ok _).mpr fun he => hfalse (hcompatible.mpr he)

/-- Consuming intersection additionally returns both reports on refusal. -/
theorem intersect_spec {nm : Option Nat → Sym} {R S : PRel} (a b : Report)
    (ha : ReportAt nm R a) (hb : ReportAt nm S b) (capacity : Usize) :
    word_pair_source.Report.intersect a b capacity ⦃ IntersectionAt ha hb ⦄ := by
  unfold word_pair_source.Report.intersect
  step with intersect_ref_spec a b ha hb capacity as ⟨result, hresult⟩
  cases result with
  | Exact _ _ => exact (WP.spec_ok _).mpr hresult.1
  | IncompatibleAlphabets => exact (WP.spec_ok _).mpr ⟨rfl, rfl, hresult⟩
  | Limited _ => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

end RwLogVerified.WordPairIntersection
