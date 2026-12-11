import RwLog.Optimized.WordPair
import RwLogVerified.WordAutomataSource
import RwLogVerified.WordAutomataProduct
import RwLogVerified.FinitePlanHelpers
import RwLogVerified.FiniteSource

/-! # Native operations for exact binary-word pairs -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPair

open RwLog.Optimized.WordAutomata (DFA classify)
open RwLog.Optimized.WordPair (Mode)
open RwLogVerified.WordAutomata (RustDfa States Valid JointlyAccepting pairState InBounds)
open WordAutomataProduct (Complete product)
open WordAutomataSource (AlphabetAt GroundAt spineReads Classification observed)

abbrev Native := word_pair.Report

structure Checked (report : Native) : Prop where
  left : Valid report.left
  right : Valid report.right

private def mode : word_pair.Mode → Mode
  | .Independent => .independent
  | .Linked => .linked

def model (report : Native) (valid : Checked report) :
    RwLog.Optimized.WordPair.Report (States report.left) (States report.right) :=
  ⟨mode report.mode, WordAutomata.model report.left valid.left, WordAutomata.model report.right valid.right⟩

/-- Construct a word pair using two already checked automata. -/
theorem report_spec (m : word_pair.Mode) (alphabet : word_automata.Alphabet) (left right : RustDfa)
    (hl : Valid left) (hr : Valid right) : word_pair.report m alphabet left right ⦃ out =>
      out = ⟨m, alphabet, left, right⟩ ∧ Checked out ⦄ := by
  unfold word_pair.report
  exact (WP.spec_ok _).mpr ⟨rfl, hl, hr⟩

private theorem complete_card (left right : RustDfa) (hl : Valid left) (hr : Valid right)
    (queue : Vec WordAutomata.Pair) (hq : Complete left right hl hr queue) :
    queue.val.length = (product left right hl hr).reachable.card := by
  let raw : WordAutomata.Pair → Nat × Nat := fun p => (p.1.val, p.2.val)
  let named : States left × States right → Nat × Nat := fun p => (p.1.val, p.2.val)
  have hn : Function.Injective named := fun p q h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hr' : Function.Injective raw := by
    intro p q he
    exact Prod.ext (by have := congrArg Prod.fst he; scalar_tac)
      (by have := congrArg Prod.snd he; scalar_tac)
  have hd : (queue.val.map raw).Nodup := hq.1.map hr'
  have he : (queue.val.map raw).toFinset = (product left right hl hr).reachable.image named := by
    ext key
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hk⟩
      have hb := hq.2.1 p hp
      exact ⟨pairState left right p hb, (hq.2.2 _).mpr ⟨p, hp, hb, rfl⟩, hk⟩
    · rintro ⟨state, hs, hk⟩
      obtain ⟨p, hp, hb, rfl⟩ := (hq.2.2 state).mp hs
      exact ⟨p, hp, hk⟩
  rw [← Finset.card_image_of_injective _ hn, ← he, List.toFinset_card_of_nodup hd, List.length_map]

private theorem diagonal_card {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) :
    (a.intersection a).reachable.card = a.reachable.card := by
  let diagonal : S → S × S := fun s => (s, s)
  have hi : Function.Injective diagonal := fun _ _ h => congrArg Prod.fst h
  have h : (a.intersection a).reachable = a.reachable.image diagonal := by
    ext state
    simp only [DFA.mem_reachable, Finset.mem_image]
    have runs (w : List Bool) : (a.intersection a).runFrom (a.intersection a).start w = diagonal (a.runFrom a.start w) :=
      DFA.productWith_runFrom _ _ _ _ _
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, (runs _).symm⟩
    · rintro ⟨s, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, runs _⟩
  rw [h, Finset.card_image_of_injective _ hi]

private theorem diagonal_empty {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) :
    (a.intersection a).isEmpty = a.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp [DFA.isEmpty_iff]

private theorem scan_spec (left right : RustDfa) (hl : Valid left) (hr : Valid right) (capacity : Usize) :
    word_pair.scan left right capacity ⦃ result =>
      match result with
      | .Ok (empty, visits) => empty = (product left right hl hr).isEmpty ∧
          visits.val = (product left right hl hr).reachable.card
      | .Err _ => True ⦄ := by
  unfold word_pair.scan
  step with WordAutomataProduct.intersection_reachable_spec left right hl hr capacity as ⟨result, hreach⟩
  cases result with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
  | Ok queue =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step with WordAutomata.scan_spec left right queue hreach.2.1 as ⟨empty, hempty⟩
    refine ⟨Bool.eq_iff_iff.mpr ?_, complete_card left right hl hr queue hreach⟩
    rw [DFA.isEmpty_iff]
    exact hempty.trans (WordAutomataProduct.complete_rejected_iff left right hl hr queue hreach)

private theorem scan_diagonal_spec (dfa : RustDfa) (hv : Valid dfa) (capacity : Usize) :
    word_pair.scan dfa dfa capacity ⦃ result =>
      match result with
      | .Ok (empty, visits) => empty = (WordAutomata.model dfa hv).isEmpty ∧
          visits.val = (WordAutomata.model dfa hv).reachable.card
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (scan_spec dfa dfa hv hv capacity) ?_
  intro result h
  cases result with
  | Err _ => trivial
  | Ok pair =>
    obtain ⟨empty, visits⟩ := pair
    exact ⟨h.1.trans (diagonal_empty _), h.2.trans (diagonal_card _)⟩

/-- The first queue visits the shared synchronized states in linked mode.
Independent mode records each endpoint queue exactly. -/
def CheckAt (report : Native) (hv : Checked report) (check : word_pair.Check) : Prop :=
  let pure := model report hv
  check.empty = pure.check.empty ∧
    match report.mode with
    | .Linked => check.first_visits.val = (pure.left.intersection pure.right).reachable.card ∧
        check.second_visits.val = 0
    | .Independent => check.first_visits.val = pure.left.reachable.card ∧
        check.second_visits.val = pure.right.reachable.card

theorem check_spec (report : Native) (hv : Checked report) (capacity : Usize) :
    word_pair.Report.check report capacity ⦃ result =>
      match result with
      | .Ok check => CheckAt report hv check
      | .Err _ => True ⦄ := by
  obtain ⟨m, alphabet, left, right⟩ := report
  unfold word_pair.Report.check
  cases m with
  | Linked =>
    step with scan_spec left right hv.left hv.right capacity as ⟨out, hout⟩
    cases out with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
    | Ok pair =>
      obtain ⟨empty, visits⟩ := pair
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hresult : CheckAt ⟨.Linked, alphabet, left, right⟩ hv ⟨empty, visits, 0#usize⟩ :=
        ⟨hout.1, hout.2, by simp⟩
      exact (WP.spec_ok _).mpr hresult
  | Independent =>
    step with scan_diagonal_spec left hv.left capacity as ⟨first, hl⟩
    cases first with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
    | Ok first =>
      obtain ⟨a, leftVisits⟩ := first
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step with scan_diagonal_spec right hv.right capacity as ⟨second, hr⟩
      cases second with
      | Err error => simp [WordAutomataIndex.residual_same]
      | Ok second =>
        obtain ⟨b, rightVisits⟩ := second
        simp only [bind_ok]
        have he := congrArg₂ (· || ·) hl.1 hr.1
        split
        · rename_i heLeft
          refine (WP.spec_ok _).mpr ⟨?_, hl.2, hr.2⟩
          change true = ((WordAutomata.model left hv.left).isEmpty || (WordAutomata.model right hv.right).isEmpty)
          simpa only [heLeft, Bool.true_or] using he
        · rename_i heLeft
          have hf : a = false := Bool.eq_false_of_not_eq_true heLeft
          refine (WP.spec_ok _).mpr ⟨?_, hl.2, hr.2⟩
          change b = ((WordAutomata.model left hv.left).isEmpty || (WordAutomata.model right hv.right).isEmpty)
          simpa only [hf, Bool.false_or] using he

/-- A returned Boolean decides source relation emptiness. -/
theorem CheckAt.empty_iff {report : Native} {hv : Checked report} {c : word_pair.Check}
    (hc : CheckAt report hv c) : c.empty = true ↔ (model report hv).den = ∅ := by
  rw [hc.1, RwLog.Optimized.WordPair.Report.check_empty]

open FiniteSource (ReadPost)

variable {nm : Option Nat → Sym}

private theorem mode_allows_spec (m : word_pair.Mode) (arena : store.Store) (left right : store.TermId)
    (l r : GTerm) (hnm : Function.Injective nm) (hi : Inv arena)
    (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r) (hroom : Room arena 1) :
    word_pair.mode_allows m arena left right ⦃ allow next =>
      ReadPost arena next 1 ∧ allow = (mode m).accepts (l, r) ⦄ := by
  unfold word_pair.mode_allows
  cases m with
  | Independent => exact (WP.spec_ok _).mpr ⟨ReadPost.refl arena hi _, rfl⟩
  | Linked =>
    refine WP.spec_mono (same_spec arena left right hi hroom) ?_
    rintro ⟨allow, out⟩ ⟨he, hk⟩
    have hid : left.val = right.val ↔ l = r := by
      constructor
      · intro ids
        exact FinitePlan.groundPattern_injective (hl.unique (ids ▸ hr))
      · intro terms
        subst r
        exact Repr.inj hnm hi.nodesOK hl hr
    refine ⟨⟨hk.inv, hk.nodes, hk.ticks.le⟩, he.trans ?_⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [mode, Mode.accepts, decide_eq_true_eq] using hid

private theorem accepts_term_spec (dfa : RustDfa) (hv : Valid dfa) (alphabet : word_automata.Alphabet)
    (arena : store.Store) (term : store.TermId) (g : GTerm) (hnm : Function.Injective nm)
    (ha : AlphabetAt nm alphabet) (hi : Inv arena) (hg : GroundAt nm arena term g)
    (hroom : Room arena (spineReads g)) : word_pair.accepts_term dfa alphabet arena term ⦃ accepts out =>
      ReadPost arena out (spineReads g) ∧ accepts = (classify (WordAutomata.model dfa hv) g).getD false ⦄ := by
  unfold word_pair.accepts_term
  step with WordAutomataSource.classify_source_spec dfa hv alphabet arena term g hnm ha hi hg hroom
    as ⟨result, out, h⟩
  have hpost : ReadPost arena out (spineReads g) := ⟨h.inv, h.nodes, h.ticks.le⟩
  rw [h.accepted]
  cases classify (WordAutomata.model dfa hv) g with
  | none => exact (WP.spec_ok _).mpr ⟨hpost, rfl⟩
  | some isAccepted => cases isAccepted <;> exact (WP.spec_ok _).mpr ⟨hpost, rfl⟩

/-- Each endpoint word spine is read at most once. A linked query also
charges one canonical identifier equality test. -/
def containsBudget (l r : GTerm) : Nat := (1 + spineReads l) + spineReads r

theorem contains_spec (report : Native) (hv : Checked report) (arena : store.Store)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (ha : AlphabetAt nm report.alphabet) (hi : Inv arena)
    (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (containsBudget l r)) :
    word_pair.Report.contains report arena left right ⦃ accepts out =>
      ReadPost arena out (containsBudget l r) ∧ accepts = (model report hv).contains (l, r) ⦄ := by
  unfold word_pair.Report.contains
  let leftCost := spineReads l
  let rightCost := spineReads r
  have hleftBudget : 1 + leftCost ≤ containsBudget l r := Nat.le_add_right _ _
  step with mode_allows_spec report.mode arena left right l r hnm hi hl hr
    (hroom.mono (by unfold containsBudget; omega)) as ⟨allowed, current, hcurrent, he⟩
  change _ ⦃ accepts out => ReadPost arena out (containsBudget l r) ∧
    accepts = ((mode report.mode).accepts (l, r) &&
      ((classify (WordAutomata.model report.left hv.left) l).getD false &&
        (classify (WordAutomata.model report.right hv.right) r).getD false)) ⦄
  split
  · rename_i hy
    have hroomLeft : Room current leftCost := hcurrent.room (hroom.mono hleftBudget)
    step with accepts_term_spec report.left hv.left report.alphabet current left l hnm ha hcurrent.inv
      (by simpa only [GroundAt, hcurrent.nodes] using hl) hroomLeft as ⟨accepted, second, hsecond, heLeft⟩
    have hpaid := hcurrent.trans hsecond
    split
    · rename_i hyLeft
      step with accepts_term_spec report.right hv.right report.alphabet second right r hnm ha hpaid.inv
        (by simpa only [GroundAt, hpaid.nodes] using hr) (hpaid.room hroom) as ⟨result, out, hlast, heRight⟩
      refine ⟨hpaid.trans hlast, ?_⟩
      simp only [← he, ← heLeft, heRight, hy, hyLeft, Bool.true_and]
    · rename_i hn
      have hf : accepted = false := Bool.eq_false_of_not_eq_true hn
      exact (WP.spec_ok _).mpr ⟨hpaid.weaken hleftBudget, by simp only [← he, ← heLeft, hf, hy, Bool.false_and, Bool.true_and]⟩
  · rename_i hn
    have hf : allowed = false := Bool.eq_false_of_not_eq_true hn
    exact (WP.spec_ok _).mpr ⟨hcurrent.weaken (by unfold containsBudget; omega), by simp only [← he, hf, Bool.false_and]⟩

/-- The public encoded membership call tests the whole represented binary
word relation, with the source's canonical term equality. -/
theorem contains_source_spec (report : Native) (hv : Checked report) (arena : store.Store)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (ha : AlphabetAt nm report.alphabet) (hi : Inv arena)
    (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (containsBudget l r)) :
    word_pair.Report.contains report arena left right ⦃ accepts out =>
      ReadPost arena out (containsBudget l r) ∧ (accepts = true ↔ (l, r) ∈ (model report hv).den) ⦄ := by
  refine WP.spec_mono (contains_spec report hv arena left right l r hnm ha hi hl hr hroom) ?_
  rintro ⟨accepts, out⟩ ⟨hpost, he⟩
  exact ⟨hpost, he ▸ RwLog.Optimized.WordPair.Report.contains_exact _ _⟩

end RwLogVerified.WordPair
