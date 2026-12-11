import RwLogVerified.SearchPlanned
import RwLogVerified.WordPlan

/-!
# Search with a checked word-plan fast path

The depth-zero word recognizer may emit an exact empty report. Every other
outcome preserves the cursor and takes the existing planned step.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Only the first step needs allowance for the word recognizer. -/
def wordPolicy (nil : Sym) (P : Program) (q : Rel) (initial : store.Store)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) : SearchPolicy P q :=
  let planned := plannedPolicy nil P q initial pairCapacity
  { planned with
    advance := fun state => search.Search.advance_word state symbols pairCapacity
    budget := fun depth => (if depth = 0 then 26 else 0) + planned.budget depth }

theorem unfolding_try_word_plan_spec (hnames : Function.Injective names)
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hsym : WordPlan.SymbolsAt nm symbols) (hroom : Room session.arena 26) :
    eval.Unfolding.try_word_plan session query symbols pairCapacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      WordPlan.Reads session.arena next.arena 26 ∧ WordPlan.Decides P q result ⦄ := by
  unfold eval.Unfolding.try_word_plan
  step with WordPlan.try_empty_spec session.arena session.definitions.deref P query q symbols pairCapacity
    hnames hs.arena hs.definitions hq hsym hroom as ⟨result, arena, hread, hexact⟩
  exact ⟨⟨hread.inv, hs.definitions.extends hread.extends, hs.memo.extends hread.extends⟩,
    hread, hexact⟩

private theorem closeBudget_congr {before after : store.Store} (h : after.nodes.val = before.nodes.val)
    (P : Program) (q : Rel) : FinitePlan.closeBudget after P q = FinitePlan.closeBudget before P q := by
  cases q <;> simp [FinitePlan.closeBudget, h]

theorem search_advance_word_eq_planned {state : search.Search} (symbols : word_plan.WordSymbols)
    (pairCapacity : Usize) (hdepth : state.depth.val ≠ 0) :
    search.Search.advance_word state symbols pairCapacity = search.Search.advance_planned state pairCapacity := by
  unfold search.Search.advance_word
  split
  · rfl
  · exfalso
    apply hdepth
    scalar_tac

/-- The native word search preserves every guarantee of planned search and
may also finish a certified empty word intersection at depth zero. -/
theorem search_advance_word_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (hs : SearchAt nm names P q state) (hsym : WordPlan.SymbolsAt nm symbols)
    (hroom : Room state.unfolding.arena
      ((wordPolicy (nm none) P q state.unfolding.arena symbols pairCapacity).budget state.depth.val)) :
    search.Search.advance_word state symbols pairCapacity ⦃
      PolicyStep nm names (wordPolicy (nm none) P q state.unfolding.arena symbols pairCapacity) state ⦄ := by
  let before := plannedPolicy (nm none) P q state.unfolding.arena pairCapacity
  let policy := wordPolicy (nm none) P q state.unfolding.arena symbols pairCapacity
  change Room state.unfolding.arena (policy.budget state.depth.val) at hroom
  change search.Search.advance_word state symbols pairCapacity ⦃ PolicyStep nm names policy state ⦄
  unfold search.Search.advance_word
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = before.budget state.depth.val := by
      simp only [policy, wordPolicy, hz, ite_false, Nat.zero_add, before]
    have hr : Room state.unfolding.arena (before.budget state.depth.val) := hbudget ▸ hroom
    exact fallback_planned_spec before policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (search_advance_planned_spec hnm hnames state pairCapacity hs hr)
  · have hz : state.depth.val = 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = 26 + before.budget state.depth.val := by
      simp only [policy, wordPolicy, hz, ite_true, before]
    have hr : Room state.unfolding.arena (26 + before.budget state.depth.val) := hbudget ▸ hroom
    step with unfolding_try_word_plan_spec hnames state.unfolding P q state.query symbols pairCapacity
      hs.unfolding hs.query hsym (hr.mono (Nat.le_add_right _ _))
      as ⟨result, session, hsession, hdefs, _, hread, hdecision⟩
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hsession, hs.query.extends hread.extends, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
    let after := plannedPolicy (nm none) P q session.arena pairCapacity
    have hsameBudget : after.budget state.depth.val = before.budget state.depth.val := by
      simp only [after, before, plannedPolicy, closeBudget_congr hread.nodes]
    have hrAfter : Room session.arena (after.budget state.depth.val) := by
      rw [hsameBudget]
      exact hread.room hr
    have hf := fallback_planned_spec after policy state session 26 rfl rfl hread.ticks
      (by rw [hbudget, hsameBudget])
      (search_advance_planned_spec hnm hnames {state with unfolding := session} pairCapacity hs' hrAfter)
    cases result with
    | Unsupported | CapacityLimit => exact hf
    | DecidedEmpty empty =>
      cases empty
      · exact hf
      · have hEmpty : P.pairs q = ∅ := hdecision.mp rfl
        have hanswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
          rw [hEmpty, AnswersAt.nil.pairs_eq]
          simp [Answer.pairs]
        refine finish_planned_spec policy state session .Nil hs hsession hdefs hread.extends ?_ hanswers
        have ht := hread.ticks
        rw [hbudget]
        omega

/-- Empty prefixes do no work. Nonempty prefixes reserve one word scan
plus the existing planned-search budget. -/
def wordSearchBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store) : Nat → Nat
  | 0 => 0
  | fuel + 1 => 26 + plannedSearchBudget nil P q arena (fuel + 1)

/-- Execute a word-planned prefix from an initialized cursor. A
continuation after the first step has positive depth and skips both plans. -/
def runWordSearch (nil : Sym) (P : Program) (q : Rel) (state : search.Search)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (fuel : Nat) :
    Result (List SearchStep) := do
  match fuel with
  | 0 => ok []
  | fuel + 1 => do
    let event ← state.advance_word symbols pairCapacity
    match event.next with
    | none => ok [event]
    | some next => do
      let tail ← runPolicy (pinnedPolicy nil P q) next fuel
      ok (event :: tail)

theorem runWordSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (fuel : Nat)
    (hstate : SearchAt nm names P q state) (hzero : state.depth.val = 0)
    (hsym : WordPlan.SymbolsAt nm symbols) (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room state.unfolding.arena (wordSearchBudget (nm none) P q state.unfolding.arena fuel)) :
    runWordSearch (nm none) P q state symbols pairCapacity fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  unfold runWordSearch
  cases fuel with
  | zero =>
    rw [WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [searchPairs]
    · simp
    · intro k hk; omega
    · intro k hk; omega
  | succ fuel =>
    let pinned := pinnedPolicy (nm none) P q
    let policy := wordPolicy (nm none) P q state.unfolding.arena symbols pairCapacity
    have hbudget : policy.budget state.depth.val =
        26 + (FinitePlan.closeBudget state.unfolding.arena P q + pinned.budget 0) := by
      simp only [policy, wordPolicy, plannedPolicy, hzero, ite_true, pinned]
    have hsum : Room state.unfolding.arena (policy.budget state.depth.val + pinned.prefixBudget 1 fuel) := by
      rw [hbudget]
      simpa only [wordSearchBudget, plannedSearchBudget, pinnedSearchBudget, SearchPolicy.prefixBudget,
        Nat.zero_add, Nat.add_assoc, pinned] using hroom
    step with search_advance_word_spec hnm hnames state symbols pairCapacity hstate hsym
      (hsum.mono (Nat.le_add_right _ _)) as ⟨event, hstep⟩
    cases hnext : event.next with
    | none =>
      rw [WP.spec_ok]
      have hdone : event.isComplete := by
        by_contra hopen
        have hmax := hstep.exhausted_depth hnext hopen
        have hpos : 0 < Usize.max := by scalar_tac
        omega
      have hsingle : searchPairs nm P [event] = event.pairs nm P := by
        rw [searchPairs_cons]
        simp [searchPairs]
      refine ⟨hsingle ▸ hstep.sound, ?_, ?_, fun _ _ _ => ⟨event, by simp, hdone⟩⟩
      · intro e hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hstep.exact_report hc
      · intro k _
        rw [hsingle, hstep.exact_report hdone]
        exact pinned.pairs_sound _
    | some next =>
      obtain ⟨hn, hsucc, hticks⟩ := hstep.next_state hnext
      have hnextDepth : next.depth.val = 1 := by omega
      change next.unfolding.arena.ticks.val ≤
        state.unfolding.arena.ticks.val + policy.budget state.depth.val at hticks
      have hr : Room next.unfolding.arena (pinned.prefixBudget next.depth.val fuel) := by
        rw [hnextDepth]
        simpa only [Nat.add_sub_cancel_left] using hsum.next hticks (Nat.le_add_right _ _)
      step with runPolicy_spec pinned (search_advance_pinned_spec hnm hnames)
        next fuel hn (by omega) hr as ⟨tail, htail⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [searchPairs_cons]
        exact Set.union_subset hstep.sound htail.sound
      · intro e hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hstep.exact_report hc
        · exact htail.final_exact _ hm hc
      · intro k hk
        rw [searchPairs_cons]
        cases k with
        | zero =>
          have hcovered : pinned.pairs state.depth.val ⊆ event.pairs nm P := hstep.covered
          rw [hzero] at hcovered
          exact hcovered.trans Set.subset_union_left
        | succ k =>
          have ht := htail.covers k (Nat.lt_of_succ_lt_succ hk)
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          rw [heq] at ht
          exact ht.trans Set.subset_union_right
      · intro k hk hc
        cases k with
        | zero =>
          have hdone : pinned.closes state.depth.val := by rwa [hzero]
          exact ⟨event, List.mem_cons_self, hstep.completes hdone⟩
        | succ k =>
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          obtain ⟨e, hm, he⟩ := htail.completes k (Nat.lt_of_succ_lt_succ hk) (heq.symm ▸ hc)
          exact ⟨e, List.mem_cons_of_mem _ hm, he⟩

/-- Start a fresh word-planned search without rechecking represented input. -/
def startWordSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (fuel : Nat) : Result (List SearchStep) := do
  let state ← search.Search.new session query
  runWordSearch nil P q state symbols pairCapacity fuel

theorem startWordSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (fuel : Nat)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hsym : WordPlan.SymbolsAt nm symbols) (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room session.arena (wordSearchBudget (nm none) P q session.arena fuel)) :
    startWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃
      PinnedPrefixCorrect nm P q fuel ⦄ := by
  rw [startWordSearch]
  step with search_new_spec hnames session P q query hs hq as ⟨state, hstate, hunfolding, _, hzero⟩
  exact runWordSearch_spec hnm hnames state symbols pairCapacity fuel hstate hzero hsym hdepth
    (by rwa [hunfolding])

/-- Every finite completion witness of the pinned reference remains a
completion witness for the word-planned prefix within the stated resources. -/
theorem startWordSearch_preserves_reference_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (symbols : word_plan.WordSymbols)
    (pairCapacity : Usize) (hs : UnfoldingAt nm names P session)
    (hq : ExprAt nm names session.arena query q) (hsym : WordPlan.SymbolsAt nm symbols)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (wordSearchBudget (nm none) P q session.arena fuel) →
      startWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ SearchCompleted ⦄ := by
  obtain ⟨depth, hc⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono
    (startWordSearch_spec hnm hnames session query symbols pairCapacity (depth + 1) hs hq hsym hdepth hroom) ?_⟩
  intro events hp
  exact hp.completes depth (Nat.lt_succ_self _) (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hc)

end RwLogVerified
