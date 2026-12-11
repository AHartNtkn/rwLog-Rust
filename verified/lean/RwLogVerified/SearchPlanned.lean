import RwLogVerified.FinitePlan
import RwLogVerified.SearchPinned

/-!
# Search with finite closure at the initial depth

The finite planner can give an exact final report immediately. A declined
plan retains the source query and session and takes the pinned step.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The planned policy covers the same source rounds as the pinned policy.
Only its depth-zero step needs the additional finite planning allowance. -/
def plannedPolicy (nil : Sym) (P : Program) (q : Rel) (initial : store.Store)
    (pairCapacity : Usize) : SearchPolicy P q :=
  let pinned := pinnedPolicy nil P q
  { pinned with
    advance := fun state => search.Search.advance_planned state pairCapacity
    budget := fun depth => (if depth = 0 then FinitePlan.closeBudget initial P q else 0) +
      pinned.budget depth }

/-- A finite planning attempt retains the definition table, cached answers,
and their existing term handles, including when it declines the demand. -/
theorem unfolding_try_finite_plan_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (e : eval.Expr) (pairCapacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (FinitePlan.closeBudget session.arena P q)) :
    eval.Unfolding.try_finite_plan session e pairCapacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + FinitePlan.closeBudget session.arena P q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => True ⦄ := by
  rw [eval.Unfolding.try_finite_plan]
  step with FinitePlan.try_close_spec hnm session.arena session.definitions.deref P q e pairCapacity
    hs.arena hs.definitions hq hroom as ⟨result, arena, hi, he, ht, ha⟩
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ht, ha⟩

private theorem finish_planned_spec {P : Program} {q : Rel} (policy : SearchPolicy P q)
    (state : search.Search) (session : eval.Unfolding) (answers : eval.Answers)
    (hs : SearchAt nm names P q state) (hnext : UnfoldingAt nm names P session)
    (hd : session.definitions = state.unfolding.definitions)
    (he : Extends state.unfolding.arena session.arena)
    (ht : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val)
    (hanswers : rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q) :
    search.finish_round session state.query state.depth state.flags answers true
      ⦃ PolicyStep nm names policy state ⦄ := by
  refine WP.spec_mono (finish_round_transition_spec state session answers true hs hnext hd he) ?_
  rintro event ⟨_, hu, ha, hc, hstatus⟩
  have hfull : event.pairs nm P = P.pairs q := by
    simpa only [SearchStep.pairs, hu, ha] using hanswers
  exact ⟨hfull.le, hfull.symm ▸ policy.pairs_sound _, fun _ => hfull,
    fun _ => hc.mpr rfl, hu.symm ▸ ht, hstatus⟩

private theorem fallback_planned_spec {P : Program} {q : Rel} (base policy : SearchPolicy P q)
    (state : search.Search) (session : eval.Unfolding) (spent : Nat)
    (hpairs : policy.pairs = base.pairs) (hcloses : policy.closes = base.closes)
    (ht : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + spent)
    (hbudget : spent + base.budget state.depth.val ≤ policy.budget state.depth.val)
    (hbase : base.advance {state with unfolding := session}
      ⦃ PolicyStep nm names base {state with unfolding := session} ⦄) :
    base.advance {state with unfolding := session} ⦃ PolicyStep nm names policy state ⦄ := by
  refine WP.spec_mono hbase ?_
  intro event h
  refine ⟨h.sound, ?_, h.exact_report, ?_, ?_, ?_⟩
  · rw [hpairs]
    exact h.covered
  · rw [hcloses]
    exact h.completes
  · have hcost := h.ticks
    change event.unfolding.arena.ticks.val ≤ session.arena.ticks.val + base.budget state.depth.val at hcost
    omega
  · cases event <;> exact h.status

/-- At positive depths the Rust cursor always uses the pinned continuation. -/
theorem advance_planned_eq_pinned {state : search.Search} (pairCapacity : Usize)
    (hdepth : state.depth.val ≠ 0) :
    search.Search.advance_planned state pairCapacity = search.Search.advance_pinned state := by
  rw [search.Search.advance_planned]
  split
  · rfl
  · exfalso
    apply hdepth
    scalar_tac

/-- The one optional finite attempt preserves the pinned observation contract
and charges its work to the arena at the initial step. -/
theorem search_advance_planned_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (pairCapacity : Usize)
    (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena
      ((plannedPolicy (nm none) P q state.unfolding.arena pairCapacity).budget state.depth.val)) :
    search.Search.advance_planned state pairCapacity ⦃
      PolicyStep nm names (plannedPolicy (nm none) P q state.unfolding.arena pairCapacity) state ⦄ := by
  let pinned := pinnedPolicy (nm none) P q
  let policy := plannedPolicy (nm none) P q state.unfolding.arena pairCapacity
  change Room state.unfolding.arena (policy.budget state.depth.val) at hroom
  change search.Search.advance_planned state pairCapacity ⦃ PolicyStep nm names policy state ⦄
  rw [search.Search.advance_planned]
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = pinned.budget state.depth.val := by
      simp only [policy, plannedPolicy, hz, ite_false, Nat.zero_add, pinned]
    have hr : Room state.unfolding.arena (pinned.budget state.depth.val) := hbudget ▸ hroom
    exact fallback_planned_spec pinned policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (search_advance_pinned_spec hnm hnames state hs hr)
  · have hz : state.depth.val = 0 := by scalar_tac
    let cost := FinitePlan.closeBudget state.unfolding.arena P q
    have hbudget : policy.budget state.depth.val = cost + pinned.budget state.depth.val := by
      simp only [policy, plannedPolicy, hz, ite_true, cost, pinned]
    have hroomSum : Room state.unfolding.arena (cost + pinned.budget state.depth.val) := hbudget ▸ hroom
    step with unfolding_try_finite_plan_spec hnm state.unfolding P q state.query pairCapacity hs.unfolding
      hs.query (hroomSum.mono (Nat.le_add_right _ _)) as ⟨result, session, hsession, hdefs, _, he, ht, ha⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at ht
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hsession, hs.query.extends he, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
    have hr : Room session.arena (pinned.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using hroomSum.next ht (Nat.le_add_right _ _)
    have hf := fallback_planned_spec pinned policy state session cost rfl rfl ht hbudget.ge
      (search_advance_pinned_spec hnm hnames {state with unfolding := session} hs' hr)
    cases result with
    | Complete answers =>
      refine finish_planned_spec policy state session answers hs hsession hdefs he ?_ ha
      rw [hbudget]
      exact ht.trans (Nat.add_le_add_left (Nat.le_add_right cost _) _)
    | Unsupported | CapacityLimit => exact hf

/-- A nonempty prefix reserves finite planning work once, at depth zero. -/
def plannedSearchBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store) : Nat → Nat
  | 0 => 0
  | fuel + 1 => FinitePlan.closeBudget arena P q + pinnedSearchBudget nil P q (fuel + 1)

/-- Take a prefix from a fresh planned cursor. Every resumption has positive
source depth and uses the pinned continuation. -/
def startPlannedSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (pairCapacity : Usize) (fuel : Nat) : Result (List SearchStep) := do
  let state ← search.Search.new session query
  match fuel with
  | 0 => ok []
  | fuel + 1 => do
    let event ← state.advance_planned pairCapacity
    match event.next with
    | none => ok [event]
    | some next => do
      let tail ← runPolicy (pinnedPolicy nil P q) next fuel
      ok (event :: tail)

/-- The planned prefix retains the pinned prefix contract for emitted pairs,
final answers, and preservation of reference completion. -/
theorem startPlannedSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr) (pairCapacity : Usize) (fuel : Nat)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room session.arena (plannedSearchBudget (nm none) P q session.arena fuel)) :
    startPlannedSearch (nm none) P q session query pairCapacity fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  rw [startPlannedSearch]
  step with search_new_spec hnames session P q query hs hq as ⟨state, hstate, hunfolding, _, hzero⟩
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
    let policy := plannedPolicy (nm none) P q state.unfolding.arena pairCapacity
    have hbudget : policy.budget state.depth.val = FinitePlan.closeBudget session.arena P q + pinned.budget 0 := by
      simp only [policy, plannedPolicy, hzero, ite_true, hunfolding, pinned]
    have hsum : Room state.unfolding.arena (policy.budget state.depth.val + pinned.prefixBudget 1 fuel) := by
      rw [hunfolding, hbudget]
      simpa only [plannedSearchBudget, pinnedSearchBudget, SearchPolicy.prefixBudget, Nat.zero_add,
        Nat.add_assoc, pinned] using hroom
    step with search_advance_planned_spec hnm hnames state pairCapacity hstate
      (hsum.mono (Nat.le_add_right _ _)) as ⟨event, hstep⟩
    cases hnext : event.next with
    | none =>
      rw [WP.spec_ok]
      have hd : event.isComplete := by
        by_contra hopen
        have hmax := hstep.exhausted_depth hnext hopen
        have hpos : 0 < Usize.max := by scalar_tac
        omega
      have hsingle : searchPairs nm P [event] = event.pairs nm P := by
        rw [searchPairs_cons]
        simp [searchPairs]
      refine ⟨hsingle ▸ hstep.sound, ?_, ?_, fun _ _ _ => ⟨event, by simp, hd⟩⟩
      · intro e hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hstep.exact_report hc
      · intro k _
        rw [hsingle, hstep.exact_report hd]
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

/-- Any finite completion of the pinned reference is also a completion
witness for the planned prefix within the stated representable resources. -/
theorem startPlannedSearch_preserves_reference_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (pairCapacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (plannedSearchBudget (nm none) P q session.arena fuel) →
      startPlannedSearch (nm none) P q session query pairCapacity fuel ⦃ SearchCompleted ⦄ := by
  obtain ⟨depth, hc⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono
    (startPlannedSearch_spec hnm hnames session query pairCapacity (depth + 1) hs hq hdepth hroom) ?_⟩
  intro events hp
  exact hp.completes depth (Nat.lt_succ_self _) (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hc)

end RwLogVerified
