import RwLogVerified.AnswerEntry
import RwLogVerified.SearchIndexedTriangle
import RwLogVerified.SearchNonlinear

/-!
# One checked entry for ground and symbolic source plans

Ground reports and symbolic families publish exactly the source query.
The ordinary optimized cursor receives the same immutable query whenever
all enabled report plans decline.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.IntegratedEntry

open SourceValidation (DenseProgramAt checkBudget)
open AnswerEntry (CompleteAt WordPairSettingsAt WordSettingsAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def snapshot : answer.QueryStart → eval.Unfolding
  | .Ground _ session | .Invalid session => session
  | .Symbolic complete => complete.unfolding
  | .Pending cursor => cursor.unfolding

def accepted : answer.QueryStart → Prop
  | .Invalid _ => False
  | _ => True

def emitted (nm : Option Nat → Sym) (P : Program) : answer.QueryStart → PRel
  | .Ground answers session => rustAnswerPairs nm session.arena P.sorts.interp answers
  | .Symbolic complete => AnswerEntry.FamilyDen nm complete.family
  | _ => ∅

def triangleBudget (arena : store.Store) (q : Rel) (config : Option answer.TriangleConfig) : Nat :=
  match config with
  | none => 0
  | some _ => FinitePlan.triangleBudget arena q

def nonlinearBudget (arena : store.Store) (P : Program) (q : Rel) (capacity : Option Usize) : Nat :=
  match capacity with
  | none => 0
  | some _ => NonlinearClosure.closeBudget arena P q

def groundBudget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans) : Nat :=
  triangleBudget arena q ground.indexed_triangle + nonlinearBudget arena P q ground.nonlinear_pairs

def budget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig) : Nat :=
  checkBudget P q + (groundBudget arena P q ground +
    (AnswerEntry.wordPairBudget wordPair + AnswerEntry.configuredBudget symbolic))

structure Prefix (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial next : eval.Unfolding) (cost : Nat) : Prop where
  unfolding : UnfoldingAt nm names P next
  query : ExprAt nm names next.arena query q
  definitions : next.definitions = initial.definitions
  memo : next.memo = initial.memo
  arenaExtends : Extends initial.arena next.arena
  ticks : next.arena.ticks.val ≤ initial.arena.ticks.val + cost

theorem Prefix.trans {P : Program} {q : Rel} {query : eval.Expr}
    {a b c : eval.Unfolding} {n m : Nat}
    (before : Prefix nm names P q query a b n)
    (after : Prefix nm names P q query b c m) : Prefix nm names P q query a c (n + m) :=
  ⟨after.unfolding, after.query, after.definitions.trans before.definitions, after.memo.trans before.memo,
    before.arenaExtends.trans after.arenaExtends, by have := before.ticks; have := after.ticks; omega⟩

theorem Prefix.mono {P : Program} {q : Rel} {query : eval.Expr}
    {before after : eval.Unfolding} {n m : Nat}
    (h : Prefix nm names P q query before after n) (cost : n ≤ m) :
    Prefix nm names P q query before after m :=
  ⟨h.unfolding, h.query, h.definitions, h.memo, h.arenaExtends, by have := h.ticks; omega⟩

theorem Prefix.of_retains {P : Program} {q : Rel} {query : eval.Expr}
    {before after : eval.Unfolding} {cost : Nat}
    (h : AnswerEntry.Retains nm names P q query before after cost) :
    Prefix nm names P q query before after cost :=
  ⟨h.unfolding, h.query, h.definitions, h.memo, Extends.of_eq h.nodes, h.ticks⟩

def StatusAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (q : Rel) (query : eval.Expr) : answer.QueryStart → Prop
  | .Ground answers session => rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q
  | .Symbolic complete => CompleteAt nm names P q complete
  | .Pending cursor => SearchAt nm names P q cursor ∧ cursor.query = query ∧ cursor.depth.val = 0
  | .Invalid _ => True

structure QueryStartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial : eval.Unfolding) (cost : Nat) (result : answer.QueryStart) : Prop where
  retained : Prefix nm names P q query initial (snapshot result) cost
  validated : accepted result ↔ Validation.structural P q = true
  status : StatusAt nm names P q query result

theorem QueryStartAt.ground_exact {P : Program} {q : Rel} {query : eval.Expr} {initial : eval.Unfolding}
    {cost : Nat} {answers : eval.Answers} {session : eval.Unfolding}
    (h : QueryStartAt nm names P q query initial cost (.Ground answers session)) :
    emitted nm P (.Ground answers session) = P.pairs q := h.status

theorem QueryStartAt.symbolic_exact {P : Program} {q : Rel} {query : eval.Expr} {initial : eval.Unfolding}
    {cost : Nat} {complete : answer.Complete}
    (h : QueryStartAt nm names P q query initial cost (.Symbolic complete)) :
    emitted nm P (.Symbolic complete) = P.pairs q := h.status.family.exact

private def GroundPost (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial : eval.Unfolding) (cost : Nat)
    (out : Option eval.Answers) (next : eval.Unfolding) : Prop :=
  Prefix nm names P q query initial next cost ∧
    match out with
    | none => next.arena.nodes.val = initial.arena.nodes.val
    | some answers => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q

private def finishNonlinear (initial : eval.Unfolding) (query : eval.Expr) (capacity : Option Usize) :
    Result (Option eval.Answers × eval.Unfolding) := do
  match capacity with
  | none => ok (none, initial)
  | some capacity =>
    let (outcome, next) ← initial.try_nonlinear_plan query capacity
    match outcome with
    | .Complete answers => ok (some answers, next)
    | .Unsupported => ok (none, next)
    | .CapacityLimit => ok (none, next)

private theorem finishNonlinear_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (capacity : Option Usize) (hs : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (nonlinearBudget initial.arena P q capacity)) :
    finishNonlinear initial query capacity ⦃ out next =>
      GroundPost nm names P q query initial (nonlinearBudget initial.arena P q capacity) out next ⦄ := by
  cases capacity with
  | none =>
    rw [finishNonlinear, WP.spec_ok]
    exact ⟨⟨hs, hq, rfl, rfl, Extends.refl _, by simp [nonlinearBudget]⟩, rfl⟩
  | some limit =>
    unfold finishNonlinear
    simp only
    step with SearchNonlinear.unfolding_try_nonlinear_plan_spec hnm initial P q query limit hs hq hr
      as ⟨result, next, hu, hd, hm, he, ht, hresult⟩
    have hkeep : Prefix nm names P q query initial next (nonlinearBudget initial.arena P q (some limit)) :=
      ⟨hu, hq.extends he, hd, hm, he, ht⟩
    cases result <;> rw [WP.spec_ok]
    · exact ⟨hkeep, hresult⟩
    · exact ⟨hkeep, hresult⟩
    · exact ⟨hkeep, hresult⟩

private theorem finish_after_triangle_spec (hnm : Function.Injective nm)
    (initial next : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (capacity : Option Usize) (prior : Nat) (hkeep : Prefix nm names P q query initial next prior)
    (hnodes : next.arena.nodes.val = initial.arena.nodes.val)
    (hr : Room initial.arena (prior + nonlinearBudget initial.arena P q capacity)) :
    finishNonlinear next query capacity ⦃ out final =>
      GroundPost nm names P q query initial (prior + nonlinearBudget initial.arena P q capacity) out final ⦄ := by
  have hinv : nonlinearBudget next.arena P q capacity = nonlinearBudget initial.arena P q capacity := by
    cases capacity with
    | none => rfl
    | some _ => exact SearchNonlinear.budget_unchanged P q hnodes
  have hroom : Room next.arena (nonlinearBudget next.arena P q capacity) := by
    rw [hinv]
    simpa only [Nat.add_sub_cancel_left] using hr.next hkeep.ticks (Nat.le_add_right _ _)
  refine WP.spec_mono
    (finishNonlinear_spec hnm next P q query capacity hkeep.unfolding hkeep.query hroom) ?_
  rintro ⟨out, final⟩ ⟨hnext, hexact⟩
  refine ⟨by simpa only [hinv] using hkeep.trans hnext, ?_⟩
  cases out with
  | none => exact hexact.trans hnodes
  | some _ => exact hexact

private theorem try_ground_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (ground : answer.GroundPlans) (hs : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (groundBudget initial.arena P q ground)) :
    answer.try_ground initial query ground ⦃ out next =>
      GroundPost nm names P q query initial (groundBudget initial.arena P q ground) out next ⦄ := by
  rcases ground with ⟨triangle, nonlinear⟩
  cases triangle with
  | none =>
    change finishNonlinear initial query nonlinear ⦃ _ ⦄
    simpa only [groundBudget, triangleBudget, Nat.zero_add] using
      finishNonlinear_spec hnm initial P q query nonlinear hs hq
        (by simpa only [groundBudget, triangleBudget, Nat.zero_add] using hr)
  | some config =>
    unfold answer.try_ground
    dsimp only
    have hall : Room initial.arena (FinitePlan.triangleBudget initial.arena q +
        nonlinearBudget initial.arena P q nonlinear) := hr
    step with SearchIndexedTriangle.unfolding_try_indexed_triangle_spec hnm initial P q query
      config.pair_capacity config.record_capacity hs hq (hall.mono (Nat.le_add_right _ _))
      as ⟨result, next, hu, hd, hm, he, ht, hexact⟩
    have hkeep : Prefix nm names P q query initial next (FinitePlan.triangleBudget initial.arena q) :=
      ⟨hu, hq.extends he, hd, hm, he, ht⟩
    cases result with
    | Complete answers _ _ _ _ =>
      rw [WP.spec_ok]
      exact ⟨hkeep.mono (Nat.le_add_right _ _), hexact⟩
    | Unsupported | CapacityLimit =>
      change finishNonlinear next query nonlinear ⦃ _ ⦄
      exact finish_after_triangle_spec hnm initial next P q query nonlinear _ hkeep hexact hall

private theorem same_groundBudget (P : Program) (q : Rel) (ground : answer.GroundPlans)
    {before after : store.Store} (hnodes : after.nodes.val = before.nodes.val) :
    groundBudget after P q ground = groundBudget before P q ground := by
  have htriangle : triangleBudget after q ground.indexed_triangle =
      triangleBudget before q ground.indexed_triangle := by
    cases hconfig : ground.indexed_triangle with
    | none => rfl
    | some _ =>
      simp only [triangleBudget]
      cases q <;> try rfl
      case and left right => cases left <;> simp [FinitePlan.triangleBudget, hnodes]
  have hnonlinear : nonlinearBudget after P q ground.nonlinear_pairs =
      nonlinearBudget before P q ground.nonlinear_pairs := by
    cases hconfig : ground.nonlinear_pairs with
    | none => rfl
    | some _ => exact SearchNonlinear.budget_unchanged P q hnodes
  simp only [groundBudget, htriangle, hnonlinear]

/-- Exact publication, one source validation, and a retained optimized
cursor when the selected complete plans decline. -/
theorem start_query_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q)
    (hp : WordPairSettingsAt nm wordPair)
    (hs : ∀ product, symbolic.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm symbolic.word)
    (hr : Room initial.arena (budget initial.arena P q ground symbolic wordPair)) :
    answer.start_query initial query ground symbolic wordPair ⦃ result =>
      QueryStartAt nm names P q query initial (budget initial.arena P q ground symbolic wordPair) result ⦄ := by
  let groundCost := groundBudget initial.arena P q ground
  let symbolicCost := AnswerEntry.wordPairBudget wordPair + AnswerEntry.configuredBudget symbolic
  have hall : Room initial.arena (checkBudget P q + (groundCost + symbolicCost)) := hr
  unfold answer.start_query
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hall.mono (Nat.le_add_right _ _))
    as ⟨valid, checked, hafter, hvalid⟩
  have hchecked : Prefix nm names P q query initial checked (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, Extends.of_eq hafter.nodes, hafter.ticks⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hchecked.mono (Nat.le_add_right _ _), ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hadmit := hvalid.mp rfl
    have hcost := same_groundBudget P q ground hafter.nodes
    have hremaining : Room checked.arena (groundCost + symbolicCost) := by
      simpa only [Nat.add_sub_cancel_left] using hall.next hafter.ticks (Nat.le_add_right _ _)
    have hroom : Room checked.arena (groundBudget checked.arena P q ground) := by
      rw [hcost]
      exact hremaining.mono (Nat.le_add_right _ _)
    step with try_ground_spec hnm checked P q query ground hafter.unfolding hafter.query hroom
      as ⟨out, next, hpost⟩
    obtain ⟨hnext, hresult⟩ := hpost
    have hnext' : Prefix nm names P q query checked next groundCost := by
      simpa only [hcost] using hnext
    have hprefix := hchecked.trans hnext'
    cases out with
    | some answers =>
      rw [WP.spec_ok]
      exact ⟨hprefix.mono (by unfold budget; omega), ⟨fun _ => hadmit, fun _ => trivial⟩, hresult⟩
    | none =>
      have hnodes : next.arena.nodes.val = initial.arena.nodes.val := hresult.trans hafter.nodes
      have hretain : AnswerEntry.Retains nm names P q query initial next (checkBudget P q + groundCost) :=
        ⟨hprefix.unfolding, hprefix.query, hprefix.definitions, hprefix.memo, hnodes, hprefix.ticks⟩
      have hfuel : Room next.arena symbolicCost := by
        simpa only [Nat.add_sub_cancel_left] using hremaining.next hnext'.ticks (Nat.le_add_right _ _)
      step with AnswerEntry.start_word_pair_checked_spec hnm initial next P q query symbolic wordPair
        groundCost hd.injective hadmit hretain hp hs hw hfuel as ⟨result, hstart⟩
      cases result <;> rw [WP.spec_ok] <;>
        exact ⟨Prefix.of_retains hstart.retained, hstart.validated, hstart.status⟩

end RwLogVerified.IntegratedEntry
