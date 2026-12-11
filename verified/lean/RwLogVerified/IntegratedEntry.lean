import RwLogVerified.AnswerEntry
import RwLogVerified.SearchIndexedTriangle
import RwLogVerified.SearchNonlinear
import RwLogVerified.SeparatorSource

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

def separatorBudget (arena : store.Store) (q : Rel) (limits : Option separator_source.Limits) : Nat :=
  match limits with
  | none => 0
  | some _ => SeparatorSource.budget arena q

private def groundTailBudget (arena : store.Store) (P : Program) (q : Rel)
    (nonlinear : Option Usize) (separator : Option separator_source.Limits) : Nat :=
  nonlinearBudget arena P q nonlinear + separatorBudget arena q separator

def groundBudget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans) : Nat :=
  triangleBudget arena q ground.indexed_triangle +
    groundTailBudget arena P q ground.nonlinear_pairs ground.separator_path

def checkedBudget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig) : Nat :=
  groundBudget arena P q ground +
    (AnswerEntry.wordPairBudget wordPair + AnswerEntry.configuredBudget symbolic)

def budget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig) : Nat :=
  checkBudget P q + checkedBudget arena P q ground symbolic wordPair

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

private theorem GroundPost.prepend {P : Program} {q : Rel} {query : eval.Expr}
    {initial next final : eval.Unfolding} {prior later : Nat} {result : Option eval.Answers}
    (before : Prefix nm names P q query initial next prior)
    (hnodes : next.arena.nodes.val = initial.arena.nodes.val)
    (after : GroundPost nm names P q query next later result final) :
    GroundPost nm names P q query initial (prior + later) result final := by
  refine ⟨before.trans after.1, ?_⟩
  cases result with
  | none => exact after.2.trans hnodes
  | some _ => exact after.2

private theorem separatorBudget_unchanged (q : Rel) (limits : Option separator_source.Limits)
    {before after : store.Store} (hn : after.nodes.val = before.nodes.val) :
    separatorBudget after q limits = separatorBudget before q limits := by
  cases limits with
  | none => rfl
  | some _ => simp only [separatorBudget, SeparatorSource.budget, hn]

private theorem groundTailBudget_unchanged (P : Program) (q : Rel)
    (capacity : Option Usize) (limits : Option separator_source.Limits)
    {before after : store.Store} (hn : after.nodes.val = before.nodes.val) :
    groundTailBudget after P q capacity limits = groundTailBudget before P q capacity limits := by
  have he : nonlinearBudget after P q capacity = nonlinearBudget before P q capacity := by
    cases capacity with
    | none => rfl
    | some _ => exact SearchNonlinear.budget_unchanged P q hn
  simp only [groundTailBudget, he, separatorBudget_unchanged q limits hn]

/-- A path attempt reuses the checked program and its cache. The source
reader and renderer account for the only work in the term arena. -/
theorem unfolding_try_separator_plan_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (limits : separator_source.Limits)
    (hs : UnfoldingAt nm names P initial) (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (SeparatorSource.budget initial.arena q)) :
    initial.try_separator_plan query limits ⦃ result next =>
      Prefix nm names P q query initial next (SeparatorSource.budget initial.arena q) ∧
        match result with
        | .Complete answers => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q
        | .Unsupported | .CapacityLimit => next.arena.nodes.val = initial.arena.nodes.val ⦄ := by
  unfold eval.Unfolding.try_separator_plan
  step with SeparatorSource.try_path_spec hnm initial.arena P q query limits hs.arena hq hr
    as ⟨result, arena, hresult⟩
  obtain ⟨hi, he, ht, ha⟩ := hresult
  exact ⟨⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, hq.extends he, rfl, rfl, he, ht⟩, ha⟩

private def finishSeparator (initial : eval.Unfolding) (query : eval.Expr)
    (limits : Option separator_source.Limits) : Result (Option eval.Answers × eval.Unfolding) := do
  match limits with
  | none => ok (none, initial)
  | some limits =>
    let (outcome, next) ← initial.try_separator_plan query limits
    match outcome with
    | .Complete answers => ok (some answers, next)
    | .Unsupported => ok (none, next)
    | .CapacityLimit => ok (none, next)

private theorem finishSeparator_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (limits : Option separator_source.Limits) (hs : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (separatorBudget initial.arena q limits)) :
    finishSeparator initial query limits ⦃ out next =>
      GroundPost nm names P q query initial (separatorBudget initial.arena q limits) out next ⦄ := by
  cases limits with
  | none =>
    rw [finishSeparator, WP.spec_ok]
    exact ⟨⟨hs, hq, rfl, rfl, Extends.refl _, by simp [separatorBudget]⟩, rfl⟩
  | some limits =>
    unfold finishSeparator
    simp only
    step with unfolding_try_separator_plan_spec hnm initial P q query limits hs hq hr
      as ⟨result, next, hkeep, hresult⟩
    cases result <;> rw [WP.spec_ok] <;> exact ⟨hkeep, hresult⟩

private theorem try_ground_tail_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (capacity : Option Usize) (limits : Option separator_source.Limits)
    (hs : UnfoldingAt nm names P initial) (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (groundTailBudget initial.arena P q capacity limits)) :
    answer.try_ground_tail initial query capacity limits ⦃ out next =>
      GroundPost nm names P q query initial (groundTailBudget initial.arena P q capacity limits) out next ⦄ := by
  cases capacity with
  | none =>
    change finishSeparator initial query limits ⦃ _ ⦄
    simpa only [groundTailBudget, nonlinearBudget, Nat.zero_add] using
      finishSeparator_spec hnm initial P q query limits hs hq
        (by simpa only [groundTailBudget, nonlinearBudget, Nat.zero_add] using hr)
  | some limit =>
    unfold answer.try_ground_tail
    dsimp only
    let cost := nonlinearBudget initial.arena P q (some limit)
    have hall : Room initial.arena (cost + separatorBudget initial.arena q limits) := hr
    step with SearchNonlinear.unfolding_try_nonlinear_plan_spec hnm initial P q query limit hs hq
      (hall.mono (Nat.le_add_right _ _)) as ⟨result, next, hu, hd, hm, he, ht, hresult⟩
    have hkeep : Prefix nm names P q query initial next cost := ⟨hu, hq.extends he, hd, hm, he, ht⟩
    have hf (hnodes : next.arena.nodes.val = initial.arena.nodes.val) :
        finishSeparator next query limits ⦃ out final =>
          GroundPost nm names P q query initial (cost + separatorBudget initial.arena q limits) out final ⦄ := by
      have hinv := separatorBudget_unchanged q limits hnodes
      have hroom : Room next.arena (separatorBudget next.arena q limits) := by
        rw [hinv]
        simpa only [Nat.add_sub_cancel_left] using hall.next hkeep.ticks (Nat.le_add_right _ _)
      refine WP.spec_mono
        (finishSeparator_spec hnm next P q query limits hkeep.unfolding hkeep.query hroom) ?_
      rintro ⟨out, final⟩ hpost
      simpa only [hinv, WP.uncurry'_pair] using GroundPost.prepend hkeep hnodes hpost
    cases result with
    | Complete answers => exact (WP.spec_ok _).mpr ⟨hkeep.mono (Nat.le_add_right _ _), hresult⟩
    | Unsupported | CapacityLimit => exact hf hresult

private theorem try_ground_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (ground : answer.GroundPlans) (hs : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (groundBudget initial.arena P q ground)) :
    answer.try_ground initial query ground ⦃ out next =>
      GroundPost nm names P q query initial (groundBudget initial.arena P q ground) out next ⦄ := by
  rcases ground with ⟨triangle, nonlinear, separator⟩
  cases triangle with
  | none =>
    change answer.try_ground_tail initial query nonlinear separator ⦃ _ ⦄
    simpa only [groundBudget, triangleBudget, Nat.zero_add] using
      try_ground_tail_spec hnm initial P q query nonlinear separator hs hq
        (by simpa only [groundBudget, triangleBudget, Nat.zero_add] using hr)
  | some config =>
    unfold answer.try_ground
    dsimp only
    let cost := FinitePlan.triangleBudget initial.arena q
    have hall : Room initial.arena (cost + groundTailBudget initial.arena P q nonlinear separator) := hr
    step with SearchIndexedTriangle.unfolding_try_indexed_triangle_spec hnm initial P q query
      config.pair_capacity config.record_capacity hs hq (hall.mono (Nat.le_add_right _ _))
      as ⟨result, next, hu, hd, hm, he, ht, hexact⟩
    have hkeep : Prefix nm names P q query initial next cost := ⟨hu, hq.extends he, hd, hm, he, ht⟩
    have hf (hnodes : next.arena.nodes.val = initial.arena.nodes.val) :
        answer.try_ground_tail next query nonlinear separator ⦃ out final =>
          GroundPost nm names P q query initial (cost + groundTailBudget initial.arena P q nonlinear separator) out final ⦄ := by
      have hinv := groundTailBudget_unchanged P q nonlinear separator hnodes
      have hroom : Room next.arena (groundTailBudget next.arena P q nonlinear separator) := by
        rw [hinv]
        simpa only [Nat.add_sub_cancel_left] using hall.next hkeep.ticks (Nat.le_add_right _ _)
      refine WP.spec_mono
        (try_ground_tail_spec hnm next P q query nonlinear separator hkeep.unfolding hkeep.query hroom) ?_
      rintro ⟨out, final⟩ hpost
      simpa only [hinv, WP.uncurry'_pair] using GroundPost.prepend hkeep hnodes hpost
    cases result with
    | Complete answers _ _ _ _ =>
      exact (WP.spec_ok _).mpr ⟨hkeep.mono (Nat.le_add_right _ _), hexact⟩
    | Unsupported | CapacityLimit => exact hf hexact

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
  simp only [groundBudget, htriangle,
    groundTailBudget_unchanged P q ground.nonlinear_pairs ground.separator_path hnodes]

def retainsNodes (initial : eval.Unfolding) : answer.QueryStart → Prop
  | .Ground .. => True
  | other => (snapshot other).arena.nodes.val = initial.arena.nodes.val

/-- The common checked entry can follow a read-only plan on the same
validated query without repeating source validation. -/
theorem start_query_checked_spec (hnm : Function.Injective nm) (initial checked : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig) (prior : Nat)
    (hnames : Function.Injective names) (hadmit : Validation.structural P q = true)
    (hchecked : AnswerEntry.Retains nm names P q query initial checked (checkBudget P q + prior))
    (hp : WordPairSettingsAt nm wordPair)
    (hs : ∀ product, symbolic.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm symbolic.word)
    (hr : Room checked.arena (checkedBudget initial.arena P q ground symbolic wordPair)) :
    answer.start_query_checked checked query ground symbolic wordPair ⦃ result =>
      QueryStartAt nm names P q query initial (checkBudget P q +
        (prior + checkedBudget initial.arena P q ground symbolic wordPair)) result ∧ retainsNodes initial result ⦄ := by
  let groundCost := groundBudget initial.arena P q ground
  let symbolicCost := AnswerEntry.wordPairBudget wordPair + AnswerEntry.configuredBudget symbolic
  have hremaining : Room checked.arena (groundCost + symbolicCost) := hr
  unfold answer.start_query_checked
  have hcost := same_groundBudget P q ground hchecked.nodes
  have hroom : Room checked.arena (groundBudget checked.arena P q ground) := by
    rw [hcost]
    exact hremaining.mono (Nat.le_add_right _ _)
  step with try_ground_spec hnm checked P q query ground hchecked.unfolding hchecked.query hroom
    as ⟨out, next, hpost⟩
  obtain ⟨hnext, hresult⟩ := hpost
  have hnext' : Prefix nm names P q query checked next groundCost := by
    simpa only [hcost] using hnext
  have hprefix := (Prefix.of_retains hchecked).trans hnext'
  cases out with
  | some answers =>
    rw [WP.spec_ok]
    exact ⟨⟨hprefix.mono (by unfold checkedBudget; omega), ⟨fun _ => hadmit, fun _ => trivial⟩, hresult⟩, trivial⟩
  | none =>
    have hnodes : next.arena.nodes.val = initial.arena.nodes.val := hresult.trans hchecked.nodes
    have hretain : AnswerEntry.Retains nm names P q query initial next (checkBudget P q + (prior + groundCost)) :=
      ⟨hprefix.unfolding, hprefix.query, hprefix.definitions, hprefix.memo, hnodes, by
        simpa only [Nat.add_assoc] using hprefix.ticks⟩
    have hfuel : Room next.arena symbolicCost := by
      simpa only [Nat.add_sub_cancel_left] using hremaining.next hnext'.ticks (Nat.le_add_right _ _)
    step with AnswerEntry.start_word_pair_checked_spec hnm initial next P q query symbolic wordPair
      (prior + groundCost) hnames hadmit hretain hp hs hw hfuel as ⟨result, hstart⟩
    have hfinal := Prefix.of_retains hstart.retained
    have hfinal' : Prefix nm names P q query initial (AnswerEntry.snapshot result)
        (checkBudget P q + (prior + checkedBudget initial.arena P q ground symbolic wordPair)) := by
      simpa only [checkedBudget, groundCost, Nat.add_assoc] using hfinal
    cases result <;> rw [WP.spec_ok] <;>
      exact ⟨⟨hfinal', hstart.validated, hstart.status⟩, hstart.retained.nodes⟩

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
  unfold answer.start_query
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, checked, hafter, hvalid⟩
  have hchecked : AnswerEntry.Retains nm names P q query initial checked (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨(Prefix.of_retains hchecked).mono (Nat.le_add_right _ _),
      ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hremaining : Room checked.arena (checkedBudget initial.arena P q ground symbolic wordPair) := by
      simpa only [budget, Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    refine WP.spec_mono (start_query_checked_spec hnm initial checked P q query ground symbolic wordPair
      0 hd.injective (hvalid.mp rfl) (by simpa only [Nat.add_zero] using hchecked) hp hs hw hremaining) ?_
    intro result hresult
    simpa only [budget, Nat.zero_add] using hresult.1

end RwLogVerified.IntegratedEntry
