import RwLogVerified.ProductiveSourceDense
import RwLogVerified.IntegratedEntry
import RwLogVerified.SearchPinned

/-! Exact admission, service, and fallback for the opt-in productive query. -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.ProductiveEntry

open ProductiveSource (CapturedAt Description Observes declared)
open SourceValidation (DenseProgramAt checkBudget)
open AnswerEntry (Retains WordPairSettingsAt WordSettingsAt)
open IntegratedEntry (QueryStartAt checkedBudget retainsNodes)

variable {nm : Option Nat → Sym} {names : Nat → Name} {P : Program} {q : Rel}

def snapshot (cursor : eval.productive.Cursor) : eval.Unfolding :=
  ⟨cursor.definitions, cursor.captured.arena, cursor.memo⟩

structure CursorAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (q : Rel) (query : eval.Expr) (cursor : eval.productive.Cursor) : Prop where
  unfolding : UnfoldingAt nm names P (snapshot cursor)
  queryAt : ExprAt nm names cursor.captured.arena query q
  pinned : cursor.query = query
  room : Room cursor.captured.arena 1
  source : ∃ description : Description (declared P),
    CapturedAt nm P (declared P) q description cursor.captured ∧
    ∀ key, key ∈ cursor.captured.keys.val.map description.keys ↔
      Relation.ReflTransGen (DemandScc.Edge (DemandUnion.callEdges P (declared P))) description.graph.root key

theorem keys_spec (cursor : eval.productive.Cursor) :
    cursor.keys ⦃ out => out = cursor.captured.keys.deref ⦄ := by
  rw [eval.productive.Cursor.keys, productive_source.Captured.impl.keys, WP.spec_ok]

theorem body_nodes_spec (cursor : eval.productive.Cursor) :
    cursor.body_nodes ⦃ out => out = cursor.captured.inspected ⦄ := by
  rw [eval.productive.Cursor.body_nodes, productive_source.Captured.body_nodes, WP.spec_ok]

def RefusalAt (P : Program) (limits : productive_source.Limits) : eval.productive.Refusal → Prop
  | .CapacityLimit => ∃ pairs, ¬ ProductiveDemand.Capacity (declared P).length pairs
      limits.definitions.val limits.pairs.val
  | .Unsupported | .WorkLimit => True

def AdmissionAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (q : Rel) (query : eval.Expr) (before : eval.Unfolding) (limits : productive_source.Limits) :
    eval.productive.Admission → Prop
  | .Ready cursor =>
    CursorAt nm names P q query cursor ∧
      Retains nm names P q query before (snapshot cursor) (ProductiveSource.prepareBudget before.arena limits) ∧
      cursor.captured.inspected.val ≤ limits.body_nodes.val
  | .Declined reason next raw =>
    raw = query ∧ RefusalAt P limits reason ∧
      Retains nm names P q query before next (ProductiveSource.prepareBudget before.arena limits)

private theorem rebuilt_unfolding {before : eval.Unfolding} {arena : store.Store}
    (h : UnfoldingAt nm names P before) (hi : Inv arena) (he : Extends before.arena arena) :
    UnfoldingAt nm names P { before with arena := arena } :=
  ⟨hi, h.definitions.extends he, h.memo.extends he⟩

private theorem rebuild_retains {before : eval.Unfolding} {arena : store.Store}
    {query : eval.Expr} {cost : Nat} (h : UnfoldingAt nm names P before)
    (hq : ExprAt nm names before.arena query q) (hi : Inv arena)
    (hn : arena.nodes.val = before.arena.nodes.val) (ht : arena.ticks.val ≤ before.arena.ticks.val + cost) :
    Retains nm names P q query before { before with arena := arena } cost :=
  ⟨rebuilt_unfolding h hi (Extends.of_eq hn), hq.extends (Extends.of_eq hn), rfl, rfl, hn, ht⟩

theorem admit_spec (hnm : Function.Injective nm) (before : eval.Unfolding) (query : eval.Expr)
    (limits : productive_source.Limits) (hs : UnfoldingAt nm names P before)
    (hd : DenseProgramAt nm names before.arena before.definitions.deref P)
    (hq : ExprAt nm names before.arena query q) (hv : Validation.structural P q = true)
    (hr : Room before.arena (ProductiveSource.prepareBudget before.arena limits + 1)) :
    eval.productive.admit before query limits ⦃ AdmissionAt nm names P q query before limits ⦄ := by
  unfold eval.productive.admit
  step with ProductiveSource.prepare_bounded_spec before.arena before.definitions.deref query limits
    hnm hd.nodup_names (ProductiveSource.dense_declared_length hd) hs.arena
    (ProductiveSource.dense_readProgramAt hd hv) (ProductiveSource.dense_queryAt hd hv hq) hr
    as ⟨prepared, hp⟩
  cases prepared with
  | Ready source =>
    obtain ⟨description, hsAt, inspected, _, _, _, nodes, ticks, hroom, reachable⟩ := hp.outcome
    have hkeep := rebuild_retains hs hq hsAt.arena nodes ticks
    apply (WP.spec_ok _).2
    exact ⟨⟨hkeep.unfolding, hkeep.query, rfl, hroom, ⟨description, hsAt, reachable⟩⟩, hkeep, inspected⟩
  | Unsupported arena | WorkLimit arena =>
    obtain ⟨hi, nodes, ticks⟩ := hp.outcome
    unfold eval.productive.decline
    apply (WP.spec_ok _).2
    exact ⟨rfl, trivial, rebuild_retains hs hq hi nodes ticks⟩
  | CapacityLimit arena =>
    obtain ⟨hi, nodes, ticks, cap⟩ := hp.outcome
    unfold eval.productive.decline
    apply (WP.spec_ok _).2
    exact ⟨rfl, cap, rebuild_retains hs hq hi nodes ticks⟩

def Services (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (before : eval.productive.Cursor) (limit : Nat)
    (out : eval.productive.Observation) : Prop :=
  out.edge_visits.val ≤ limit ∧
  (∃ description : Description (declared P), ∃ progress : productive_demand.Progress,
    ProductiveDemand.ProgressAt description.definitions before.captured.pairs.val.length
      description.edges description.seeds limit before.captured.table progress ∧
      out.edge_visits = progress.edge_visits ∧ out.facts_processed = progress.facts_processed) ∧
  match out.step with
  | .Pending next => CursorAt nm names P q query next ∧ snapshot next = snapshot before ∧
      next.query = before.query ∧ next.captured.keys = before.captured.keys ∧
      next.captured.inspected = before.captured.inspected ∧ out.edge_visits.val = limit
  | .Complete answers unfolding => UnfoldingAt nm names P unfolding ∧
      unfolding.definitions = before.definitions ∧ unfolding.memo = before.memo ∧
      Extends before.captured.arena unfolding.arena ∧
      rustAnswerPairs nm unfolding.arena P.sorts.interp answers = P.pairs q

/-- Bounded service keeps the same source cursor or reports the entire
query relation with its original definition table and memo. -/
theorem advance_spec (cursor : eval.productive.Cursor) (query : eval.Expr) (limit : Usize)
    (h : CursorAt nm names P q query cursor) :
    cursor.advance limit ⦃ Services nm names P q query cursor limit.val ⦄ := by
  obtain ⟨description, hSource, hReachable⟩ := h.source
  unfold eval.productive.Cursor.advance
  step with ProductiveSource.advance_spec cursor.captured limit hSource h.room as ⟨observation, ho⟩
  rcases observation with ⟨report, visits, facts⟩
  obtain ⟨hLimit, ⟨progress, hProgress, hVisit, hFacts⟩, hReport⟩ := ho
  cases report with
  | Pending captured =>
    obtain ⟨hCaptured, hArena, hKeys, hCount, hFull⟩ := hReport
    apply (WP.spec_ok _).2
    have hSame :
        snapshot { cursor with captured := captured } = snapshot cursor := by simp [snapshot, hArena]
    have hCursor : CursorAt nm names P q query { cursor with captured := captured } :=
      ⟨hSame.symm ▸ h.unfolding, hArena.symm ▸ h.queryAt, h.pinned, hArena.symm ▸ h.room,
        ⟨description, hCaptured, hKeys.symm ▸ hReachable⟩⟩
    exact ⟨hLimit, ⟨description, progress, hProgress, hVisit, hFacts⟩,
      hCursor, hSame, rfl, hKeys, hCount, hFull⟩
  | Complete answers arena =>
    obtain ⟨hi, he, hexact⟩ := hReport
    apply (WP.spec_ok _).2
    exact ⟨hLimit, ⟨description, progress, hProgress, hVisit, hFacts⟩,
      rebuilt_unfolding h.unfolding hi he, rfl, rfl, he, hexact⟩

def captureCost (arena : store.Store) : Option productive_source.Limits → Nat
  | none => 0
  | some limits => ProductiveSource.prepareBudget arena limits

def reserveService : Option productive_source.Limits → Nat
  | none => 0
  | some _ => 1

def budget (arena : store.Store) (P : Program) (q : Rel) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig)
    (productive : Option productive_source.Limits) : Nat :=
  checkBudget P q + (captureCost arena productive +
    max (checkedBudget arena P q ground symbolic wordPair) (reserveService productive))

def OptionalRefusalAt (P : Program) (productive : Option productive_source.Limits) :
    Option eval.productive.Refusal → Prop
  | none => True
  | some reason => ∃ limits, productive = some limits ∧ RefusalAt P limits reason

def StartedAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) (query : eval.Expr)
    (initial : eval.Unfolding) (productive : Option productive_source.Limits) (cost : Nat) :
    answer.ProductiveQueryStart → Prop
  | .Productive cursor =>
    Validation.structural P q = true ∧ CursorAt nm names P q query cursor ∧
      Retains nm names P q query initial (snapshot cursor) cost ∧
      ∃ limits, productive = some limits ∧ cursor.captured.inspected.val ≤ limits.body_nodes.val
  | .Fallback result reason =>
    QueryStartAt nm names P q query initial cost result ∧
      retainsNodes initial result ∧ OptionalRefusalAt P productive reason

private theorem fallback_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (initial checked : eval.Unfolding) (query : eval.Expr) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig)
    (productive : Option productive_source.Limits) (reason : Option eval.productive.Refusal)
    (prior cost : Nat) (hv : Validation.structural P q = true)
    (hkeep : Retains nm names P q query initial checked (checkBudget P q + prior))
    (hReason : OptionalRefusalAt P productive reason)
    (hBudget : checkBudget P q + (prior + checkedBudget initial.arena P q ground symbolic wordPair) ≤ cost)
    (hp : WordPairSettingsAt nm wordPair)
    (hs : ∀ product, symbolic.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm symbolic.word)
    (hr : Room checked.arena (checkedBudget initial.arena P q ground symbolic wordPair)) :
    (do let out ← answer.start_query_checked checked query ground symbolic wordPair
        ok (answer.ProductiveQueryStart.Fallback out reason)) ⦃
      StartedAt nm names P q query initial productive cost ⦄ := by
  apply WP.spec_bind (IntegratedEntry.start_query_checked_spec hnm initial checked P q query ground symbolic
    wordPair prior hnames hv hkeep hp hs hw hr)
  rintro result ⟨hResult, hn⟩
  apply (WP.spec_ok _).2
  exact ⟨⟨hResult.retained.mono hBudget, hResult.validated, hResult.status⟩, hn, hReason⟩

/-- One structural validation feeds both productive admission and ordinary
query startup. A productive refusal leaves the source and pinned cursor
unchanged by the attempt except for its paid preparation work. -/
theorem start_query_with_productive_spec (hnm : Function.Injective nm)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (ground : answer.GroundPlans) (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig)
    (productive : Option productive_source.Limits)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q)
    (hp : WordPairSettingsAt nm wordPair)
    (hs : ∀ product, symbolic.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm symbolic.word)
    (hr : Room initial.arena (budget initial.arena P q ground symbolic wordPair productive)) :
    answer.start_query_with_productive initial query ground symbolic wordPair productive ⦃
      StartedAt nm names P q query initial productive (budget initial.arena P q ground symbolic wordPair productive) ⦄ := by
  let fallback := checkedBudget initial.arena P q ground symbolic wordPair
  let capture := captureCost initial.arena productive
  let reserve := max fallback (reserveService productive)
  have hroom : Room initial.arena (checkBudget P q + (capture + reserve)) := hr
  unfold answer.start_query_with_productive
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hroom.mono (Nat.le_add_right _ _))
    as ⟨valid, checked, hBefore, hValid⟩
  have hkeep : Retains nm names P q query initial checked (checkBudget P q) :=
    ⟨hBefore.unfolding, hBefore.query, hBefore.definitions, hBefore.memo, hBefore.nodes, hBefore.ticks⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨⟨(IntegratedEntry.Prefix.of_retains hkeep).mono (Nat.le_add_right _ _),
      ⟨False.elim, fun h => by simpa using hValid.mpr h⟩, trivial⟩, hBefore.nodes, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hAdmit := hValid.mp rfl
    have hRemain : Room checked.arena (capture + reserve) := by
      simpa only [Nat.add_sub_cancel_left] using hroom.next hBefore.ticks (Nat.le_add_right _ _)
    have hFallback : fallback ≤ reserve := le_max_left _ _
    have hAfterCost : checkBudget P q + (capture + fallback) ≤
        budget initial.arena P q ground symbolic wordPair productive :=
      Nat.add_le_add_left (Nat.add_le_add_left hFallback _) _
    cases productive with
    | none =>
      apply fallback_spec hnm hd.injective initial checked query ground symbolic wordPair none none
        0 _ hAdmit (by simpa only [Nat.add_zero] using hkeep) trivial hAfterCost hp hs hw
      exact hRemain.mono (hFallback.trans (Nat.le_add_left _ _))
    | some limits =>
      have hcost : ProductiveSource.prepareBudget checked.arena limits = capture := by
        simp [ProductiveSource.prepareBudget, capture, captureCost, hBefore.nodes]
      have hAdmitRoom : Room checked.arena (ProductiveSource.prepareBudget checked.arena limits + 1) := by
        rw [hcost]
        exact hRemain.mono (Nat.add_le_add_left (le_max_right fallback 1) capture)
      have hd' : DenseProgramAt nm names checked.arena checked.definitions.deref P := by
        rw [hBefore.definitions]
        exact hd.extends (Extends.of_eq hBefore.nodes)
      step with admit_spec hnm checked query limits hBefore.unfolding hd' hBefore.query hAdmit hAdmitRoom
        as ⟨outcome, ho⟩
      cases outcome with
      | Ready cursor =>
        obtain ⟨hcursor, hp, inspected⟩ := ho
        have hfinal : Retains nm names P q query initial (snapshot cursor) (checkBudget P q + capture) :=
          hkeep.trans (by simpa only [hcost] using hp)
        apply (WP.spec_ok _).2
        exact ⟨hAdmit, hcursor, hfinal.mono (Nat.add_le_add_left (Nat.le_add_right capture reserve) _), ⟨limits, rfl, inspected⟩⟩
      | Declined reason next raw =>
        obtain ⟨hRaw, hReason, hAttempt⟩ := ho
        subst raw
        have hhp : Retains nm names P q query checked next capture := by simpa only [hcost] using hAttempt
        have hNext : Room next.arena fallback := by
          have enough : Room next.arena reserve := by
            simpa only [Nat.add_sub_cancel_left] using hRemain.next hhp.ticks (Nat.le_add_right _ _)
          exact enough.mono hFallback
        exact fallback_spec hnm hd.injective initial next query ground symbolic wordPair (some limits)
          (some reason) capture _ hAdmit (hkeep.trans hhp) ⟨limits, rfl, hReason⟩ hAfterCost hp hs hw hNext

/-- A fallback cursor services the pinned policy from the original depth
zero. The productive attempt spends none of the pinned prefix. -/
theorem fallback_pending_pinned_spec {query : eval.Expr} {initial : eval.Unfolding}
    {productive : Option productive_source.Limits} {cost : Nat} {cursor : search.Search}
    {reason : Option eval.productive.Refusal}
    (h : StartedAt nm names P q query initial productive cost (.Fallback (.Pending cursor) reason))
    (hnm : Function.Injective nm) (hnames : Function.Injective names) (fuel : Nat)
    (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room cursor.unfolding.arena (pinnedSearchBudget (nm none) P q fuel)) :
    runPolicy (pinnedPolicy (nm none) P q) cursor fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  obtain ⟨hc, _, hz⟩ := h.1.status
  have hrun := runPolicy_spec (pinnedPolicy (nm none) P q)
    (search_advance_pinned_spec hnm hnames (P := P) (q := q)) cursor fuel hc
    (by simpa [hz] using hdepth) (by simpa [hz] using hroom)
  simpa only [hz] using hrun

end RwLogVerified.ProductiveEntry
