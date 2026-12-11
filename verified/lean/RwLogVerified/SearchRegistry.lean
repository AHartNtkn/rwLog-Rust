import RwLogVerified.SearchAlias
import RwLogVerified.DemandSccSource
import RwLogVerified.SearchFailureReplay
import RwLogVerified.SingleGuard
import RwLogVerified.WordPreimagePlan

/-! Exact early completion by a caller-ordered registry of checked plans. -/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core

namespace RwLogVerified.SearchRegistry

open FiniteSource (ReadPost)
open optimization_plan (InitialPlan InitialPreimage)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def preimageView (hint : InitialPreimage) : word_preimage_plan.MultiConfig :=
  ⟨hint.transform_states.deref, ⟨hint.symbols, hint.transducer_rows.deref, hint.output_states.deref,
    hint.row_limit, hint.pair_limit, hint.emitted_limit⟩⟩

def planBudget : InitialPlan → Nat
  | .Alias .. | .Seedless .. => 0
  | .FailureReplay fuel _ => 3 * fuel.val
  | .Preimage hint => WordPreimagePlan.multiPlanBudget (preimageView hint)
  | .SingleGuard _ _ limit => SingleGuard.readBudget limit.val

def plansBudget (plans : List InitialPlan) : Nat := (plans.map planBudget).sum

def PlanAt (nm : Option Nat → Sym) (P : Program) (sorts : Slice sort_decision.Declaration) :
    InitialPlan → Prop
  | .Alias .. | .Seedless .. | .FailureReplay .. => True
  | .Preimage hint => WordPlan.SymbolsAt nm hint.symbols
  | .SingleGuard ne .. => SortDecision.SortsAt nm sorts P.sorts ∧ SortDecision.symbol nm ne = neSym

structure Retained (before after : eval.Unfolding) (budget : Nat) : Prop where
  definitions : after.definitions = before.definitions
  memo : after.memo = before.memo
  reads : ReadPost before.arena after.arena budget

theorem Retained.refl (session : eval.Unfolding) (hi : Inv session.arena) :
    Retained session session 0 := ⟨rfl, rfl, ReadPost.refl session.arena hi _⟩

theorem Retained.trans {a b c : eval.Unfolding} {n m : Nat} (ab : Retained a b n)
    (bc : Retained b c m) : Retained a c (n + m) :=
  ⟨bc.definitions.trans ab.definitions, bc.memo.trans ab.memo, ab.reads.trans bc.reads⟩

theorem Retained.unfoldingAt {a b : eval.Unfolding} {n : Nat} {P : Program}
    (h : Retained a b n) (before : UnfoldingAt nm names P a) : UnfoldingAt nm names P b := by
  refine ⟨h.reads.inv, ?_, ?_⟩
  · rw [h.definitions]
    exact before.definitions.extends (Extends.of_eq h.reads.nodes)
  · rw [h.memo]
    exact before.memo.extends (Extends.of_eq h.reads.nodes)

private theorem readPostOf {a b : store.Store} {n : Nat} (h : WordPlan.Reads a b n) :
    ReadPost a b n := ⟨h.inv, h.nodes, h.ticks⟩

private theorem resultOfSpec {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem seedless_charged_bound {defs : List eval.Expr} {query : eval.Expr} {capacity fuel : Nat}
    {out : demand_scc.Observation} (h : DemandSccSource.DecisionAt defs query capacity fuel out) :
    out.inspected.val ≤ fuel := by
  cases query with
  | Call start =>
    by_cases hcap : defs.length > capacity
    · have eq : out = ⟨.CapacityLimit, 0#usize⟩ := by
        simpa only [DemandSccSource.DecisionAt, hcap, ite_true] using h
      rw [eq]
      exact Nat.zero_le _
    by_cases hbad : start.val ≥ defs.length
    · have eq : out = ⟨.Refused .InvalidName, 0#usize⟩ := by
        simpa only [DemandSccSource.DecisionAt, hcap, hbad, ite_false, ite_true] using h
      rw [eq]
      exact Nat.zero_le _
    have traversed : DemandSccSource.TraversalAt defs start fuel out := by
      simpa only [DemandSccSource.DecisionAt, hcap, hbad, ite_false] using h
    exact traversed.1
  | Zero | Span _ | Or _ _ | Seq _ _ | And _ _ | Conv _ =>
    have eq : out = ⟨.Refused .Unsupported, 0#usize⟩ := h
    rw [eq]
    exact Nat.zero_le _

def seedlessAccepted : demand_scc.Outcome → Bool
  | .Empty _ => true
  | .Refused _ | .CapacityLimit => false

/-- Seedless registry attempts charge the kernel's independently bounded
scan work and leave the native unfolding snapshot untouched. -/
theorem attempt_seedless_spec
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (capacity fuel : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q) :
    eval.Unfolding.attempt_initial_plan session query sorts (.Seedless capacity fuel) ⦃ empty next =>
      next = session ∧ (empty = true → P.pairs q = ∅) ∧
      ∃ checked : demand_scc.Observation,
        session.check_demand_scc query capacity fuel = ok checked ∧
        DemandSccSource.DecisionAt session.definitions.deref.val query capacity.val fuel.val checked ∧
        checked.inspected.val ≤ fuel.val ∧ empty = seedlessAccepted checked.outcome ⦄ := by
  have hcheck : session.check_demand_scc query capacity fuel ⦃ out =>
      DemandSccSource.DecisionAt session.definitions.deref.val query capacity.val fuel.val out ∧
      match out.outcome with
      | .Empty _ => P.pairs q = ∅
      | .Refused _ | .CapacityLimit => True ⦄ := by
    unfold eval.Unfolding.check_demand_scc
    exact DemandSccSource.try_close_source_spec session.definitions.deref query capacity fuel P q
      hs.definitions hq
  obtain ⟨out, hresult, hdecision, hexact⟩ := resultOfSpec hcheck
  change WP.spec (do
    let checked ← session.check_demand_scc query capacity fuel
    match checked.outcome with
    | .Empty _ => ok (true, session)
    | .Refused _ => ok (false, session)
    | .CapacityLimit => ok (false, session)) _
  rw [hresult, bind_ok]
  have hbounded := seedless_charged_bound hdecision
  cases hout : out.outcome with
  | Empty keys =>
    rw [WP.spec_ok]
    rw [hout] at hexact
    refine ⟨rfl, fun _ => hexact, out, rfl, hdecision, hbounded, ?_⟩
    simp only [hout, seedlessAccepted]
  | Refused reason | CapacityLimit =>
    rw [WP.spec_ok]
    refine ⟨rfl, by simp, out, rfl, hdecision, hbounded, ?_⟩
    simp only [hout, seedlessAccepted]

/-- Each candidate either has an independently checked refutation or
retains the available source handles for the next attempt. -/
theorem attempt_initial_plan_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (plan : InitialPlan)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hp : PlanAt nm P sorts plan) (hr : Room session.arena (planBudget plan)) :
    eval.Unfolding.attempt_initial_plan session query sorts plan ⦃ empty next =>
      Retained session next (planBudget plan) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
  unfold eval.Unfolding.attempt_initial_plan
  cases plan with
  | Alias capacity fuel =>
    step with unfolding_check_demand_alias_spec session P q query capacity fuel hs hq as ⟨empty, hexact⟩
    exact ⟨Retained.refl session hs.arena, hexact⟩
  | Seedless capacity fuel =>
    refine WP.spec_mono (attempt_seedless_spec session P q query sorts capacity fuel hs hq) ?_
    rintro ⟨empty, next⟩ ⟨hnext, hexact, _⟩
    subst next
    exact ⟨Retained.refl session hs.arena, hexact⟩
  | FailureReplay fuel capacity =>
    step with SearchFailureReplay.try_empty_spec hnm session.arena query P q fuel capacity
      hs.arena hq hr as ⟨out, arena, hcheck⟩
    exact ⟨⟨rfl, rfl, (readPostOf hcheck.reads).weaken (Nat.mul_le_mul_left 3 hcheck.budget)⟩,
      hcheck.empty_exact⟩
  | Preimage hint =>
    have hspec := WordPreimagePlan.try_empty_multi_spec session.arena session.definitions.deref P
      query q (preimageView hint) hs.arena hs.definitions hnames hq hp hr
    simp only [preimageView] at hspec
    step with hspec as ⟨decision, arena, hread, hexact⟩
    cases decision with
    | DecidedEmpty empty =>
      cases empty with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨⟨rfl, rfl, readPostOf hread⟩, by simp⟩
      | true =>
        simp only [ite_true, WP.spec_ok]
        exact ⟨⟨rfl, rfl, readPostOf hread⟩, fun _ => hexact.mp rfl⟩
    | Unsupported | RowLimit | Capacity | WorkLimit =>
      rw [WP.spec_ok]
      exact ⟨⟨rfl, rfl, readPostOf hread⟩, by simp⟩
  | SingleGuard ne keyLimit countLimit =>
    step with SingleGuard.try_decide_spec hnm session.arena sorts P hp.1 query q hq ne hp.2
      keyLimit countLimit hs.arena hr as ⟨decision, arena, hread, hexact⟩
    cases decision with
    | Report report =>
      cases report with
      | Empty => rw [WP.spec_ok]; exact ⟨⟨rfl, rfl, hread⟩, fun _ => hexact⟩
      | Singleton => rw [WP.spec_ok]; exact ⟨⟨rfl, rfl, hread⟩, by simp⟩
    | Unsupported | CapacityLimit =>
      rw [WP.spec_ok]
      exact ⟨⟨rfl, rfl, hread⟩, by simp⟩

private theorem plansBudget_append (left right : List InitialPlan) :
    plansBudget (left ++ right) = plansBudget left + plansBudget right := by
  simp [plansBudget]

private theorem plansBudget_take_le (plans : List InitialPlan) (count : Nat) :
    plansBudget (plans.take count) ≤ plansBudget plans := by
  have h := congrArg plansBudget (List.take_append_drop count plans)
  rw [plansBudget_append] at h
  omega

structure RegistryAt (P : Program) (q : Rel) (plans : List InitialPlan)
    (before : eval.Unfolding) (empty : Bool) (count : Usize) (after : eval.Unfolding) : Prop where
  bounded : count.val ≤ plans.length
  retained : Retained before after (plansBudget (plans.take count.val))
  declined : empty = false → count.val = plans.length
  accepted : empty = true → 0 < count.val ∧ P.pairs q = ∅

/-- The extracted loop visits the selected prefix of the registry in order.
Every step preserves the query's source snapshot and spends at most its own
allowance. Exhausting the registry accounts for every plan. -/
theorem run_initial_plans_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (plans : Slice InitialPlan)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hp : ∀ plan ∈ plans.val, PlanAt nm P sorts plan)
    (hr : Room session.arena (plansBudget plans.val)) :
    eval.Unfolding.run_initial_plans session query sorts plans ⦃ out =>
      RegistryAt P q plans.val session out.1 out.2.1 out.2.2 ⦄ := by
  unfold eval.Unfolding.run_initial_plans eval.Unfolding.run_initial_plans_loop
  apply loop.spec_decr_nat (fun state : eval.Unfolding × Usize => plans.val.length - state.2.val)
    (fun state => state.2.val ≤ plans.val.length ∧
      Retained session state.1 (plansBudget (plans.val.take state.2.val)))
  · rintro ⟨current, index⟩ ⟨hbound, hprefix⟩
    unfold eval.Unfolding.run_initial_plans_loop.body
    dsimp only
    split
    · rename_i hindex
      have hidx : index.val < plans.val.length := by scalar_tac
      step with Slice.index_usize_spec plans index hidx as ⟨plan, heq⟩
      have hplan : PlanAt nm P sorts plan := heq ▸ hp _ (List.getElem_mem hidx)
      have hbudget : plansBudget (plans.val.take (index.val + 1)) =
          plansBudget (plans.val.take index.val) + planBudget plan := by
        rw [List.take_succ_eq_append_getElem hidx, plansBudget_append, heq]
        rfl
      have hroom : Room current.arena (planBudget plan) := by
        apply hprefix.reads.room
        exact hr.mono (hbudget ▸ plansBudget_take_le plans.val (index.val + 1))
      have hquery : ExprAt nm names current.arena query q :=
        hq.extends (Extends.of_eq hprefix.reads.nodes)
      step with attempt_initial_plan_spec hnm hnames current P q query sorts plan
        (hprefix.unfoldingAt hs) hquery hplan hroom as ⟨empty, next, hnext, he⟩
      have hmax : index.val < Usize.max := hidx.trans_le plans.length_ineq
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨count, hcount⟩
      have hc : count.val = index.val + 1 := by scalar_tac
      have hprocessed : Retained session next (plansBudget (plans.val.take count.val)) := by
        rw [hc, hbudget]
        exact hprefix.trans hnext
      cases empty with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨by omega, hprocessed, by omega⟩
      | true =>
        simp only [ite_true, WP.spec_ok]
        exact ⟨by omega, hprocessed, by simp, fun _ => ⟨by omega, he rfl⟩⟩
    · rename_i hstop
      have hfull : index.val = plans.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hbound, hprefix, fun _ => hfull, by simp⟩
  · exact ⟨Nat.zero_le _, by simpa [plansBudget] using Retained.refl session hs.arena⟩

/-- The body-node fuel belongs to the checked traversal. It is independent
of the registry's arena-tick budget. -/
def seedlessFuel : InitialPlan → Nat
  | .Seedless _ fuel => fuel.val
  | _ => 0

def SeedlessReceipt (session : eval.Unfolding) (query : eval.Expr) : InitialPlan → Nat → Prop
  | .Seedless capacity fuel, spent =>
    ∃ checked : demand_scc.Observation,
      session.check_demand_scc query capacity fuel = ok checked ∧ spent = checked.inspected.val
  | _, _ => False

/-- An ordered receipt for the actual seedless checks and their total fuel. -/
def SeedlessLedger (session : eval.Unfolding) (query : eval.Expr) (plans : List InitialPlan) : Prop :=
  ∃ charges, List.Forall₂ (SeedlessReceipt session query) plans charges ∧
    charges.sum ≤ (plans.map seedlessFuel).sum

private theorem SeedlessLedger.snoc {session : eval.Unfolding} {query : eval.Expr}
    {plans : List InitialPlan} {capacity fuel : Usize} {spent : Nat}
    (before : SeedlessLedger session query plans)
    (receipt : SeedlessReceipt session query (.Seedless capacity fuel) spent)
    (bounded : spent ≤ fuel.val) :
    SeedlessLedger session query (plans ++ [.Seedless capacity fuel]) := by
  obtain ⟨charges, hlist, hsum⟩ := before
  refine ⟨charges ++ [spent], List.rel_append hlist (.cons receipt .nil), ?_⟩
  simpa only [List.sum_append, List.map_append, List.map_cons, List.map_nil,
    List.sum_singleton, seedlessFuel] using Nat.add_le_add hsum bounded

/-- A seedless-only registry preserves the source snapshot. Its attempt count
identifies the exact prefix whose checked scan work was spent. -/
theorem run_seedless_retains
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (plans : Slice InitialPlan)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (seedless : ∀ plan ∈ plans.val, ∃ capacity fuel, plan = .Seedless capacity fuel) :
    session.run_initial_plans query sorts plans ⦃ out =>
      out.2.2 = session ∧ SeedlessLedger session query (plans.val.take out.2.1.val) ⦄ := by
  unfold eval.Unfolding.run_initial_plans eval.Unfolding.run_initial_plans_loop
  apply loop.spec_decr_nat (fun state : eval.Unfolding × Usize => plans.val.length - state.2.val)
    (fun state => state.1 = session ∧ state.2.val ≤ plans.val.length ∧
      SeedlessLedger session query (plans.val.take state.2.val))
  · rintro ⟨current, index⟩ ⟨hcurrent, hbound, hledger⟩
    dsimp only at hcurrent
    subst current
    unfold eval.Unfolding.run_initial_plans_loop.body
    dsimp only at hledger ⊢
    split
    · have hidx : index.val < plans.val.length := by scalar_tac
      step with Slice.index_usize_spec plans index hidx as ⟨plan, hplan⟩
      have hm : plan ∈ plans.val := by simpa only [← hplan] using List.getElem_mem hidx
      obtain ⟨capacity, fuel, rfl⟩ := seedless plan hm
      step with attempt_seedless_spec session P q query sorts capacity fuel hs hq
        as ⟨empty, next, hnext, _, checked, hresult, _, hspent, _⟩
      have hmax : index.val < Usize.max := hidx.trans_le plans.length_ineq
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨count, hcount⟩
      have hc : count.val = index.val + 1 := by scalar_tac
      have htake : SeedlessLedger session query (plans.val.take count.val) := by
        rw [hc, List.take_succ_eq_append_getElem hidx, ← hplan]
        exact hledger.snoc ⟨checked, hresult, rfl⟩ hspent
      cases empty with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨hnext, by omega, htake, ?_⟩
        omega
      | true =>
        simp only [ite_true, WP.spec_ok]
        exact ⟨hnext, htake⟩
    · rw [WP.spec_ok]
      exact ⟨rfl, hledger⟩
  · exact ⟨rfl, Nat.zero_le _, [], List.Forall₂.nil, by simp⟩

def policy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config)
    (plans : Slice InitialPlan) : SearchPolicy P q :=
  let base := OptimizationPlan.policy nil P q arena sorts fallback
  { base with
    advance := fun state => do
      let (event, _) ← state.advance_with_plans sorts fallback plans
      ok event
    budget := fun depth => (if depth = 0 then plansBudget plans.val else 0) + base.budget depth }

theorem advance_with_plans_positive {state : search.Search} (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (hz : state.depth.val ≠ 0) :
    state.advance_with_plans sorts fallback plans = (do
      let event ← state.advance_optimized sorts fallback
      ok (event, 0#usize)) := by
  unfold search.Search.advance_with_plans
  split
  · rfl
  · scalar_tac

theorem advance_with_plans_positive_eq_pinned {state : search.Search}
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config)
    (plans : Slice InitialPlan) (hz : state.depth.val ≠ 0) :
    state.advance_with_plans sorts fallback plans = (do
      let event ← state.advance_pinned
      ok (event, 0#usize)) := by
  rw [advance_with_plans_positive sorts fallback plans hz, advance_optimized_eq_pinned sorts fallback hz]

theorem advance_with_plans_declined {state : search.Search} {count : Usize} {session : eval.Unfolding}
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config) (plans : Slice InitialPlan)
    (hz : state.depth.val = 0)
    (h : state.unfolding.run_initial_plans state.query sorts plans = ok (false, count, session)) :
    state.advance_with_plans sorts fallback plans = (do
      let event ← ({state with unfolding := session} : search.Search).advance_optimized sorts fallback
      ok (event, count)) := by
  unfold search.Search.advance_with_plans
  split
  · scalar_tac
  · simp only [h, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]

/-- When every seedless attempt declines, the live registry invokes the
ordinary fallback with the original cursor and reports its attempt count. -/
theorem advance_seedless_registry_declined {P : Program} {q : Rel} (state : search.Search)
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config)
    (plans : Slice InitialPlan) (count : Usize) (session : eval.Unfolding) (hs : SearchAt nm names P q state)
    (seedless : ∀ plan ∈ plans.val, ∃ capacity fuel, plan = .Seedless capacity fuel)
    (hz : state.depth.val = 0)
    (declined : state.unfolding.run_initial_plans state.query sorts plans = ok (false, count, session)) :
    state.advance_with_plans sorts fallback plans = (do
      let event ← state.advance_optimized sorts fallback
      ok (event, count)) := by
  have unchanged := run_seedless_retains state.unfolding P q state.query sorts plans
    hs.unfolding hs.query seedless
  rw [declined, WP.spec_ok] at unchanged
  have same : session = state.unfolding := unchanged.1
  subst session
  exact advance_with_plans_declined sorts fallback plans hz declined

theorem advance_with_plans_accepted {state : search.Search} {count : Usize} {session : eval.Unfolding}
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config) (plans : Slice InitialPlan)
    (hz : state.depth.val = 0)
    (h : state.unfolding.run_initial_plans state.query sorts plans = ok (true, count, session)) :
    state.advance_with_plans sorts fallback plans = ok (.Complete state.depth .Nil session, count) := by
  unfold search.Search.advance_with_plans
  split
  · scalar_tac
  · simp only [h, bind_ok, uncurry_apply_pair, ite_true, search.finish_round]

/-- A checked initial refutation gives the exact empty report. A full
declined prefix preserves the original query, flags and arena allowance for
the optimized fallback. Only attempted initial checks contribute to the count. -/
theorem advance_with_plans_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (hs : SearchAt nm names P q state)
    (hp : ∀ plan ∈ plans.val, PlanAt nm P sorts plan)
    (hb : OptimizationPlan.BooleanAt nm P sorts fallback.boolean)
    (hw : OptimizationPlan.WordsAt nm fallback.word)
    (hr : Room state.unfolding.arena
      ((policy (nm none) P q state.unfolding.arena sorts fallback plans).budget state.depth.val)) :
    state.advance_with_plans sorts fallback plans ⦃ event count =>
      count.val ≤ plans.val.length ∧ (state.depth.val ≠ 0 → count.val = 0) ∧
      PolicyStep nm names (policy (nm none) P q state.unfolding.arena sorts fallback plans) state event ⦄ := by
  let base := OptimizationPlan.policy (nm none) P q state.unfolding.arena sorts fallback
  let selected := policy (nm none) P q state.unfolding.arena sorts fallback plans
  unfold search.Search.advance_with_plans
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : selected.budget state.depth.val = base.budget state.depth.val := by
      simp [selected, policy, hz, base]
    have hroom : Room state.unfolding.arena (base.budget state.depth.val) := hbudget ▸ hr
    step with OptimizationPlan.search_advance_optimized_spec hnm hnames state sorts fallback
      hs hb hw hroom as ⟨event, he⟩
    exact ⟨Nat.zero_le _, fun _ => rfl, he.sound, he.covered, he.exact_report,
      he.completes, hbudget.symm ▸ he.ticks, he.status⟩
  · have hz : state.depth.val = 0 := by scalar_tac
    have hbudget : selected.budget state.depth.val = plansBudget plans.val + base.budget state.depth.val := by
      simp [selected, policy, hz, base]
    have hroom : Room state.unfolding.arena (plansBudget plans.val + base.budget state.depth.val) := hbudget ▸ hr
    step with run_initial_plans_spec hnm hnames state.unfolding P q state.query sorts plans
      hs.unfolding hs.query hp (hroom.mono (Nat.le_add_right _ _)) as ⟨empty, count, session, hrun⟩
    have hkeep := hrun.retained
    have hsession := hkeep.unfoldingAt hs.unfolding
    have hext := Extends.of_eq hkeep.reads.nodes
    have hcost : plansBudget (plans.val.take count.val) ≤ plansBudget plans.val := plansBudget_take_le _ _
    split
    · rename_i hEmpty
      have hreport : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [(hrun.accepted hEmpty).2, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      have hticks : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + selected.budget state.depth.val := by
        have hread := hkeep.reads.cost
        rw [hbudget]
        omega
      step with finish_planned_spec selected state session .Nil hs hsession hkeep.definitions hext hticks hreport
        as ⟨event, he⟩
      exact ⟨hrun.bounded, fun h => (h hz).elim, he⟩
    · have hs' : SearchAt nm names P q {state with unfolding := session} :=
        ⟨hsession, hs.query.extends hext, hs.flagsUpper, by simpa only [hkeep.definitions] using hs.flagsLength⟩
      let after := OptimizationPlan.policy (nm none) P q session.arena sorts fallback
      have hsame : after.budget state.depth.val = base.budget state.depth.val := by
        simp only [after, base, OptimizationPlan.policy, OptimizationPlan.triangleBudget_of_nodes hkeep.reads.nodes]
      have hroom' : Room session.arena (after.budget state.depth.val) := by
        rw [hsame]
        exact (hkeep.reads.weaken hcost).room hroom
      have hstep := fallback_planned_spec after selected state session (plansBudget plans.val)
        rfl rfl (hkeep.reads.weaken hcost).cost (by rw [hsame, hbudget])
        (OptimizationPlan.search_advance_optimized_spec hnm hnames {state with unfolding := session}
          sorts fallback hs' hb hw hroom')
      change ({state with unfolding := session} : search.Search).advance_optimized sorts fallback
        ⦃ PolicyStep nm names selected state ⦄ at hstep
      step with hstep as ⟨event, he⟩
      exact ⟨hrun.bounded, fun h => (h hz).elim, he⟩

/-- Observe the checked initial call and then the existing pinned search. -/
def run (nil : Sym) (P : Program) (q : Rel) (state : search.Search)
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config)
    (plans : Slice InitialPlan) : Nat → Result (List search.SearchStep)
  | 0 => ok []
  | fuel + 1 => do
    let (event, _) ← state.advance_with_plans sorts fallback plans
    match event.next with
    | none => ok [event]
    | some next => do
      let tail ← runPolicy (pinnedPolicy nil P q) next fuel
      ok (event :: tail)

def prefixBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (fallback : optimization_plan.Config)
    (plans : Slice InitialPlan) : Nat → Nat
  | 0 => 0
  | fuel + 1 => (policy nil P q arena sorts fallback plans).budget 0 +
      (pinnedPolicy nil P q).prefixBudget 1 fuel

/-- Every finite registry run covers the corresponding pinned rounds. A final
report is exact whether it comes from a checked plan or the pinned rounds. -/
theorem run_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (fuel : Nat)
    (hs : SearchAt nm names P q state) (hz : state.depth.val = 0)
    (hp : ∀ plan ∈ plans.val, PlanAt nm P sorts plan)
    (hb : OptimizationPlan.BooleanAt nm P sorts fallback.boolean)
    (hw : OptimizationPlan.WordsAt nm fallback.word) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room state.unfolding.arena
      (prefixBudget (nm none) P q state.unfolding.arena sorts fallback plans fuel)) :
    run (nm none) P q state sorts fallback plans fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  unfold run
  cases fuel with
  | zero =>
    rw [WP.spec_ok]
    exact ⟨by simp [searchPairs], by simp, fun _ hk => (Nat.not_lt_zero _ hk).elim,
      fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ fuel =>
    let selected := policy (nm none) P q state.unfolding.arena sorts fallback plans
    let pinned := pinnedPolicy (nm none) P q
    have hroom : Room state.unfolding.arena (selected.budget state.depth.val + pinned.prefixBudget 1 fuel) := by
      rw [hz]
      exact hr
    step with advance_with_plans_spec hnm hnames state sorts fallback plans hs hp hb hw
      (hroom.mono (Nat.le_add_right _ _)) as ⟨event, _, _, _, hstep⟩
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
      · intro other hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hstep.exact_report hc
      · intro k _
        rw [hsingle, hstep.exact_report hdone]
        exact pinned.pairs_sound _
    | some next =>
      obtain ⟨hn, hsucc, hticks⟩ := hstep.next_state hnext
      have hnextDepth : next.depth.val = 1 := by omega
      change next.unfolding.arena.ticks.val ≤
        state.unfolding.arena.ticks.val + selected.budget state.depth.val at hticks
      have hroom' : Room next.unfolding.arena (pinned.prefixBudget next.depth.val fuel) := by
        rw [hnextDepth]
        simpa only [Nat.add_sub_cancel_left] using hroom.next hticks (Nat.le_add_right _ _)
      step with runPolicy_spec pinned (search_advance_pinned_spec hnm hnames)
        next fuel hn (by omega) hroom' as ⟨tail, htail⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [searchPairs_cons]
        exact Set.union_subset hstep.sound htail.sound
      · intro other hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hstep.exact_report hc
        · exact htail.final_exact other hm hc
      · intro k hk
        rw [searchPairs_cons]
        cases k with
        | zero =>
          have hcovered : pinned.pairs state.depth.val ⊆ event.pairs nm P := hstep.covered
          rw [hz] at hcovered
          exact hcovered.trans Set.subset_union_left
        | succ k =>
          have ht := htail.covers k (Nat.lt_of_succ_lt_succ hk)
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          rw [heq] at ht
          exact ht.trans Set.subset_union_right
      · intro k hk hc
        cases k with
        | zero =>
          have hdone : pinned.closes state.depth.val := by rwa [hz]
          exact ⟨event, List.mem_cons_self, hstep.completes hdone⟩
        | succ k =>
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          obtain ⟨e, hm, he⟩ := htail.completes k (Nat.lt_of_succ_lt_succ hk) (heq.symm ▸ hc)
          exact ⟨e, List.mem_cons_of_mem _ hm, he⟩


private theorem runPolicy_positive_eq_pinned (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} (initial : store.Store)
    (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (fuel : Nat)
    (hs : SearchAt nm names P q state) (hz : 0 < state.depth.val)
    (hr : Room state.unfolding.arena ((pinnedPolicy (nm none) P q).prefixBudget state.depth.val fuel)) :
    runPolicy (policy (nm none) P q initial sorts fallback plans) state fuel =
      runPolicy (pinnedPolicy (nm none) P q) state fuel := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    let pinned := pinnedPolicy (nm none) P q
    change Room state.unfolding.arena
      (pinned.budget state.depth.val + pinned.prefixBudget (state.depth.val + 1) fuel) at hr
    obtain ⟨event, hresult, hstep⟩ := resultOfSpec
      (search_advance_pinned_spec hnm hnames state hs (hr.mono (Nat.le_add_right _ _)))
    have hadvance : (policy (nm none) P q initial sorts fallback plans).advance state = ok event := by
      change (do let (event, _) ← state.advance_with_plans sorts fallback plans; ok event) = ok event
      rw [advance_with_plans_positive_eq_pinned sorts fallback plans (Nat.ne_of_gt hz), hresult]
      simp only [bind_ok, uncurry_apply_pair]
    have hpinned : (pinnedPolicy (nm none) P q).advance state = ok event := hresult
    simp only [runPolicy, hadvance, hpinned, bind_ok]
    cases hnext : event.next with
    | none => rfl
    | some next =>
      obtain ⟨hn, hd, ht⟩ := hstep.next_state hnext
      change next.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val + pinned.budget state.depth.val at ht
      have hroom : Room next.unfolding.arena (pinned.prefixBudget next.depth.val fuel) := by
        rw [hd]
        simpa only [Nat.add_sub_cancel_left] using hr.next ht (Nat.le_add_right _ _)
      dsimp only
      rw [ih next hn (by omega) hroom]

/-- Repeated calls to the public registry produce exactly the same events
as the initial native attempt followed by the pinned native continuation. -/
theorem run_eq_runPolicy (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (fuel : Nat)
    (hs : SearchAt nm names P q state) (hz : state.depth.val = 0)
    (hp : ∀ plan ∈ plans.val, PlanAt nm P sorts plan)
    (hb : OptimizationPlan.BooleanAt nm P sorts fallback.boolean) (hw : OptimizationPlan.WordsAt nm fallback.word)
    (hr : Room state.unfolding.arena
      (prefixBudget (nm none) P q state.unfolding.arena sorts fallback plans fuel)) :
    run (nm none) P q state sorts fallback plans fuel =
      runPolicy (policy (nm none) P q state.unfolding.arena sorts fallback plans) state fuel := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    let selected := policy (nm none) P q state.unfolding.arena sorts fallback plans
    let pinned := pinnedPolicy (nm none) P q
    have hroom : Room state.unfolding.arena (selected.budget state.depth.val + pinned.prefixBudget 1 fuel) := by
      rw [hz]
      exact hr
    obtain ⟨⟨event, count⟩, hresult, _, _, hstep⟩ := resultOfSpec
      (advance_with_plans_spec hnm hnames state sorts fallback plans hs hp hb hw (hroom.mono (Nat.le_add_right _ _)))
    have hadvance : selected.advance state = ok event := by
      change (do let (event, _) ← state.advance_with_plans sorts fallback plans; ok event) = ok event
      simp only [hresult, bind_ok, uncurry_apply_pair]
    change run (nm none) P q state sorts fallback plans (fuel + 1) = runPolicy selected state (fuel + 1)
    simp only [run, runPolicy, hresult, hadvance, bind_ok, uncurry_apply_pair]
    cases hnext : event.next with
    | none => rfl
    | some next =>
      obtain ⟨hn, hd, ht⟩ := hstep.next_state hnext
      change next.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val + selected.budget state.depth.val at ht
      have hfirst : next.depth.val = 1 := by omega
      have hremaining : Room next.unfolding.arena (pinned.prefixBudget next.depth.val fuel) := by
        rw [hfirst]
        simpa only [Nat.add_sub_cancel_left] using hroom.next ht (Nat.le_add_right _ _)
      have htail : runPolicy selected next fuel = runPolicy pinned next fuel :=
        runPolicy_positive_eq_pinned hnm hnames state.unfolding.arena next sorts fallback plans fuel
          hn (by omega) hremaining
      dsimp only
      rw [htail]

theorem run_policy_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (fallback : optimization_plan.Config) (plans : Slice InitialPlan) (fuel : Nat)
    (hs : SearchAt nm names P q state) (hz : state.depth.val = 0)
    (hp : ∀ plan ∈ plans.val, PlanAt nm P sorts plan)
    (hb : OptimizationPlan.BooleanAt nm P sorts fallback.boolean) (hw : OptimizationPlan.WordsAt nm fallback.word)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room state.unfolding.arena
      (prefixBudget (nm none) P q state.unfolding.arena sorts fallback plans fuel)) :
    runPolicy (policy (nm none) P q state.unfolding.arena sorts fallback plans) state fuel ⦃
      PinnedPrefixCorrect nm P q fuel ⦄ := by
  rw [← run_eq_runPolicy hnm hnames state sorts fallback plans fuel hs hz hp hb hw hr]
  exact run_spec hnm hnames state sorts fallback plans fuel hs hz hp hb hw hdepth hr

end RwLogVerified.SearchRegistry
