import RwLogVerified.PrefixTriangle
import RwLogVerified.OptimizationPlan

/-!
# Search with an indexed positive triangle attempt

The configured policy can publish a completed finite ground triangle at
its first depth. A declined index preserves the source cursor and invokes
the established triangle and pinned policy with its full allowance.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.SearchIndexedTriangle

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem spec_result {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private def ReturnsWithin (operation : Result (prefix_triangle.Outcome × store.Store))
    (limit : Nat) : Prop :=
  ∀ value, operation = ok value → value.2.ticks.val ≤ limit

private theorem within_ok (result : prefix_triangle.Outcome) (out : store.Store) {limit : Nat}
    (h : out.ticks.val ≤ limit) : ReturnsWithin (ok (result, out)) limit := by
  intro value he
  have he' : (result, out) = value := Result.ok_injective he
  subst value
  exact h

private theorem within_bind {α : Type} (operation : Result α)
    {finish : α → Result (prefix_triangle.Outcome × store.Store)} {limit : Nat}
    (h : ∀ x, ReturnsWithin (finish x) limit) : ReturnsWithin (Aeneas.Std.bind operation finish) limit := by
  intro value he
  have hs : (Aeneas.Std.bind operation finish) ⦃ y => y = value ⦄ := by rw [he, WP.spec_ok]
  cases operation using Result.cases with
  | ret x => exact h x value (by simpa only [Aeneas.Std.bind_ok] using he)
  | vis e k =>
    rw [Aeneas.Std.bind_vis, WP.spec_vis] at hs
    exact hs.elim
  | div =>
    rw [Aeneas.Std.bind_div, WP.spec_div] at hs
    exact hs.elim

private theorem solve_return_ticks (arena : store.Store) (data : prefix_triangle.GroundInput)
    (pairCapacity recordCapacity : Usize) (hi : Inv arena) (hr : Room arena 1) :
    ReturnsWithin (prefix_triangle.solve arena data pairCapacity recordCapacity) (arena.ticks.val + 1) := by
  unfold prefix_triangle.solve
  dsimp only
  apply within_bind
  intro limit
  split
  · exact within_ok _ _ (by omega)
  split
  · exact within_ok _ _ (by omega)
  apply within_bind
  intro fits
  split
  · apply within_bind
    intro rows
    apply within_bind
    intro headers
    cases headers with
    | none => exact within_ok _ _ (by omega)
    | some headers =>
      apply within_bind
      intro slots
      apply within_bind
      intro membership
      simp only [alloc.vec.Vec.deref_mut, lift, Aeneas.Std.bind_ok]
      apply within_bind
      intro bits
      apply within_bind
      rintro ⟨payload, nodes⟩
      apply within_bind
      intro checked
      cases checked with
      | Invalid | CapacityLimit => exact within_ok _ _ (by omega)
      | Ready index =>
        apply within_bind
        intro start
        cases start with
        | InvalidFront _ | CapacityLimit _ => exact within_ok _ _ (by omega)
        | Ready frame =>
          apply within_bind
          intro advanced
          apply within_bind
          intro seeks
          apply within_bind
          intro sealed
          cases sealed with
          | Pending _ => exact within_ok _ _ (by omega)
          | Ready cursor =>
            apply within_bind
            rintro ⟨facts, tests⟩
            obtain ⟨⟨nil, next⟩, halloc, _, hticks, _, _, _⟩ :=
              spec_result (alloc_spec arena .Nil hi trivial hr)
            rw [halloc]
            change ReturnsWithin (Aeneas.Std.bind (ok (nil, next)) _) _
            simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
            apply within_bind
            intro answers
            exact within_ok _ _ hticks.le
  · exact within_ok _ _ (by omega)

/-- The index is independent of the term arena. The source attempt uses
only its ground-reader allowance and at most one rendering allocation. -/
theorem try_join_ticks_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (pairCapacity recordCapacity : Usize)
    (hi : Inv arena) (hq : ExprAt nm names arena source q)
    (hr : Room arena (FinitePlan.triangleBudget arena q)) :
    prefix_triangle.try_join arena source pairCapacity recordCapacity ⦃ _ out =>
      out.ticks.val ≤ arena.ticks.val + FinitePlan.triangleBudget arena q ⦄ := by
  have refused (r : Rel) :
      (ok (.Unsupported, arena) : Result (prefix_triangle.Outcome × store.Store)) ⦃ _ out =>
        out.ticks.val ≤ arena.ticks.val + FinitePlan.triangleBudget arena r ⦄ :=
    (WP.spec_ok _).mpr (Nat.le_add_right _ _)
  unfold prefix_triangle.try_join
  cases hq <;> try exact refused _
  case and hleft hright =>
    cases hleft <;> try exact refused _
    case seq ha hb =>
      rename_i srcC c srcA srcB a b
      simp only [FinitePlan.triangleBudget] at hr ⊢
      have hread : Room arena (PrefixTriangle.readBudget arena.nodes.val.length a b c) :=
        hr.mono (by unfold PrefixTriangle.readBudget; omega)
      step with PrefixTriangle.read_ground_spec hnm arena P _ _ _ _ _ _ hi ha hb hright hread
        as ⟨input, interim, hinv, _, ht, hinput⟩
      cases input with
      | none =>
        rw [WP.spec_ok]
        change interim.ticks.val ≤ _
        unfold PrefixTriangle.readBudget at ht
        omega
      | some input =>
        obtain ⟨terms, hg⟩ := hinput
        have hr' : Room interim 1 := by unfold PrefixTriangle.readBudget at ht; unfold Room at hr ⊢; omega
        obtain ⟨⟨result, out⟩, he, _⟩ := spec_result
          (PrefixTriangle.solve_spec interim P _ _ _ input terms pairCapacity recordCapacity hinv hg hr')
        have ht' := solve_return_ticks interim input pairCapacity recordCapacity hinv hr' (result, out) he
        change out.ticks.val ≤ interim.ticks.val + 1 at ht'
        change WP.spec (prefix_triangle.solve interim input pairCapacity recordCapacity) _
        rw [he, WP.spec_ok]
        change out.ticks.val ≤ _
        unfold PrefixTriangle.readBudget at ht
        omega

/-- The indexed attempt uses the existing reference observations. Only
depth zero adds the independent indexed triangle allowance. -/
def policy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (pairCapacity recordCapacity : Usize) : SearchPolicy P q :=
  let base := trianglePolicy nil P q arena pairCapacity
  { base with
    advance := fun state => state.advance_indexed_triangle pairCapacity recordCapacity
    budget := fun depth => (if depth = 0 then FinitePlan.triangleBudget arena q else 0) + base.budget depth }

/-- A declined index preserves all existing handles, definitions, and memo
answers. It can spend its own ground-reading budget. -/
theorem unfolding_try_indexed_triangle_spec (hnm : Function.Injective nm)
    (session : eval.Unfolding) (P : Program) (q : Rel) (source : eval.Expr)
    (pairCapacity recordCapacity : Usize) (hs : UnfoldingAt nm names P session)
    (hq : ExprAt nm names session.arena source q)
    (hr : Room session.arena (FinitePlan.triangleBudget session.arena q)) :
    session.try_indexed_triangle source pairCapacity recordCapacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + FinitePlan.triangleBudget session.arena q ∧
      match result with
      | .Complete answers _ _ _ _ => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => next.arena.nodes.val = session.arena.nodes.val ⦄ := by
  have hexact := PrefixTriangle.try_join_spec hnm session.arena P q source pairCapacity recordCapacity
    hs.arena hq hr
  have hticks := try_join_ticks_spec hnm session.arena P q source pairCapacity recordCapacity
    hs.arena hq hr
  have hrun : prefix_triangle.try_join session.arena source pairCapacity recordCapacity ⦃ result arena =>
      PrefixTriangle.ExactTriangle nm session.arena arena P q result ∧
        arena.ticks.val ≤ session.arena.ticks.val + FinitePlan.triangleBudget session.arena q ⦄ :=
    WP.spec_and hexact hticks
  unfold eval.Unfolding.try_indexed_triangle
  step with hrun as ⟨result, arena, hresult, ht⟩
  obtain ⟨hi, he, ha⟩ := hresult
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ht, ha⟩

/-- Every positive depth uses the already verified triangle continuation. -/
theorem advance_eq_triangle {state : search.Search} (pairCapacity recordCapacity : Usize)
    (hdepth : state.depth.val ≠ 0) :
    state.advance_indexed_triangle pairCapacity recordCapacity = state.advance_triangle pairCapacity := by
  unfold search.Search.advance_indexed_triangle
  split
  · rfl
  · exfalso
    apply hdepth
    scalar_tac

theorem advance_eq_pinned {state : search.Search} (pairCapacity recordCapacity : Usize)
    (hdepth : state.depth.val ≠ 0) :
    state.advance_indexed_triangle pairCapacity recordCapacity = state.advance_pinned := by
  rw [advance_eq_triangle pairCapacity recordCapacity hdepth,
    advance_triangle_eq_planned pairCapacity hdepth, advance_planned_eq_pinned pairCapacity hdepth]

/-- A completed indexed plan publishes its own exact report at the current
source depth, retaining the returned arena for its answer handles. -/
theorem publish_indexed {state : search.Search} {next : eval.Unfolding} {answers : eval.Answers}
    {indexed filterChecks : Usize} {seeks : prefix_join.SeekWork} {tests : prefix_join.TestWork}
    (pairCapacity recordCapacity : Usize) (hdepth : state.depth.val = 0)
    (htry : state.unfolding.try_indexed_triangle state.query pairCapacity recordCapacity =
      ok (.Complete answers indexed filterChecks seeks tests, next)) :
    state.advance_indexed_triangle pairCapacity recordCapacity =
      ok (.Complete state.depth answers next) := by
  unfold search.Search.advance_indexed_triangle
  split
  · exfalso
    scalar_tac
  · simp only [htry, bind_ok, uncurry_apply_pair, search.finish_round, ↓reduceIte]

/-- A refusal takes the exact previous-policy step on the returned session
with the original query, source depth, and productivity flags. -/
theorem decline_eq_triangle {state : search.Search} {next : eval.Unfolding}
    {result : prefix_triangle.Outcome} (pairCapacity recordCapacity : Usize)
    (hdepth : state.depth.val = 0)
    (htry : state.unfolding.try_indexed_triangle state.query pairCapacity recordCapacity = ok (result, next))
    (hdecline : result = .Unsupported ∨ result = .CapacityLimit) :
    state.advance_indexed_triangle pairCapacity recordCapacity =
      ({state with unfolding := next} : search.Search).advance_triangle pairCapacity := by
  unfold search.Search.advance_indexed_triangle
  split
  · exfalso
    scalar_tac
  · rw [htry]
    rcases hdecline with rfl | rfl <;> simp only [bind_ok, uncurry_apply_pair]

/-- Publication is sound, final reports are exact, and the old policy's
round coverage and completion guarantee survive either type of decline. -/
theorem advance_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (pairCapacity recordCapacity : Usize)
    (hs : SearchAt nm names P q state)
    (hr : Room state.unfolding.arena
      ((policy (nm none) P q state.unfolding.arena pairCapacity recordCapacity).budget state.depth.val)) :
    state.advance_indexed_triangle pairCapacity recordCapacity ⦃
      PolicyStep nm names (policy (nm none) P q state.unfolding.arena pairCapacity recordCapacity) state ⦄ := by
  let base := trianglePolicy (nm none) P q state.unfolding.arena pairCapacity
  let indexed := policy (nm none) P q state.unfolding.arena pairCapacity recordCapacity
  change Room state.unfolding.arena (indexed.budget state.depth.val) at hr
  change state.advance_indexed_triangle pairCapacity recordCapacity ⦃ PolicyStep nm names indexed state ⦄
  unfold search.Search.advance_indexed_triangle
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : indexed.budget state.depth.val = base.budget state.depth.val := by
      simp only [indexed, policy, hz, ite_false, Nat.zero_add, base]
    exact fallback_planned_spec base indexed state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (search_advance_triangle_spec hnm hnames state pairCapacity hs (hbudget ▸ hr))
  · have hz : state.depth.val = 0 := by scalar_tac
    let cost := FinitePlan.triangleBudget state.unfolding.arena q
    have hbudget : indexed.budget state.depth.val = cost + base.budget state.depth.val := by
      simp only [indexed, policy, hz, ite_true, cost, base]
    have htotal : Room state.unfolding.arena (cost + base.budget state.depth.val) := hbudget ▸ hr
    step with unfolding_try_indexed_triangle_spec hnm state.unfolding P q state.query pairCapacity recordCapacity
      hs.unfolding hs.query (htotal.mono (Nat.le_add_right _ _))
      as ⟨result, session, hsession, hdefs, _, he, hticks, hresult⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at hticks
    let next := {state with unfolding := session}
    have hs' : SearchAt nm names P q next :=
      ⟨hsession, hs.query.extends he, hs.flagsUpper, by simpa only [next, hdefs] using hs.flagsLength⟩
    have hrBase : Room session.arena (base.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using htotal.next hticks (Nat.le_add_right _ _)
    have hf (hn : session.arena.nodes.val = state.unfolding.arena.nodes.val) :
        base.advance next ⦃ PolicyStep nm names indexed state ⦄ := by
      have hb := OptimizationPlan.triangleBudget_of_nodes hn (nm none) P q pairCapacity state.depth.val
      have hroom : Room session.arena
          ((trianglePolicy (nm none) P q next.unfolding.arena pairCapacity).budget next.depth.val) := by
        rw [show next.unfolding.arena = session.arena from rfl, hb]
        exact hrBase
      have hbase := search_advance_triangle_spec hnm hnames next pairCapacity hs' hroom
      refine fallback_planned_spec base indexed state session cost rfl rfl hticks hbudget.ge ?_
      refine WP.spec_mono hbase ?_
      intro event h
      have ht : event.unfolding.arena.ticks.val ≤ session.arena.ticks.val + base.budget state.depth.val :=
        hb ▸ h.ticks
      exact ⟨h.sound, h.covered, h.exact_report, h.completes, ht, h.status⟩
    cases result with
    | Complete answers _ _ _ _ =>
      refine finish_planned_spec indexed state session answers hs hsession hdefs he ?_ hresult
      rw [hbudget]
      exact hticks.trans (Nat.add_le_add_left (Nat.le_add_right cost _) _)
    | Unsupported | CapacityLimit => exact hf hresult

end RwLogVerified.SearchIndexedTriangle
