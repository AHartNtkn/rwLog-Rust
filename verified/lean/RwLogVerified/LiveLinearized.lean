import RwLogVerified.ClosureCompile
import RwLogVerified.LiveCompeting

/-! A checked compiled alternative with an original protected search lane. -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog alloc.vec
open RwLog.Optimized.ClosureLinearization
open RwLogVerified.SourceValidation
open RwLogVerified.RequiredSchedule
open RwLogVerified.LiveCompeting
open competing_search (Side Lane CompetingSearch)

namespace RwLogVerified.LiveLinearized

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure MeaningEq (P compiled : Program) : Prop where
  sorts : compiled.sorts = P.sorts
  pairs : ∀ query, compiled.pairs query = P.pairs query
  wellFormed : ∀ query, P.WellFormed query → compiled.WellFormed query

def lanePrograms (P compiled : Program) : Side → Program
  | .Required => P
  | .Alternative => compiled

structure ForkAt (nm : Option Nat → Sym) (names : Nat → Name) (P compiled : Program)
    (before after : eval.Unfolding) (index : Usize) (changed : Bool) : Prop where
  arena : after.arena = before.arena
  memo : after.memo = .Empty
  dense : DenseProgramAt nm names after.arena after.definitions.deref compiled
  meaning : MeaningEq P compiled
  refused : changed = false → compiled = P ∧ after.definitions = before.definitions
  rewritten : changed = true → ∃ seed : Usize,
    index.val < before.definitions.val.length ∧ seed ≠ index ∧
    P.body (names index.val) = binaryBody (names index.val) (.call (names seed.val)) ∧
    compiled = replaceBody P (names index.val) (linearBody (names index.val) (.call (names seed.val)))

private theorem vec_deref_eq_slice {α : Type} (values : Vec α) : values.deref = values.slice := by
  apply Slice.ext
  simp [Vec.deref, Vec.val]

/-- The checked body edit happens in a fresh fork with an empty memo,
before inferring the alternative’s productivity flags. -/
theorem unfolding_fork_linearized_spec (session : eval.Unfolding) (index : Usize) (P : Program)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P) :
    eval.Unfolding.fork_linearized session index ⦃ changed next =>
      ∃ compiled : Program, ForkAt nm names P compiled session next index changed ⦄ := by
  unfold eval.Unfolding.fork_linearized
  step with unfolding_fork_source_spec session as ⟨fork, hfork⟩
  subst fork
  have hslice : DenseProgramAt nm names session.arena session.definitions.slice P := by
    simpa only [vec_deref_eq_slice] using hd
  step with ClosureCompile.linearize_spec session.definitions index P hslice as ⟨changed, definitions, hr, hc⟩
  cases changed with
  | false =>
    have he := hr rfl
    refine ⟨P, rfl, rfl, ?_, ⟨rfl, fun _ => rfl, fun _ h => h⟩, fun _ => ⟨rfl, he⟩, by simp⟩
    simpa only [he] using hd
  | true =>
    obtain ⟨seed, hbound, hseed, hbody, hdense, hequiv⟩ := hc rfl
    let compiled := replaceBody P (names index.val) (linearBody (names index.val) (.call (names seed.val)))
    refine ⟨compiled, rfl, rfl, ?_, ⟨rfl, fun q => (hequiv q).1, fun q => (hequiv q).2⟩,
      by simp, fun _ => ⟨seed, hbound, hseed, hbody, rfl⟩⟩
    simpa only [vec_deref_eq_slice] using hdense

theorem search_fork_linearized_spec (hnames : Function.Injective names) {P : Program} {q : Rel}
    (state : search.Search) (index : Usize) (hs : SearchAt nm names P q state)
    (hd : DenseProgramAt nm names state.unfolding.arena state.unfolding.definitions.deref P) :
    state.fork_linearized index ⦃ changed next =>
      ∃ compiled : Program, ForkAt nm names P compiled state.unfolding next.unfolding index changed ∧
        SearchAt nm names compiled q next ∧ next.query = state.query ∧ next.depth.val = 0 ⦄ := by
  unfold search.Search.fork_linearized
  step with unfolding_fork_linearized_spec state.unfolding index P hd as ⟨changed, session, compiled, hf⟩
  step with copy_expr_spec state.query as ⟨query, hquery⟩
  subst query
  have hsession : UnfoldingAt nm names compiled session :=
    ⟨hf.arena.symm ▸ hs.unfolding.arena, hf.dense.programAt, hf.memo.symm ▸ MemoAt.empty⟩
  have hq : ExprAt nm names session.arena state.query q := hf.arena.symm ▸ hs.query
  step with search_new_spec hnames session compiled q state.query hsession hq as ⟨next, hn, hu, he, hz⟩
  exact ⟨compiled, hu.symm ▸ hf, hn, he, hz⟩

private theorem config_symbols_transport {P compiled : Program} {config : required_schedule.ScheduledConfig}
    (hsorts : compiled.sorts = P.sorts) (h : ConfigSymbolsAt nm P config) : ConfigSymbolsAt nm compiled config := by
  refine ⟨?_, h.2⟩
  have hb := h.1
  cases he : config.boolean with
  | none => simp [OptimizationPlan.BooleanAt]
  | some boolean => simpa only [OptimizationPlan.BooleanAt, he, hsorts] using hb

private theorem policy_symbols_transport {P compiled : Program} (hsorts : compiled.sorts = P.sorts)
    (selected : required_schedule.Policy) (h : PolicySymbolsAt nm P selected) :
    PolicySymbolsAt nm compiled selected := by
  cases selected with
  | Planned _ | Word _ _ | Preimage _ => exact h
  | Optimized _ => exact config_symbols_transport hsorts h
  | Registry config plans =>
    refine ⟨config_symbols_transport hsorts h.1, ?_⟩
    intro plan hp
    have hs := h.2 plan hp
    cases plan with
    | Alias _ _ | FailureReplay _ _ | Preimage _ | Seedless _ _ => exact hs
    | SingleGuard _ _ _ => simpa only [SearchRegistry.PlanAt, hsorts] using hs

/-- Validation checks the original source. A ready startup always retains
that exact source in the required lane, including when the alternative compiles. -/
theorem start_linearized_spec (hnm : Function.Injective nm) (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (required alternative : required_schedule.Policy) (index : Usize)
    (hs : UnfoldingAt nm names P session) (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hr : Room session.arena (checkBudget P q)) :
    competing_search.CompetingSearch.start_linearized session query required alternative index ⦃ out =>
      match out with
      | .Invalid snapshot => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session snapshot
      | .Ready changed cursor => P.WellFormed q ∧ cursor.slot.val = 0 ∧
          ∃ (compiled : Program) (left right : Lane),
            cursor.required = some left ∧ cursor.alternative = some right ∧
            left.policy = required ∧ right.policy = alternative ∧
            left.search.query = query ∧ right.search.query = query ∧
            left.search.depth.val = 0 ∧ right.search.depth.val = 0 ∧
            ValidationSnapshot nm names P q query session left.search.unfolding ∧
            ForkAt nm names P compiled left.search.unfolding right.search.unfolding index changed ∧
            CursorAtBy nm names (lanePrograms P compiled) q cursor ⦄ := by
  unfold competing_search.CompetingSearch.start_linearized
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts hr as ⟨init, hinit⟩
  cases init with
  | Invalid snapshot =>
    rw [WP.spec_ok]
    exact ⟨fun h => hinit.ready.mpr h, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, hquery, hdepth⟩ := hinit.start
    step with search_fork_linearized_spec hd.injective state index hstate hinit.snapshot.dense
      as ⟨changed, other, compiled, hf, hother, hq', hd'⟩
    have hcursor : CursorAtBy nm names (lanePrograms P compiled) q
        ⟨some ⟨state, required⟩, some ⟨other, alternative⟩, 0#usize⟩ := by
      intro side
      cases side
      · exact ⟨hstate, hrequired⟩
      · exact ⟨hother, policy_symbols_transport hf.meaning.sorts alternative halternative⟩
    exact ⟨hinit.ready.mp trivial, rfl, compiled, ⟨state, required⟩, ⟨other, alternative⟩,
      rfl, rfl, rfl, rfl, hquery, hq'.trans hquery, hdepth, hd', hinit.snapshot, hf, hcursor⟩

/-- The compiled lane can report earlier or take different rounds. Its
publications still denote pairs of the original source, and the required
lane’s private execution stays on that source. -/
theorem audit_linearized (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P compiled : Program} {q : Rel} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List competing_search.Tick}
    (h : MeaningEq P compiled)
    (run : ExecutionBy (nm none) (lanePrograms P compiled) q advice before ticks after)
    (hs : CursorAtBy nm names (lanePrograms P compiled) q before) :
    AuditBy nm names P (lanePrograms P compiled) q advice before ticks after := by
  have hsorts : ∀ side, (lanePrograms P compiled side).sorts = P.sorts := by
    intro side
    cases side
    · rfl
    · exact h.sorts
  have hpairs : ∀ side, (lanePrograms P compiled side).pairs q = P.pairs q := by
    intro side
    cases side
    · rfl
    · exact h.pairs q
  exact audit_by hnm hnames hsorts hpairs run hs

end RwLogVerified.LiveLinearized
