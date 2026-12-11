import RwLogVerified.LivePinned
import RwLogVerified.SearchForkWork
import RwLogVerified.UnionFactor

/-! Optional factoring for the alternative lane of native competing search. -/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.LiveFactored

open RwLogVerified.SourceValidation
open RwLogVerified.RequiredSchedule
open RwLogVerified.LiveCompeting
open RwLogVerified.LiveLinearized (MeaningEq lanePrograms)
open RwLogVerified.SearchForkWork (SourceCopyTrace source_copy_trace)
open competing_search (Side Lane CompetingSearch FactorConfig)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def Declined : union_factor.Report → Prop
  | .Changed _ => False
  | _ => True

structure ForkAt (nm : Option Nat → Sym) (names : Nat → Name) (P compiled : Program)
    (before after : eval.Unfolding) (index : Usize) (side : union_factor.Direction) (cap : Usize)
    (report : union_factor.Report) : Prop where
  arena : UnionFactor.KeptWithin before.arena after.arena
    (UnionFactor.budget before.definitions index.val cap.val)
  memo : after.memo = .Empty
  dense : DenseProgramAt nm names after.arena after.definitions.deref compiled
  meaning : MeaningEq P compiled
  outcome : UnionFactor.FactorAt nm names before.arena after.arena
    before.definitions after.definitions index side cap P report
  fallback : Declined report → compiled = P ∧ after.definitions = before.definitions

private theorem vec_deref_eq_slice {α : Type} (values : Vec α) : values.deref = values.slice := by
  apply Slice.ext
  simp [Vec.deref, Vec.val]

private theorem declined_definitions {before after : store.Store} {definitions next : Vec eval.Expr}
    {index : Usize} {side : union_factor.Direction} {cap : Usize} {P : Program}
    {report : union_factor.Report}
    (h : UnionFactor.FactorAt nm names before after definitions next index side cap P report)
    (declined : Declined report) : next = definitions := by
  cases report with
  | InvalidIndex => exact h.2.1
  | WorkLimit | Unsupported => exact h.1
  | Changed => exact declined.elim

/-- The checked edit affects only the new table. It takes place with an empty
memo, before the new cursor infers productivity on that table. -/
theorem unfolding_fork_factored_spec (session : eval.Unfolding) (index : Usize)
    (side : union_factor.Direction) (cap : Usize) (P : Program)
    (hi : Inv session.arena) (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hr : Room session.arena (UnionFactor.budget session.definitions index.val cap.val)) :
    eval.Unfolding.fork_factored session index side cap ⦃ report next =>
      ∃ compiled : Program, ForkAt nm names P compiled session next index side cap report ⦄ := by
  unfold eval.Unfolding.fork_factored
  step with unfolding_fork_source_spec session as ⟨fork, hfork⟩
  subst fork
  have hslice : DenseProgramAt nm names session.arena session.definitions.slice P := by
    simpa only [vec_deref_eq_slice] using hd
  step with UnionFactor.factor_spec session.arena session.definitions index side cap P hi hslice hr
    as ⟨report, arena, definitions, hkeep, hout⟩
  by_cases hdeclined : Declined report
  · have hdefs := declined_definitions hout hdeclined
    refine ⟨P, hkeep, rfl, ?_, ⟨rfl, fun _ => rfl, fun _ h => h⟩, hout, fun _ => ⟨rfl, hdefs⟩⟩
    simpa only [hdefs] using hd.extends hkeep.extends
  · cases report with
    | InvalidIndex | WorkLimit | Unsupported => exact (hdeclined trivial).elim
    | Changed checked =>
      have hchanged := hout
      obtain ⟨_, _, compiled, _, _, _, _, _, _, hdense, hsorts, hequiv⟩ := hchanged
      refine ⟨compiled, hkeep, rfl, ?_, ⟨hsorts, fun q => (hequiv q).1, fun q => (hequiv q).2⟩, hout, ?_⟩
      · simpa only [vec_deref_eq_slice] using hdense
      · exact fun impossible => impossible.elim

theorem search_fork_factored_spec (hnames : Function.Injective names) {P : Program} {q : Rel}
    (state : search.Search) (index : Usize) (side : union_factor.Direction) (cap : Usize)
    (hs : SearchAt nm names P q state)
    (hd : DenseProgramAt nm names state.unfolding.arena state.unfolding.definitions.deref P)
    (hr : Room state.unfolding.arena (UnionFactor.budget state.unfolding.definitions index.val cap.val)) :
    state.fork_factored index side cap ⦃ report next =>
      ∃ compiled : Program, ForkAt nm names P compiled state.unfolding next.unfolding index side cap report ∧
        SearchAt nm names compiled q next ∧ next.query = state.query ∧ next.depth.val = 0 ∧
        SourceCopyTrace state.unfolding state.query ⦄ := by
  unfold search.Search.fork_factored
  step with unfolding_fork_factored_spec state.unfolding index side cap P hs.unfolding.arena hd hr
    as ⟨report, session, compiled, hf⟩
  step with copy_expr_spec state.query as ⟨query, hquery⟩
  subst query
  have hsession : UnfoldingAt nm names compiled session :=
    ⟨hf.arena.inv, hf.dense.programAt, hf.memo.symm ▸ MemoAt.empty⟩
  have hq : ExprAt nm names session.arena state.query q := hs.query.extends hf.arena.extends
  step with search_new_spec hnames session compiled q state.query hsession hq as ⟨next, hn, hu, he, hz⟩
  exact ⟨compiled, hu.symm ▸ hf, hn, he, hz, source_copy_trace state.unfolding state.query⟩

def budget (P : Program) (q : Rel) (session : eval.Unfolding) (config : FactorConfig) : Nat :=
  checkBudget P q + UnionFactor.budget session.definitions config.definition.val config.node_cap.val

private theorem place_required (left right : Lane) :
    competing_search.place .Required (some left) (some right) 0#usize =
      ok (⟨some left, some right, 0#usize⟩ : CompetingSearch) := rfl

/-- Startup puts the actual checked original cursor into the required lane. -/
theorem start_factored_ready_eq (session : eval.Unfolding) (query : eval.Expr)
    (required alternative : required_schedule.Policy) (config : FactorConfig)
    (original other : search.Search) (report : union_factor.Report)
    (checked : search.Search.new_checked session query = ok (.Ready original))
    (forked : original.fork_factored config.definition config.direction config.node_cap = ok (report, other)) :
    CompetingSearch.start_factored session query required alternative config =
      ok (.Ready report ⟨some ⟨original, required⟩, some ⟨other, alternative⟩, 0#usize⟩) := by
  simp only [competing_search.CompetingSearch.start_factored, checked, forked, place_required, bind_ok]
  rfl

/-- Start a fresh checked alternative while retaining the original cursor and
its policy. The validation charge belongs to the original source and the
optional comparison charge is incurred only in the alternate arena. -/
theorem start_factored_spec (hnm : Function.Injective nm) (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (required alternative : required_schedule.Policy) (config : FactorConfig)
    (hs : UnfoldingAt nm names P session) (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hr : Room session.arena (budget P q session config)) :
    CompetingSearch.start_factored session query required alternative config ⦃ out =>
      match out with
      | .Invalid snapshot => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session snapshot
      | .Ready report cursor => P.WellFormed q ∧
          ∃ (compiled : Program) (left right : Lane),
            cursor.required = some left ∧ cursor.alternative = some right ∧
            left.policy = required ∧ right.policy = alternative ∧
            left.search.query = query ∧ right.search.query = query ∧
            ValidationSnapshot nm names P q query session left.search.unfolding ∧
            ForkAt nm names P compiled left.search.unfolding right.search.unfolding
              config.definition config.direction config.node_cap report ∧
            right.search.depth.val = 0 ∧ SourceCopyTrace left.search.unfolding query ∧
            LivePinned.PinnedStartAt nm names P (lanePrograms P compiled) q cursor ⦄ := by
  unfold competing_search.CompetingSearch.start_factored
  have hroomValidation : Room session.arena (checkBudget P q) := hr.mono (Nat.le_add_right ..)
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts hroomValidation
    as ⟨init, hinit⟩
  cases init with
  | Invalid snapshot =>
    rw [WP.spec_ok]
    exact ⟨fun h => hinit.ready.mpr h, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, hquery, hdepth⟩ := hinit.start
    have hvalidation : ValidationSnapshot nm names P q query session state.unfolding := hinit.snapshot
    have hroomFactor : Room state.unfolding.arena
        (UnionFactor.budget state.unfolding.definitions config.definition.val config.node_cap.val) := by
      rw [hvalidation.definitions]
      have ht := hvalidation.ticks
      unfold budget Room at hr
      unfold Room
      omega
    step with search_fork_factored_spec hd.injective state config.definition config.direction config.node_cap
      hstate hvalidation.dense hroomFactor as ⟨report, other, compiled, hf, hother, hq', hd', hcopy⟩
    rw [place_required, bind_ok, WP.spec_ok]
    have hcursor : CursorAtBy nm names (lanePrograms P compiled) q
        ⟨some ⟨state, required⟩, some ⟨other, alternative⟩, 0#usize⟩ := by
      intro side
      cases side
      · exact ⟨hstate, hrequired⟩
      · exact ⟨hother, LiveLinearized.policy_symbols_transport hf.meaning.sorts alternative halternative⟩
    have hsorts' : ∀ side, (lanePrograms P compiled side).sorts = P.sorts := by
      intro side
      cases side
      · rfl
      · exact hf.meaning.sorts
    have hpairs : ∀ side, (lanePrograms P compiled side).pairs q = P.pairs q := by
      intro side
      cases side
      · rfl
      · exact hf.meaning.pairs q
    have hprotected : LivePinned.PinnedStartAt nm names P (lanePrograms P compiled) q
        ⟨some ⟨state, required⟩, some ⟨other, alternative⟩, 0#usize⟩ :=
      ⟨hsorts', hpairs, rfl, hcursor, rfl, ⟨state, required⟩, rfl, hdepth⟩
    exact ⟨hinit.ready.mp trivial, compiled, ⟨state, required⟩, ⟨other, alternative⟩,
      rfl, rfl, rfl, rfl, hquery, hq'.trans hquery, hvalidation, hf, hd', hquery ▸ hcopy, hprotected⟩

/-- Under arbitrary advice, every public completion is exact for the
original program. The required projection is its exact standalone native
trace. The alternative is checked solely through its source meaning. -/
theorem audit_required (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P compiled : Program} {q : Rel} {advice : Nat → Side} {before after : CompetingSearch}
    {ticks : List competing_search.Tick}
    (start : LivePinned.PinnedStartAt nm names P (lanePrograms P compiled) q before)
    (run : ExecutionBy (nm none) (lanePrograms P compiled) q advice before ticks after)
    (arena : store.Store) :
    (⋃ packet ∈ reports ticks, packet.2.pairs nm P) ⊆ P.pairs q ∧
      (∀ packet ∈ reports ticks, packet.2.isComplete → packet.2.pairs nm P = P.pairs q) ∧
      runLane (nm none) P q arena (eventsFor .Required ticks).length (lane before .Required) =
        ok (eventsFor .Required ticks) := by
  have h := audit_by hnm hnames start.sorts start.pairs run start.cursor
  exact ⟨Audit.public_union_sound h, fun packet hm hc => (h.sound packet hm).2 hc,
    Audit.standalone_reports h .Required arena⟩

end RwLogVerified.LiveFactored
