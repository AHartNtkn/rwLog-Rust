import RwLogVerified.ConverseSchedule
import RwLogVerified.LivePinned

/-! Bounded canonical startup and symmetric requested views. -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified.CanonicalFacing

open ConverseSchedule
open RwLogVerified.RequiredSchedule (ScheduledAt PolicySymbolsAt)
open competing_search (Side CompetingSearch Turn Tick)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def opposite : Orientation → Orientation
  | .Forward => .Converse
  | .Converse => .Forward

@[simp] theorem opposite_twice (orientation : Orientation) : opposite (opposite orientation) = orientation := by
  cases orientation <;> rfl

theorem opposite_eq (orientation : Orientation) : converse_start.opposite orientation = ok (opposite orientation) := by
  cases orientation <;> rw [converse_start.opposite] <;> rfl

def exprCore : eval.Expr → eval.Expr
  | .Conv body => exprCore body
  | query => query

def exprLeading : eval.Expr → Nat
  | .Conv body => exprLeading body + 1
  | _ => 0

def exprFacing : eval.Expr → Orientation
  | .Conv body => opposite (exprFacing body)
  | _ => .Forward

def sourceCore : Rel → Rel
  | .conv body => sourceCore body
  | query => query

def sourceLeading : Rel → Nat
  | .conv body => sourceLeading body + 1
  | _ => 0

def sourceFacing : Rel → Orientation
  | .conv body => opposite (sourceFacing body)
  | _ => .Forward

/-- Count the tested constructors, including the terminal shape check, and
the wrappers consumed by the second pass. They are distinct from arena work. -/
def scanChecks (query : eval.Expr) (cap : Nat) : Nat := min (exprLeading query) cap + 1

def peeledWrappers (query : eval.Expr) (cap : Nat) : Nat :=
  if exprLeading query ≤ cap then exprLeading query else 0

theorem source_core_at {arena : store.Store} {query : eval.Expr} {q : Rel}
    (h : ExprAt nm names arena query q) :
    ExprAt nm names arena (exprCore query) (sourceCore q) ∧
      exprLeading query = sourceLeading q ∧ exprFacing query = sourceFacing q := by
  induction h with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | span h => exact ⟨.span h, rfl, rfl⟩
  | call i => exact ⟨.call i, rfl, rfl⟩
  | or hl hr => exact ⟨.or hl hr, rfl, rfl⟩
  | seq hl hr => exact ⟨.seq hl hr, rfl, rfl⟩
  | and hl hr => exact ⟨.and hl hr, rfl, rfl⟩
  | conv h ih => exact ⟨ih.1, congrArg (· + 1) ih.2.1, congrArg opposite ih.2.2⟩

theorem source_pairs_facing (P : Program) (q : Rel) :
    P.pairs q = orientedRelation (P.pairs (sourceCore q)) (sourceFacing q) := by
  induction q with
  | zero | span | call | and | or | seq => rfl
  | conv body ih =>
    change (P.pairs body).inv =
      orientedRelation (P.pairs (sourceCore body)) (opposite (sourceFacing body))
    rw [ih]
    cases sourceFacing body <;> rfl

theorem source_pairs_opposite (P : Program) (q : Rel) :
    P.pairs (.conv q) = orientedRelation (P.pairs (sourceCore q)) (opposite (sourceFacing q)) :=
  source_pairs_facing P (.conv q)

private def scanPost (query : eval.Expr) (cap : Usize) : Option (Usize × Orientation) → Prop
  | none => cap.val < exprLeading query
  | some (count, facing) => count.val = exprLeading query ∧ facing = exprFacing query ∧ exprLeading query ≤ cap.val

theorem scan_spec (query : eval.Expr) (cap : Usize) :
    converse_start.scan query cap ⦃ scanPost query cap ⦄ := by
  induction query generalizing cap with
  | Zero | Span | Call | Or | Seq | And =>
    rw [converse_start.scan, WP.spec_ok]
    exact ⟨rfl, rfl, Nat.zero_le _⟩
  | Conv child ih =>
    rw [converse_start.scan]
    by_cases hzero : cap = 0#usize
    · rw [ite_eq_left hzero, WP.spec_ok]
      simp [scanPost, exprLeading, hzero]
    · rw [ite_eq_right hzero]
      have hpos : 0 < cap.val := by scalar_tac
      step with Usize.sub_spec (x := cap) (y := 1#usize) (by scalar_tac) as ⟨left, hleft⟩
      step with ih left as ⟨result, hresult⟩
      cases result with
      | none =>
        change left.val < exprLeading child at hresult
        rw [WP.spec_ok]
        dsimp only [scanPost, exprLeading]
        omega
      | some pair =>
        obtain ⟨count, facing⟩ := pair
        obtain ⟨hc, hf, hcap⟩ := hresult
        dsimp only
        step with Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        rw [opposite_eq, bind_ok, WP.spec_ok]
        exact ⟨by dsimp only [exprLeading]; omega, congrArg opposite hf, by dsimp only [exprLeading]; omega⟩

theorem peel_spec (query : eval.Expr) (count : Usize) (hcount : count.val = exprLeading query) :
    converse_start.peel query count ⦃ canonical => canonical = exprCore query ⦄ := by
  induction query generalizing count with
  | Zero | Span | Call | Or | Seq | And =>
    simp only [exprLeading] at hcount
    have hzero : count = 0#usize := by scalar_tac
    rw [converse_start.peel, ite_eq_left hzero, WP.spec_ok]
    rfl
  | Conv child ih =>
    have hp : 0 < count.val := by simp [hcount, exprLeading]
    have hne : count ≠ 0#usize := by scalar_tac
    rw [converse_start.peel, ite_eq_right hne]
    step with Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
    have he : next.val = exprLeading child := by simp only [exprLeading] at hcount; omega
    exact ih next he

def PreparedAt (query : eval.Expr) (cap : Usize) : converse_start.Prepared → Prop
  | .Cap original checked => original = query ∧ checked = cap ∧ cap.val < exprLeading query
  | .Ready canonical facing stripped =>
      canonical = exprCore query ∧ facing = exprFacing query ∧
      stripped.val = exprLeading query ∧ exprLeading query ≤ cap.val

theorem prepare_spec (query : eval.Expr) (cap : Usize) :
    converse_start.prepare query cap ⦃ PreparedAt query cap ⦄ := by
  unfold converse_start.prepare
  step with scan_spec query cap as ⟨result, hr⟩
  cases result with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl, hr⟩
  | some pair =>
    obtain ⟨count, facing⟩ := pair
    obtain ⟨hc, hf, hb⟩ := hr
    dsimp only
    step with peel_spec query count hc as ⟨out, he⟩
    exact ⟨he, hf, hc, hb⟩

private theorem resultOfSpec {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis error cont => exact (WP.spec_vis error cont |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem prepare_ready (query : eval.Expr) (cap : Usize) (hcap : exprLeading query ≤ cap.val) :
    ∃ stripped : Usize, stripped.val = exprLeading query ∧
      converse_start.prepare query cap = ok (.Ready (exprCore query) (exprFacing query) stripped) := by
  obtain ⟨out, hn, hp⟩ := resultOfSpec (prepare_spec query cap)
  cases out with
  | Cap =>
    have hlt : cap.val < exprLeading query := hp.2.2
    exact (Nat.not_lt_of_ge hcap hlt).elim
  | Ready canonical facing count =>
    exact ⟨count, hp.2.2.1, by rw [← hp.1, ← hp.2.1]; exact hn⟩

theorem prepare_cap (query : eval.Expr) (cap : Usize) (hcap : cap.val < exprLeading query) :
    converse_start.prepare query cap = ok (.Cap query cap) := by
  obtain ⟨out, hn, hp⟩ := resultOfSpec (prepare_spec query cap)
  cases out with
  | Ready =>
    have hb : exprLeading query ≤ cap.val := hp.2.2.2
    exact (Nat.not_le_of_lt hcap hb).elim
  | Cap original checked => rw [hp.1, hp.2.1] at hn; exact hn

/-- A syntactic converse adds one preflight check and one peel. On success
its underlying expression is exactly the same, while its facing is opposite. -/
theorem paired_prepare (query : eval.Expr) (cap : Usize) (hcap : exprLeading query + 1 ≤ cap.val) :
    ∃ front back : Usize, front.val = exprLeading query ∧ back.val = front.val + 1 ∧
      converse_start.prepare query cap = ok (.Ready (exprCore query) (exprFacing query) front) ∧
      converse_start.prepare (.Conv query) cap = ok (.Ready (exprCore query) (opposite (exprFacing query)) back) ∧
      scanChecks (.Conv query) cap.val = scanChecks query cap.val + 1 ∧
      peeledWrappers (.Conv query) cap.val = peeledWrappers query cap.val + 1 := by
  have hb : exprLeading query ≤ cap.val := by omega
  obtain ⟨front, hf, hfront⟩ := prepare_ready query cap hb
  obtain ⟨back, hd, hback⟩ := prepare_ready (.Conv query) cap hcap
  refine ⟨front, back, hf, by simpa only [exprLeading, hf] using hd, hfront, hback, ?_, ?_⟩
  · simp [scanChecks, exprLeading, Nat.min_eq_left hcap, Nat.min_eq_left hb]
  · simp [peeledWrappers, exprLeading, hcap, hb]

private theorem structural_core (P : Program) (q : Rel) : Validation.structural P (sourceCore q) = Validation.structural P q := by
  induction q with
  | zero | span | call | and | or | seq => rfl
  | conv body ih => exact ih

theorem wellFormed_core (P : Program) (q : Rel) : P.WellFormed (sourceCore q) ↔ P.WellFormed q := by
  rw [Validation.wellFormed_iff, Validation.wellFormed_iff, structural_core]

def scheduledFacing (facing : Orientation) (stripped : Usize) : required_schedule.Init → converse_start.ScheduledInit
  | .Ready cursor => .Ready ⟨cursor, facing, stripped⟩
  | .Invalid snapshot => .Invalid snapshot facing stripped

def liveFacing (facing : Orientation) (stripped : Usize) : competing_search.Init → converse_start.LiveInit
  | .Ready cursor => .Ready ⟨cursor, facing, stripped⟩
  | .Invalid snapshot => .Invalid snapshot facing stripped

private theorem scheduled_start_eq (source : eval.Unfolding) (query canonical : eval.Expr)
    (policy : required_schedule.Policy) (mode : required_schedule.PreviewMode) (cap stripped : Usize)
    (facing : Orientation) (h : converse_start.prepare query cap = ok (.Ready canonical facing stripped)) :
    converse_start.start_scheduled source query policy mode cap = (do
      let init ← required_schedule.ScheduledSearch.start source canonical policy mode
      ok (scheduledFacing facing stripped init)) := by
  simp only [converse_start.start_scheduled, h, bind_ok]
  congr 1
  funext init
  cases init <;> rfl

private theorem live_start_eq (source : eval.Unfolding) (query canonical : eval.Expr)
    (required alternative : required_schedule.Policy) (cap stripped : Usize) (facing : Orientation)
    (h : converse_start.prepare query cap = ok (.Ready canonical facing stripped)) :
    converse_start.start_live source query required alternative cap = (do
      let init ← CompetingSearch.start source canonical required alternative
      ok (liveFacing facing stripped init)) := by
  simp only [converse_start.start_live, h, bind_ok]
  congr 1
  funext init
  cases init <;> rfl

theorem start_scheduled_cap (source : eval.Unfolding) (query : eval.Expr)
    (policy : required_schedule.Policy) (mode : required_schedule.PreviewMode)
    (cap : Usize) (hcap : cap.val < exprLeading query) :
    converse_start.start_scheduled source query policy mode cap = ok (.Cap source query policy mode cap) := by
  simp only [converse_start.start_scheduled, prepare_cap query cap hcap, bind_ok]

theorem start_live_cap (source : eval.Unfolding) (query : eval.Expr)
    (required alternative : required_schedule.Policy)
    (cap : Usize) (hcap : cap.val < exprLeading query) :
    converse_start.start_live source query required alternative cap = ok (.Cap source query required alternative cap) := by
  simp only [converse_start.start_live, prepare_cap query cap hcap, bind_ok]

/-- Matched scheduled requests do the same source validation and create the
same canonical cursor. The orientation and preprocessing charge are separate
from the shared scheduler result. -/
theorem paired_scheduled_start (source : eval.Unfolding) (query : eval.Expr)
    (policy : required_schedule.Policy) (mode : required_schedule.PreviewMode) (cap : Usize)
    (hcap : exprLeading query + 1 ≤ cap.val) :
    ∃ left right : Usize, left.val = exprLeading query ∧ right.val = left.val + 1 ∧
      converse_start.start_scheduled source query policy mode cap = (do
        let init ← required_schedule.ScheduledSearch.start source (exprCore query) policy mode
        ok (scheduledFacing (exprFacing query) left init)) ∧
      converse_start.start_scheduled source (.Conv query) policy mode cap = (do
        let init ← required_schedule.ScheduledSearch.start source (exprCore query) policy mode
        ok (scheduledFacing (opposite (exprFacing query)) right init)) := by
  obtain ⟨left, right, hl, hr, hf, hb, _, _⟩ := paired_prepare query cap hcap
  exact ⟨left, right, hl, hr, scheduled_start_eq _ _ _ _ _ _ _ _ hf, scheduled_start_eq _ _ _ _ _ _ _ _ hb⟩

theorem paired_live_start (source : eval.Unfolding) (query : eval.Expr)
    (required alternative : required_schedule.Policy) (cap : Usize) (hcap : exprLeading query + 1 ≤ cap.val) :
    ∃ left right : Usize, left.val = exprLeading query ∧ right.val = left.val + 1 ∧
      converse_start.start_live source query required alternative cap = (do
        let init ← CompetingSearch.start source (exprCore query) required alternative
        ok (liveFacing (exprFacing query) left init)) ∧
      converse_start.start_live source (.Conv query) required alternative cap = (do
        let init ← CompetingSearch.start source (exprCore query) required alternative
        ok (liveFacing (opposite (exprFacing query)) right init)) := by
  obtain ⟨left, right, hl, hr, hf, hb, _, _⟩ := paired_prepare query cap hcap
  exact ⟨left, right, hl, hr, live_start_eq _ _ _ _ _ _ _ _ hf, live_start_eq _ _ _ _ _ _ _ _ hb⟩

theorem paired_live_ready (source : eval.Unfolding) (query : eval.Expr)
    (required alternative : required_schedule.Policy) (cap : Usize) (hcap : exprLeading query + 1 ≤ cap.val)
    (cursor : CompetingSearch)
    (checked : CompetingSearch.start source (exprCore query) required alternative = ok (.Ready cursor)) :
    ∃ left right : converse_start.Live,
      converse_start.start_live source query required alternative cap = ok (.Ready left) ∧
      converse_start.start_live source (.Conv query) required alternative cap = ok (.Ready right) ∧
      left.cursor = cursor ∧ right.cursor = cursor ∧ left.facing = exprFacing query ∧
      right.facing = opposite left.facing ∧ left.stripped.val = exprLeading query ∧
      right.stripped.val = left.stripped.val + 1 := by
  obtain ⟨l, r, hl, hr, hleft, hright⟩ := paired_live_start source query required alternative cap hcap
  exact ⟨⟨cursor, exprFacing query, l⟩, ⟨cursor, opposite (exprFacing query), r⟩,
    by rw [hleft, checked, Aeneas.Std.bind_ok]; rfl,
    by rw [hright, checked, Aeneas.Std.bind_ok]; rfl, rfl, rfl, rfl, rfl, hl, hr⟩

theorem start_scheduled_spec (hnm : Function.Injective nm) (source : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (policy : required_schedule.Policy) (mode : required_schedule.PreviewMode) (cap : Usize)
    (hs : UnfoldingAt nm names P source) (hd : SourceValidation.DenseProgramAt nm names source.arena source.definitions.deref P)
    (hq : ExprAt nm names source.arena query q) (hsorts : P.sorts.WellFormed)
    (hcap : exprLeading query ≤ cap.val) (hroom : Room source.arena (SourceValidation.checkBudget P (sourceCore q))) :
    converse_start.start_scheduled source query policy mode cap ⦃ init =>
      match init with
      | .Cap .. => False
      | .Invalid snapshot facing stripped =>
        ¬ P.WellFormed q ∧ facing = sourceFacing q ∧ stripped.val = sourceLeading q ∧
        ValidationSnapshot nm names P (sourceCore q) (exprCore query) source snapshot
      | .Ready state =>
        P.WellFormed q ∧ state.facing = sourceFacing q ∧ state.stripped.val = sourceLeading q ∧
        ScheduledAt nm names P (sourceCore q) state.cursor ∧ state.cursor.slot.val = 0 ∧
        state.cursor.required.depth.val = 0 ∧ state.cursor.policy = policy ∧ state.cursor.preview.mode = mode ⦄ := by
  obtain ⟨hc, hl, hf⟩ := source_core_at hq
  obtain ⟨count, hcount, hprepared⟩ := prepare_ready query cap hcap
  rw [scheduled_start_eq source query (exprCore query) policy mode cap count (exprFacing query) hprepared]
  step with RequiredSchedule.checked_start_spec hnm source P (sourceCore q) (exprCore query) policy mode hs hd hc hroom
    as ⟨init, hsnapshot, hadmitted, hcursor⟩
  cases init with
  | Invalid snapshot =>
    refine ⟨?_, hf, hcount.trans hl, hsnapshot⟩
    intro hw
    exact hadmitted.mpr ((Validation.wellFormed_iff _ _).mp ((wellFormed_core P q).mpr hw)).1
  | Ready cursor =>
    have hw := (Validation.wellFormed_iff P (sourceCore q)).mpr ⟨hadmitted.mp trivial, hsorts⟩
    exact ⟨(wellFormed_core P q).mp hw, hf, hcount.trans hl, hcursor⟩

theorem start_live_spec (hnm : Function.Injective nm) (source : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (required alternative : required_schedule.Policy) (cap : Usize)
    (hs : UnfoldingAt nm names P source) (hd : SourceValidation.DenseProgramAt nm names source.arena source.definitions.deref P)
    (hq : ExprAt nm names source.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hcap : exprLeading query ≤ cap.val) (hroom : Room source.arena (SourceValidation.checkBudget P (sourceCore q))) :
    converse_start.start_live source query required alternative cap ⦃ init =>
      match init with
      | .Cap .. => False
      | .Invalid snapshot facing stripped =>
        ¬ P.WellFormed q ∧ facing = sourceFacing q ∧ stripped.val = sourceLeading q ∧
        ValidationSnapshot nm names P (sourceCore q) (exprCore query) source snapshot
      | .Ready state =>
        P.WellFormed q ∧ state.facing = sourceFacing q ∧ state.stripped.val = sourceLeading q ∧
        LivePinned.PinnedStartAt nm names P (fun _ => P) (sourceCore q) state.cursor ⦄ := by
  obtain ⟨hc, hl, hf⟩ := source_core_at hq
  obtain ⟨count, hcount, hprepared⟩ := prepare_ready query cap hcap
  rw [live_start_eq source query (exprCore query) required alternative cap count (exprFacing query) hprepared]
  step with LivePinned.start_pinned_spec hnm source P (sourceCore q) (exprCore query) required alternative hs hd hc hsorts
    hrequired halternative hroom as ⟨init, hinit⟩
  cases init with
  | Invalid snapshot => exact ⟨fun h => hinit.1 ((wellFormed_core P q).mpr h), hf, hcount.trans hl, hinit.2⟩
  | Ready cursor => exact ⟨(wellFormed_core P q).mp hinit.1, hf, hcount.trans hl, hinit.2⟩

theorem observe_scheduled_eq (state : converse_start.Scheduled) (slots : Usize) :
    state.observe slots = (do
      let trace ← required_schedule_trace.observe state.cursor slots
      ok (trace, orientTrace trace state.facing, orientTrace trace (opposite state.facing))) := by
  simp only [converse_start.Scheduled.observe, opposite_eq, converse_schedule.Batch.run, batch_read_eq,
    converse_schedule.Batch.into_trace, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]

/-- Only the views exchange positions. The trace retains the exact canonical
cursor, intermediate reports, and terminal arena for both requests. -/
theorem paired_scheduled_observe (left right : converse_start.Scheduled) (slots : Usize)
    (hcursor : left.cursor = right.cursor) (hfacing : right.facing = opposite left.facing) :
    right.observe slots = (do
      let (trace, requested, other) ← left.observe slots
      ok (trace, other, requested)) := by
  rw [observe_scheduled_eq, observe_scheduled_eq, ← hcursor, hfacing, opposite_twice]
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rfl

def orientTurn (turn : Turn) (facing : Orientation) : converse_start.LiveView :=
  match turn with
  | .Emitted side depth answers _ => .Emitted side depth (orientAnswers answers facing)
  | .Complete side depth answers _ _ => .Complete side depth (orientAnswers answers facing)
  | .DepthLimit side depth answers _ _ => .DepthLimit side depth (orientAnswers answers facing)
  | .Idle side _ => .Idle side
  | .Exhausted _ => .Exhausted
  | .SlotLimit _ => .SlotLimit

theorem read_turn_eq (turn : Turn) (facing : Orientation) :
    converse_start.read_turn turn facing = ok (orientTurn turn facing) := by
  cases turn <;> simp [converse_start.read_turn, orientTurn, read_answers_eq]

theorem observe_live_eq (cursor : CompetingSearch) (advice : Side) (facing : Orientation) :
    converse_start.observe_live cursor advice facing = (do
      let tick ← cursor.tick advice
      ok (tick, orientTurn tick.turn facing, orientTurn tick.turn (opposite facing))) := by
  simp only [converse_start.observe_live, read_turn_eq, opposite_eq, bind_ok]

theorem paired_live_tick (left right : converse_start.Live) (adviceLeft adviceRight : Side)
    (hcursor : left.cursor = right.cursor) (hface : right.facing = opposite left.facing)
    (hadvice : adviceLeft = adviceRight) :
    converse_start.observe_live right.cursor adviceRight right.facing = (do
      let (tick, shown, other) ← converse_start.observe_live left.cursor adviceLeft left.facing
      ok (tick, other, shown)) := by
  rw [observe_live_eq, observe_live_eq, ← hcursor, ← hadvice, hface, opposite_twice]
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rfl

def liveViewCells : converse_start.LiveView → Nat
  | .Emitted _ _ answers | .Complete _ _ answers | .DepthLimit _ _ answers => 1 + answerCells answers
  | .Idle _ | .Exhausted | .SlotLimit => 1

theorem orientTurn_cells (turn : Turn) (facing : Orientation) :
    liveViewCells (orientTurn turn facing) = liveViewCells (orientTurn turn (opposite facing)) := by
  cases turn <;> simp [orientTurn, liveViewCells]

/-- Exact coupled native ticks give the same canonical scheduler, lane arenas,
and private state for every prefix. Facing influences only readout. -/
theorem paired_live_prefix (left right : converse_start.Live) (adviceLeft adviceRight : Nat → Side)
    (slots : Nat) (hcursor : left.cursor = right.cursor) (hface : right.facing = opposite left.facing)
    (hadvice : ∀ slot, adviceLeft slot = adviceRight slot) :
    (do
      let (ticks, after) ← LivePinned.observe adviceRight right.cursor slots
      ok (ticks, after, ticks.map (fun t : Tick => orientTurn t.turn right.facing),
        ticks.map (fun t : Tick => orientTurn t.turn (opposite right.facing)))) =
    (do
      let (ticks, after) ← LivePinned.observe adviceLeft left.cursor slots
      ok (ticks, after, ticks.map (fun t : Tick => orientTurn t.turn (opposite left.facing)),
        ticks.map (fun t : Tick => orientTurn t.turn left.facing))) := by
  rw [← hcursor, ← funext hadvice, hface, opposite_twice]
  rfl

/-- The paired native batch keeps exact completion in each source orientation.
The count of retained report cells is the same for the two readouts. -/
theorem observe_scheduled_source (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : converse_start.Scheduled) (slots : Usize)
    (hfacing : state.facing = sourceFacing q) (hs : ScheduledAt nm names P (sourceCore q) state.cursor)
    (hpolicy : PolicySymbolsAt nm P state.cursor.policy)
    (hdepth : state.cursor.required.depth.val +
      RequiredScheduleTrace.availableVisits state.cursor.slot.val slots.val ≤ Usize.max + 1)
    (hroom : Room state.cursor.required.unfolding.arena
      (RequiredScheduleTrace.arenaBudget (nm none) P (sourceCore q) state.cursor slots.val)) :
    state.observe slots ⦃ trace requested mirrored =>
      RequiredScheduleTrace.PrefixCorrect nm names P (sourceCore q) state.cursor slots.val trace ∧
      viewCells requested = canonicalCells trace ∧ viewCells mirrored = canonicalCells trace ∧
      (∀ depth raw unfolding, RequiredScheduleTrace.finalReport trace = some (.Complete depth raw unfolding) →
        viewFinal requested = some (depth, orientAnswers raw state.facing) ∧
        viewFinal mirrored = some (depth, orientAnswers raw (opposite state.facing)) ∧
        rustAnswerPairs nm unfolding.arena P.sorts.interp (orientAnswers raw state.facing) = P.pairs q ∧
        rustAnswerPairs nm unfolding.arena P.sorts.interp (orientAnswers raw (opposite state.facing)) =
          P.pairs (.conv q)) ⦄ := by
  obtain ⟨trace, htrace, hp⟩ := resultOfSpec
    (RequiredScheduleTrace.observe_spec hnm hnames state.cursor slots hs hpolicy hdepth hroom)
  have hrequested := source_observation_spec hnm hnames state.cursor slots state.facing
    hs hpolicy hdepth hroom
  have hmirrored := source_observation_spec hnm hnames state.cursor slots (opposite state.facing)
    hs hpolicy hdepth hroom
  rw [observe_scheduled_eq, htrace, Aeneas.Std.bind_ok, WP.spec_ok]
  rw [readWithTrace_eq, htrace, Aeneas.Std.bind_ok, WP.spec_ok] at hrequested hmirrored
  refine ⟨hp, hrequested.2.1, hmirrored.2.1, ?_⟩
  intro depth raw unfolding hfinal
  obtain ⟨hf, hpairs⟩ := hrequested.2.2 depth raw unfolding hfinal
  obtain ⟨hm, hother⟩ := hmirrored.2.2 depth raw unfolding hfinal
  refine ⟨hf, hm, ?_, ?_⟩
  · rw [hpairs, oriented_query_pairs, hfacing, ← source_pairs_facing P q]
  · rw [hother, oriented_query_pairs, hfacing, ← source_pairs_opposite P q]

def liveReport : converse_start.LiveView → Option (Side × Usize × eval.Answers)
  | .Emitted side depth answers | .Complete side depth answers | .DepthLimit side depth answers =>
    some (side, depth, answers)
  | .Idle _ | .Exhausted | .SlotLimit => none

theorem orientTurn_publication {turn : Turn} {side : Side} {event : SearchStep}
    (h : turn.publication = some (side, event)) (facing : Orientation) :
    liveReport (orientTurn turn facing) = some (side, event.depth, orientAnswers event.answers facing) := by
  cases turn with
  | Emitted picked depth answers next =>
    cases hl : LiveCompeting.lane next picked with
    | none => simp [Turn.publication, hl] at h
    | some live =>
      simp only [Turn.publication, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | Complete | DepthLimit =>
    simp only [Turn.publication, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | Idle | Exhausted | SlotLimit => simp [Turn.publication] at h

def facedEventPairs (nm : Option Nat → Sym) (P : Program) (event : SearchStep) (facing : Orientation) : PRel :=
  rustAnswerPairs nm event.unfolding.arena P.sorts.interp (orientAnswers event.answers facing)

private theorem facing_sound {P : Program} {q : Rel} {event : SearchStep} (facing : Orientation)
    (h : event.pairs nm P ⊆ P.pairs q) :
    facedEventPairs nm P event facing ⊆ orientedRelation (P.pairs q) facing := by
  rw [facedEventPairs, orientAnswers_pairs]
  cases facing
  · exact h
  · exact fun pair hp => h hp

private theorem facing_exact {P : Program} {q : Rel} {event : SearchStep} (facing : Orientation)
    (h : event.pairs nm P = P.pairs q) :
    facedEventPairs nm P event facing = orientedRelation (P.pairs q) facing := by
  rw [facedEventPairs, orientAnswers_pairs]
  exact congrArg (fun pairs => orientedRelation pairs facing) h

/-- A native live tick carries the untouched canonical observation and both
oriented views. Exact completion and its witness arena stay valid when facing
either the initial source query or its syntactic converse. -/
theorem observe_live_source (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (cursor : CompetingSearch) (advice : Side) (facing : Orientation)
    (hfacing : facing = sourceFacing q) (hs : LiveCompeting.CursorAt nm names P (sourceCore q) cursor)
    (hroom : LiveCompeting.CanAdvance (nm none) P (sourceCore q)
      (LiveCompeting.lane cursor (LiveCompeting.choose advice cursor.slot.val))) :
    converse_start.observe_live cursor advice facing ⦃ tick requested mirrored =>
      LiveCompeting.TickAt nm names P (sourceCore q) cursor advice tick ∧
      liveViewCells requested = liveViewCells mirrored ∧
      (∀ side event, tick.turn.publication = some (side, event) →
        liveReport requested = some (side, event.depth, orientAnswers event.answers facing) ∧
        liveReport mirrored = some (side, event.depth, orientAnswers event.answers (opposite facing)) ∧
        facedEventPairs nm P event facing ⊆ P.pairs q ∧
        facedEventPairs nm P event (opposite facing) ⊆ P.pairs (.conv q) ∧
        (event.isComplete → facedEventPairs nm P event facing = P.pairs q ∧
          facedEventPairs nm P event (opposite facing) = P.pairs (.conv q))) ⦄ := by
  rw [observe_live_eq]
  step with LiveCompeting.tick_spec hnm hnames cursor advice hs hroom as ⟨tick, ht⟩
  refine ⟨ht, orientTurn_cells _ _, ?_⟩
  intro side event hp
  have hcorrect := LiveCompeting.TickAt.sound ht hp
  refine ⟨orientTurn_publication hp facing, orientTurn_publication hp (opposite facing), ?_, ?_, ?_⟩
  · simpa only [hfacing, ← source_pairs_facing P q] using facing_sound facing hcorrect.1
  · simpa only [hfacing, ← source_pairs_opposite P q] using facing_sound (opposite facing) hcorrect.1
  · intro complete
    constructor
    · simpa only [hfacing, ← source_pairs_facing P q] using facing_exact facing (hcorrect.2 complete)
    · simpa only [hfacing, ← source_pairs_opposite P q] using facing_exact (opposite facing) (hcorrect.2 complete)

end RwLogVerified.CanonicalFacing
