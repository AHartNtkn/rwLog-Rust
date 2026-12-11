import RwLogVerified.LiveCompeting
import RwLogVerified.SearchForkWork

/-! Work and logical records retained by the private competing cursors. -/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified.LiveCompetingWork

open RwLogVerified.RequiredSchedule RwLogVerified.LiveCompeting RwLogVerified.SearchForkWork
open GradeBuckets (exprNodes)
open competing_search (Side Lane CompetingSearch Turn Tick Init)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Startup invokes the actual source fork only for a validated query. The
charged input is the validated source state, which is retained by the required
lane. The alternate lane begins with an empty memo. -/
theorem start_work_spec (hnm : Function.Injective nm) (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (required alternative : required_schedule.Policy)
    (hs : UnfoldingAt nm names P session)
    (hd : SourceValidation.DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hr : Room session.arena (SourceValidation.checkBudget P q)) :
    competing_search.CompetingSearch.start session query required alternative ⦃ out =>
      match out with
      | .Invalid snapshot => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session snapshot
      | .Ready cursor => P.WellFormed q ∧ CursorAt nm names P q cursor ∧ cursor.slot.val = 0 ∧
          ∃ left right : Lane,
            cursor.required = some left ∧ cursor.alternative = some right ∧
            left.search.query = query ∧ right.search.query = query ∧
            left.search.depth.val = 0 ∧ right.search.depth.val = 0 ∧
            left.policy = required ∧ right.policy = alternative ∧
            right.search.unfolding = { left.search.unfolding with memo := .Empty } ∧
            ValidationSnapshot nm names P q query session left.search.unfolding ∧
            SourceCopyTrace left.search.unfolding query ⦄ := by
  unfold competing_search.CompetingSearch.start
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts hr as ⟨init, hinit⟩
  cases init with
  | Invalid snapshot =>
    rw [WP.spec_ok]
    exact ⟨fun h => hinit.ready.mpr h, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, hquery, hdepth⟩ := hinit.start
    step with search_fork_work hd.injective state hstate as ⟨other, hother, hq', hd', hsession, hcopy⟩
    have hcursor : CursorAt nm names P q ⟨some ⟨state, required⟩, some ⟨other, alternative⟩, 0#usize⟩ := by
      intro side
      cases side
      · exact ⟨hstate, hrequired⟩
      · exact ⟨hother, halternative⟩
    exact ⟨hinit.ready.mp trivial, hcursor, rfl, ⟨state, required⟩, ⟨other, alternative⟩,
      rfl, rfl, hquery, hq'.trans hquery, hdepth, hd', rfl, rfl, hsession, hinit.snapshot, hquery ▸ hcopy⟩

/-- One row each for source nodes, slots, and trie entries. -/
theorem arenaRecords_le (arena : store.Store) (h : Inv arena) :
    arenaRecords arena ≤ 42 * (arena.ticks.val + 1) + 1 := by
  rw [arenaRecords, h.shape.slots]
  have hnodes := h.nodes_le
  have htrie := h.trie_le
  omega

def answerRecords : eval.Answers → Nat
  | .Nil => 0
  | .Cons _ rest => 1 + answerRecords rest

def memoRecords : eval.Memo → Nat
  | .Empty => 0
  | .Entry _ _ answers _ rest => 1 + answerRecords answers + memoRecords rest

def cursorStaticRecords (policyRecords : required_schedule.Policy → Nat) (active : Lane) : Nat :=
  1 + policyRecords active.policy + active.search.flags.val.length +
    active.search.unfolding.definitions.val.length + definitionNodes active.search.unfolding.definitions +
    exprNodes active.search.query

def laneSum (measure : Lane → Nat) (state : CompetingSearch) : Nat :=
  (state.required.map measure).getD 0 + (state.alternative.map measure).getD 0

def arenaTicks (state : CompetingSearch) : Nat :=
  laneSum (fun active => active.search.unfolding.arena.ticks.val) state

def privateStaticRecords (policyRecords : required_schedule.Policy → Nat) (state : CompetingSearch) : Nat :=
  1 + laneSum (cursorStaticRecords policyRecords) state

def privateMemoRecords (state : CompetingSearch) : Nat :=
  laneSum (fun active => memoRecords active.search.unfolding.memo) state

/-- Counts scheduler and live-lane headers, definition indices and constructors,
query constructors, copied arena rows, flags, memo entries and cached answer
records. Policy-owned metadata is supplied separately. Only live private
states at suspension boundaries are included. -/
def retainedRecords (policyRecords : required_schedule.Policy → Nat) (state : CompetingSearch) : Nat :=
  privateStaticRecords policyRecords state + privateMemoRecords state +
    laneSum (fun active => arenaRecords active.search.unfolding.arena) state

/-- Peak over the initial state and every yielded private cursor. -/
def peak (measure : CompetingSearch → Nat) (state : CompetingSearch) : List Tick → Nat
  | [] => measure state
  | tick :: rest => max (measure state) (peak measure tick.turn.cursor rest)

private def selectedRound (state : CompetingSearch) (out : Tick)
    (work : Side → Lane → SearchStep → Nat) : Nat :=
  match out.turn.publication with
  | some (side, event) => ((lane state side).map fun active => work side active event).getD 0
  | none => 0

def roundAllowance (nil : Sym) (branch : Side → Program) (q : Rel)
    (state : CompetingSearch) (out : Tick) : Nat :=
  selectedRound state out fun side active _ =>
    (policy nil (branch side) q active.search.unfolding.arena active.policy).budget active.search.depth.val

def roundArenaWork (state : CompetingSearch) (out : Tick) : Nat :=
  selectedRound state out fun _ active event =>
    event.unfolding.arena.ticks.val - active.search.unfolding.arena.ticks.val

def through (measure : CompetingSearch → Tick → Nat) (state : CompetingSearch) : List Tick → Nat
  | [] => 0
  | tick :: rest => measure state tick + through measure tick.turn.cursor rest

private def relNodes : Rel → Nat
  | .zero | .span _ | .call _ => 1
  | .or a b | .seq a b | .and a b => relNodes a + relNodes b + 1
  | .conv a => relNodes a + 1

private theorem exprNodes_of_at {arena : store.Store} {e : eval.Expr} {q : Rel}
    (h : ExprAt nm names arena e q) : exprNodes e = relNodes q := by
  induction h <;> simp_all [exprNodes, relNodes]

private theorem definitionNodes_eq {P : Program} {a b : search.Search} {q : Rel}
    (ha : SearchAt nm names P q a) (hb : SearchAt nm names P q b) (hflags : a.flags = b.flags) :
    definitionNodes a.unfolding.definitions = definitionNodes b.unfolding.definitions := by
  unfold definitionNodes
  congr 1
  have hlen : a.unfolding.definitions.val.length = b.unfolding.definitions.val.length := by
    rw [← ha.flagsLength, ← hb.flagsLength, hflags]
  refine List.ext_getElem (by simp only [List.length_map, hlen]) ?_
  intro i hi hj
  simp only [List.length_map] at hi hj
  have hai := ha.unfolding.definitions i
  have hbi := hb.unfolding.definitions i
  simp only [Vec.deref, Slice.from_val, List.getElem?_eq_getElem hi] at hai
  simp only [Vec.deref, Slice.from_val, List.getElem?_eq_getElem hj] at hbi
  simp only [List.getElem_map, exprNodes_of_at hai, exprNodes_of_at hbi]

private theorem laneSum_eq (measure : Lane → Nat) (state : CompetingSearch) (side : Side) :
    laneSum measure state = ((lane state side).map measure).getD 0 +
      ((lane state side.other).map measure).getD 0 := by
  cases side <;> simp [laneSum, lane, Side.other, Nat.add_comm]

private theorem laneSum_place (measure : Lane → Nat) (side : Side) (selected other : Option Lane)
    (slot : Usize) :
    laneSum measure (place side selected other slot) = (selected.map measure).getD 0 +
      (other.map measure).getD 0 := by
  rw [laneSum_eq _ _ side, place_lane, place_other]

private theorem ready_arena_bound {branch : Side → Program} {q : Rel} {state : CompetingSearch}
    (h : CursorAtBy nm names branch q state) :
    laneSum (fun active => arenaRecords active.search.unfolding.arena) state ≤ 42 * arenaTicks state + 86 := by
  have hl := h .Required
  have hr := h .Alternative
  unfold arenaTicks laneSum
  simp only [lane] at hl hr
  cases hleft : state.required <;> cases hright : state.alternative <;>
    simp only [hleft, hright, LaneAt, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at hl hr ⊢
  all_goals
    try have hleftBound := arenaRecords_le _ hl.1.unfolding.arena
    try have hrightBound := arenaRecords_le _ hr.1.unfolding.arena
    omega

private theorem eventTurn_eq (side : Side) (active : Lane) (other : Option Lane) (slot : Usize)
    (event : SearchStep) :
    (eventTurn side active other slot event).publication = some (side, event) ∧
    (eventTurn side active other slot event).cursor = place side (nextLane active event) other slot := by
  cases event <;> simp [eventTurn, Turn.publication, Turn.cursor, nextLane, SearchStep.next]

/-- A selected report charges the actual round, including a terminal report
that retires its cursor. An idle, exhausted, or capped tick has no round. -/
theorem tick_work {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Side} {out : Tick}
    (policyRecords : required_schedule.Policy → Nat)
    (hs : CursorAtBy nm names branch q state) (ht : TickAtBy nm names branch q state advice out) :
    roundArenaWork state out ≤ roundAllowance (nm none) branch q state out ∧
    arenaTicks out.turn.cursor ≤ arenaTicks state + roundAllowance (nm none) branch q state out ∧
    privateStaticRecords policyRecords out.turn.cursor ≤ privateStaticRecords policyRecords state := by
  cases ht with
  | capped | exhausted => simp [roundArenaWork, roundAllowance, selectedRound, Turn.publication, Turn.cursor]
  | served slot count turn hslot hcount selected =>
    let side := choose advice state.slot.val
    cases selected with
    | idle hactive =>
      change lane state side = none at hactive
      have hticks := laneSum_eq (fun active => active.search.unfolding.arena.ticks.val) state side
      have hstatic := laneSum_eq (cursorStaticRecords policyRecords) state side
      simp only [hactive, Option.map_none, Option.getD_none, Nat.zero_add] at hticks hstatic
      dsimp only [side] at hticks hstatic
      simp [roundArenaWork, roundAllowance, selectedRound, Turn.publication, Turn.cursor,
        arenaTicks, privateStaticRecords, laneSum_place, hticks, hstatic]
    | event active event hactive native correct =>
      have hsactive := hs side
      change lane state side = some active at hactive
      rw [hactive] at hsactive
      have ⟨hpub, hcursor⟩ := eventTurn_eq side active (lane state side.other) slot event
      change
        roundArenaWork state ⟨count, eventTurn side active (lane state side.other) slot event⟩ ≤
          roundAllowance (nm none) branch q state ⟨count, eventTurn side active (lane state side.other) slot event⟩ ∧
        arenaTicks (eventTurn side active (lane state side.other) slot event).cursor ≤ arenaTicks state +
          roundAllowance (nm none) branch q state ⟨count, eventTurn side active (lane state side.other) slot event⟩ ∧
        privateStaticRecords policyRecords (eventTurn side active (lane state side.other) slot event).cursor ≤
          privateStaticRecords policyRecords state
      simp only [roundArenaWork, roundAllowance, selectedRound, hpub, hactive, Option.map_some,
        Option.getD_some, hcursor, arenaTicks, privateStaticRecords, laneSum_place]
      rw [laneSum_eq (fun active => active.search.unfolding.arena.ticks.val) state side,
        laneSum_eq (cursorStaticRecords policyRecords) state side, hactive]
      simp only [Option.map_some, Option.getD_some]
      have hbudget := correct.ticks
      change event.unfolding.arena.ticks.val ≤ active.search.unfolding.arena.ticks.val +
        (policy (nm none) (branch side) q active.search.unfolding.arena active.policy).budget
          active.search.depth.val at hbudget
      refine ⟨by omega, ?_, ?_⟩
      · cases event <;> simp only [nextLane, SearchStep.next, SearchStep.unfolding, Option.map_some,
          Option.getD_some, Option.map_none, Option.getD_none, Nat.zero_add] at hbudget ⊢ <;> omega
      · cases event with
        | Complete | DepthLimit =>
          simp only [nextLane, SearchStep.next, Option.map_none, Option.getD_none]
          omega
        | Emitted _ _ after =>
          obtain ⟨hafter, hquery, hflags, _, _⟩ := correct.status
          have hnodes := definitionNodes_eq hsactive.1 hafter hflags.symm
          have hlen : after.unfolding.definitions.val.length = active.search.unfolding.definitions.val.length := by
            rw [← hafter.flagsLength, ← hsactive.1.flagsLength, hflags]
          simp [nextLane, SearchStep.next, cursorStaticRecords, hquery, hflags, hlen, ← hnodes]

/-- A freshly forked cursor retains two source copies, two sets of flags, and
one original memo. Policies are counted only in the lanes that retain them. -/
theorem forked_records {P : Program} {q : Rel} {cursor : CompetingSearch} {left right : Lane}
    (policyRecords : required_schedule.Policy → Nat)
    (hs : CursorAt nm names P q cursor)
    (hl : cursor.required = some left) (hr : cursor.alternative = some right)
    (hq : right.search.query = left.search.query)
    (hf : right.search.unfolding = { left.search.unfolding with memo := .Empty }) :
    retainedRecords policyRecords cursor =
      3 + policyRecords left.policy + policyRecords right.policy +
        2 * (left.search.flags.val.length + left.search.unfolding.definitions.val.length +
          definitionNodes left.search.unfolding.definitions + exprNodes left.search.query +
          arenaRecords left.search.unfolding.arena) +
        memoRecords left.search.unfolding.memo := by
  have hleft := hs .Required
  have hright := hs .Alternative
  simp only [lane, hl, hr, LaneAt] at hleft hright
  have hflags : right.search.flags.val.length = left.search.flags.val.length := by
    rw [hright.1.flagsLength, hleft.1.flagsLength, hf]
  simp only [retainedRecords, privateStaticRecords, privateMemoRecords, laneSum, hl, hr,
    Option.map_some, Option.getD_some, cursorStaticRecords, hflags, hf, hq, memoRecords]
  omega

/-- Itemized bound for the observed execution, using the allowance of only the
lane selected for each round. The retained cache peak is a separate observed
quantity because arena ticks alone need not bound memo insertions. -/
theorem execution_work (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (policyRecords : required_schedule.Policy → Nat)
    (hs : CursorAtBy nm names branch q before)
    (he : ExecutionBy (nm none) branch q advice before ticks after) :
    through roundArenaWork before ticks ≤ through (roundAllowance (nm none) branch q) before ticks ∧
    peak (retainedRecords policyRecords) before ticks ≤
      privateStaticRecords policyRecords before + peak privateMemoRecords before ticks +
        (42 * (arenaTicks before + through (roundAllowance (nm none) branch q) before ticks) + 86) := by
  induction he with
  | nil state =>
    have hsize := ready_arena_bound hs
    simp only [through, peak, Nat.add_zero]
    unfold retainedRecords
    omega
  | @step state out rest after hroom hnative continuation ih =>
    have hwp := tick_spec_by hnm hnames state (advice state.slot.val) hs hroom
    have ht := (WP.spec_ok out).mp (hnative ▸ hwp)
    have ⟨hround, hticks, hstatic⟩ := tick_work policyRecords hs ht
    have ⟨hwork, hpeak⟩ := ih (TickAt.cursor_at ht hs)
    have hsize := ready_arena_bound hs
    simp only [through, peak, max_le_iff]
    constructor
    · omega
    constructor
    · unfold retainedRecords
      have hmemo := Nat.le_max_left (privateMemoRecords state) (peak privateMemoRecords out.turn.cursor rest)
      omega
    · have hmemo := Nat.le_max_right (privateMemoRecords state) (peak privateMemoRecords out.turn.cursor rest)
      omega

/-- Charge source copying, validation's measured arena work, selector checks,
and arena work of published rounds. Preprocessing and non-arena round work are
separate inputs. At startup the required lane retains the validated source. -/
def workCharge (original : eval.Unfolding) (extraStartup extraRounds : Nat)
    (before : CompetingSearch) (ticks : List Tick) : Nat :=
  let launch := (before.required.map fun active =>
    sourceCopyWork active.search.unfolding active.search.query +
      (active.search.unfolding.arena.ticks.val - original.arena.ticks.val)).getD 0
  launch + extraStartup + checks ticks + through roundArenaWork before ticks + extraRounds

/-- Combine the work bound with the same checked execution that proves sound
reports, exact completion, and reserved required slots. -/
theorem work_budget (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick} {required : Lane}
    {original : eval.Unfolding}
    (policyRecords : required_schedule.Policy → Nat) (extraStartup extraRounds : Nat)
    (hs : CursorAtBy nm names branch q before) (hzero : before.slot.val = 0)
    (hsource : before.required = some required)
    (hvalidated : ValidationSnapshot nm names P q required.search.query original required.search.unfolding)
    (he : ExecutionBy (nm none) branch q advice before ticks after)
    (ha : AuditBy nm names P branch q advice before ticks after) :
    SourceCopyTrace required.search.unfolding required.search.query ∧
    workCharge original extraStartup extraRounds before ticks ≤
      sourceCopyWork required.search.unfolding required.search.query + SourceValidation.checkBudget P q +
        extraStartup + 2 * (owners ticks).length + through (roundAllowance (nm none) branch q) before ticks + extraRounds ∧
    peak (retainedRecords policyRecords) before ticks ≤
      privateStaticRecords policyRecords before + peak privateMemoRecords before ticks +
        (42 * (arenaTicks before + through (roundAllowance (nm none) branch q) before ticks) + 86) := by
  have ⟨hrounds, hpeak⟩ := execution_work hnm hnames policyRecords hs he
  have hchecks := Audit.selection_budget ha hzero
  have hvalidation := hvalidated.ticks
  refine ⟨source_copy_trace required.search.unfolding required.search.query, ?_, hpeak⟩
  simp only [workCharge, hsource, Option.map_some, Option.getD_some]
  omega

end RwLogVerified.LiveCompetingWork
