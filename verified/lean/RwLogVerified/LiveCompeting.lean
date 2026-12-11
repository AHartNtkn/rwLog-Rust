import RwLogVerified.RequiredSchedule
import RwLog.Optimized.CompetingSchedule

/-! Private search cursors, guided spare slots, and exact final publication. -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified.LiveCompeting

open RwLogVerified.RequiredSchedule
open competing_search (Side Lane CompetingSearch Turn Tick Init)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def _root_.rwlog_core.competing_search.Side.key : Side → CompetingSchedule.Lane
  | .Required => .required
  | .Alternative => .alternative

def _root_.rwlog_core.competing_search.Side.other : Side → Side
  | .Required => .Alternative
  | .Alternative => .Required

def choose (advice : Side) (slot : Nat) : Side :=
  match (Portfolio.select slot).1 with
  | 0 => .Required
  | 1 => .Alternative
  | _ => advice

theorem choose_key (advice : Nat → Side) (slot : Nat) :
    (choose (advice slot) slot).key = CompetingSchedule.guided (fun i => (advice i).key) slot := by
  unfold choose CompetingSchedule.guided
  generalize (Portfolio.select slot).1 = owner
  cases owner with
  | zero => rfl
  | succ owner => cases owner <;> rfl

theorem choose_alternating (slot : Nat) :
    (choose .Alternative slot).key = CompetingSchedule.alternate slot := by
  by_cases he : slot % 2 = 0
  · rw [show slot = 2 * (slot / 2) by omega]
    simp [choose, Side.key, Portfolio.select_even, CompetingSchedule.alternate, Portfolio.alternate_left]
  · rw [show slot = 2 * (slot / 2) + 1 by omega, CompetingSchedule.alternate, Portfolio.alternate_right]
    simp only [Nat.one_ne_zero, ite_false, choose, Portfolio.select_odd]
    cases (Portfolio.select (slot / 2)).1 <;> rfl

def lane (state : CompetingSearch) : Side → Option Lane
  | .Required => state.required
  | .Alternative => state.alternative

def place (side : Side) (selected other : Option Lane) (slot : Usize) : CompetingSearch :=
  match side with
  | .Required => ⟨selected, other, slot⟩
  | .Alternative => ⟨other, selected, slot⟩

@[simp] theorem place_lane (side : Side) (selected other : Option Lane) (slot : Usize) :
    lane (place side selected other slot) side = selected := by cases side <;> rfl

@[simp] theorem place_other (side : Side) (selected other : Option Lane) (slot : Usize) :
    lane (place side selected other slot) side.other = other := by cases side <;> rfl

@[simp] theorem place_slot (side : Side) (selected other : Option Lane) (slot : Usize) :
    (place side selected other slot).slot = slot := by cases side <;> rfl

private theorem side_partition (selected which : Side) : which = selected ∨ which = selected.other := by
  cases selected <;> cases which <;> simp [Side.other]

def LaneAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) :
    Option Lane → Prop
  | none => True
  | some active => SearchAt nm names P q active.search ∧ PolicySymbolsAt nm P active.policy

def CursorAtBy (nm : Option Nat → Sym) (names : Nat → Name) (branch : Side → Program)
    (q : Rel) (state : CompetingSearch) : Prop :=
  ∀ side, LaneAt nm names (branch side) q (lane state side)

abbrev CursorAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) :=
  CursorAtBy nm names (fun _ => P) q

def CanAdvance (nil : Sym) (P : Program) (q : Rel) : Option Lane → Prop
  | none => True
  | some active => Room active.search.unfolding.arena
      ((policy nil P q active.search.unfolding.arena active.policy).budget active.search.depth.val)

def vacant (state : CompetingSearch) : Prop := state.required = none ∧ state.alternative = none

private theorem exhausted_spec (state : CompetingSearch) :
    state.exhausted ⦃ out => out = true ↔ vacant state ⦄ := by
  unfold competing_search.CompetingSearch.exhausted vacant
  cases state with
  | mk required alternative slot => cases required <;> cases alternative <;> simp [WP.spec_ok]

theorem select_spec (slot : Usize) (advice : Side) :
    competing_search.select slot advice ⦃ side checks =>
      side = choose advice slot.val ∧ checks.val = (Portfolio.select slot.val).2 ⦄ := by
  unfold competing_search.select
  step with portfolio_select_spec slot as ⟨owner, checks, selected⟩
  have howner := congrArg Prod.fst selected
  have hchecks := congrArg Prod.snd selected
  change owner.val = (Portfolio.select slot.val).1 at howner
  change checks.val = (Portfolio.select slot.val).2 at hchecks
  unfold choose
  rw [← howner]
  generalize owner.val = code
  cases code with
  | zero => exact (WP.spec_ok _).mpr ⟨rfl, hchecks⟩
  | succ code => cases code <;> exact (WP.spec_ok _).mpr ⟨rfl, hchecks⟩

theorem start_spec (hnm : Function.Injective nm) (session : eval.Unfolding) (P : Program) (q : Rel)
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
            right.search.unfolding = { left.search.unfolding with memo := .Empty } ⦄ := by
  unfold competing_search.CompetingSearch.start
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts hr
    as ⟨init, hinit⟩
  cases init with
  | Invalid snapshot =>
    rw [WP.spec_ok]
    exact ⟨fun h => hinit.ready.mpr h, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, hquery, hdepth⟩ := hinit.start
    step with search_fork_source_spec hd.injective state hstate as ⟨other, hother, hq', hd', hsession⟩
    have hcursor : CursorAt nm names P q ⟨some ⟨state, required⟩, some ⟨other, alternative⟩, 0#usize⟩ := by
      intro side
      cases side
      · exact ⟨hstate, hrequired⟩
      · exact ⟨hother, halternative⟩
    exact ⟨hinit.ready.mp trivial, hcursor, rfl, ⟨state, required⟩, ⟨other, alternative⟩,
      rfl, rfl, hquery, hq'.trans hquery, hdepth, hd', rfl, rfl, hsession⟩

def nextLane (active : Lane) (event : search.SearchStep) : Option Lane :=
  event.next.map fun cursor => { active with search := cursor }

def eventTurn (side : Side) (active : Lane) (other : Option Lane) (slot : Usize) : search.SearchStep → Turn
  | event@(.Emitted depth answers _) => .Emitted side depth answers (place side (nextLane active event) other slot)
  | .DepthLimit depth answers snapshot => .DepthLimit side depth answers snapshot (place side none other slot)
  | .Complete depth answers snapshot => .Complete side depth answers snapshot (place side none other slot)

def _root_.rwlog_core.competing_search.Turn.cursor : Turn → CompetingSearch
  | .Emitted _ _ _ next | .DepthLimit _ _ _ _ next | .Idle _ next | .Complete _ _ _ _ next
  | .Exhausted next | .SlotLimit next => next

def _root_.rwlog_core.competing_search.Turn.side? : Turn → Option Side
  | .Emitted side .. | .DepthLimit side .. | .Idle side .. | .Complete side .. => some side
  | .Exhausted _ | .SlotLimit _ => none

def _root_.rwlog_core.competing_search.Turn.publication : Turn → Option (Side × search.SearchStep)
  | .Emitted side depth answers next =>
    (lane next side).map fun active => (side, .Emitted depth answers active.search)
  | .DepthLimit side depth answers snapshot _ => some (side, .DepthLimit depth answers snapshot)
  | .Complete side depth answers snapshot _ => some (side, .Complete depth answers snapshot)
  | .Exhausted _ | .SlotLimit _ | .Idle .. => none

private theorem eventTurn_cursor (side : Side) (active : Lane) (other : Option Lane) (slot : Usize)
    (event : search.SearchStep) :
    (eventTurn side active other slot event).cursor = place side (nextLane active event) other slot := by
  cases event <;> rfl

private theorem eventTurn_side (side : Side) (active : Lane) (other : Option Lane) (slot : Usize)
    (event : search.SearchStep) : (eventTurn side active other slot event).side? = some side := by
  cases event <;> rfl

private theorem eventTurn_publication (side : Side) (active : Lane) (other : Option Lane) (slot : Usize)
    (event : search.SearchStep) : (eventTurn side active other slot event).publication = some (side, event) := by
  cases event <;> simp [eventTurn, Turn.publication, nextLane, SearchStep.next]

private theorem place_spec (side : Side) (selected other : Option Lane) (slot : Usize) :
    competing_search.place side selected other slot ⦃ result => result = place side selected other slot ⦄ := by
  cases side <;> rw [competing_search.place, WP.spec_ok] <;> rfl

inductive SelectedAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (state : CompetingSearch) (side : Side) (slot : Usize) : Turn → Prop where
  | idle (h : lane state side = none) :
      SelectedAt nm names P q state side slot (.Idle side (place side none (lane state side.other) slot))
  | event (active : Lane) (event : search.SearchStep) (hactive : lane state side = some active)
      (native : required_schedule.Policy.advance active.policy active.search = ok event)
      (correct : PolicyStep nm names (policy (nm none) P q active.search.unfolding.arena active.policy) active.search event) :
      SelectedAt nm names P q state side slot (eventTurn side active (lane state side.other) slot event)

private theorem resultOfSpec {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem run_selected_call (state : CompetingSearch) (side : Side) (slot : Usize) :
    state.run_selected side slot = competing_search.run_lane side (lane state side) (lane state side.other) slot := by
  cases side <;> rfl

private theorem run_selected_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : CompetingSearch) (side : Side) (slot : Usize)
    (hs : LaneAt nm names P q (lane state side)) (hr : CanAdvance (nm none) P q (lane state side)) :
    state.run_selected side slot ⦃ SelectedAt nm names P q state side slot ⦄ := by
  rw [run_selected_call]
  unfold competing_search.run_lane
  cases he : lane state side with
  | none =>
    step with place_spec side none (lane state side.other) slot as ⟨cursor, hcursor⟩
    subst cursor
    exact .idle he
  | some active =>
    rw [he] at hs hr
    obtain ⟨event, hraw, hcorrect⟩ := resultOfSpec
      (policy_advance_spec hnm hnames active.search active.policy hs.1 hs.2 hr)
    dsimp only
    rw [hraw]
    simp only [bind_ok]
    cases event with
    | Emitted depth answers next =>
      step with place_spec side (some {active with search := next}) (lane state side.other) slot as ⟨cursor, hcursor⟩
      subst cursor
      exact .event active _ he hraw hcorrect
    | DepthLimit depth answers session | Complete depth answers session =>
      step with place_spec side none (lane state side.other) slot as ⟨cursor, hcursor⟩
      subst cursor
      exact .event active _ he hraw hcorrect

inductive TickAtBy (nm : Option Nat → Sym) (names : Nat → Name) (branch : Side → Program) (q : Rel)
    (state : CompetingSearch) (advice : Side) : Tick → Prop where
  | capped (h : state.slot.val = Usize.max) :
      TickAtBy nm names branch q state advice ⟨0#usize, .SlotLimit state⟩
  | exhausted (h : vacant state) :
      TickAtBy nm names branch q state advice ⟨0#usize, .Exhausted state⟩
  | served (slot count : Usize) (turn : Turn)
      (hslot : slot.val = state.slot.val + 1)
      (hcount : count.val = (Portfolio.select state.slot.val).2)
      (selected : SelectedAt nm names (branch (choose advice state.slot.val)) q state (choose advice state.slot.val) slot turn) :
      TickAtBy nm names branch q state advice ⟨count, turn⟩

theorem tick_spec_by (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} (state : CompetingSearch) (advice : Side)
    (hs : CursorAtBy nm names branch q state)
    (hr : CanAdvance (nm none) (branch (choose advice state.slot.val)) q (lane state (choose advice state.slot.val))) :
    state.tick advice ⦃ TickAtBy nm names branch q state advice ⦄ := by
  unfold competing_search.CompetingSearch.tick
  split
  · rw [WP.spec_ok]
    exact .capped (by scalar_tac)
  · have hbounded : state.slot.val < Usize.max := by scalar_tac
    step with exhausted_spec state as ⟨exhausted, he⟩
    split
    · rename_i h
      rw [WP.spec_ok]
      exact .exhausted (he.mp h)
    · step with select_spec state.slot advice as ⟨side, count, hs', hc⟩
      subst side
      step with Usize.add_spec (x := state.slot) (y := 1#usize) (by scalar_tac) as ⟨slot, hslot⟩
      step with run_selected_spec hnm hnames state (choose advice state.slot.val) slot
        (hs (choose advice state.slot.val)) hr as ⟨turn, ht⟩
      exact .served slot count turn hslot hc ht

abbrev TickAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) :=
  TickAtBy nm names (fun _ => P) q

theorem tick_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : CompetingSearch) (advice : Side)
    (hs : CursorAt nm names P q state)
    (hr : CanAdvance (nm none) P q (lane state (choose advice state.slot.val))) :
    state.tick advice ⦃ TickAt nm names P q state advice ⦄ :=
  tick_spec_by hnm hnames state advice hs hr

/-- The private trace contains only selected calls to its original native
policy. A final or depth-limited lane has no subsequent calls. -/
inductive LaneTrace : Option Lane → List search.SearchStep → Option Lane → Prop where
  | nil (cursor : Option Lane) : LaneTrace cursor [] cursor
  | step (active : Lane) (event : search.SearchStep) {events after}
      (native : required_schedule.Policy.advance active.policy active.search = ok event)
      (tail : LaneTrace (nextLane active event) events after) :
      LaneTrace (some active) (event :: events) after

theorem LaneTrace.append {before middle after : Option Lane} {first tail : List search.SearchStep}
    (h : LaneTrace before first middle) (t : LaneTrace middle tail after) :
    LaneTrace before (first ++ tail) after := by
  induction h with
  | nil => exact t
  | step active event hn _ ih => exact .step active event hn (ih t)

private theorem LaneTrace.before_live {before after : Option Lane} {events : List search.SearchStep}
    (h : LaneTrace before events after) (ha : ∃ active, after = some active) :
    ∃ active, before = some active := by
  cases h with
  | nil => exact ha
  | step active => exact ⟨active, rfl⟩

def runLane (nil : Sym) (P : Program) (q : Rel) (arena : store.Store) (fuel : Nat) :
    Option Lane → Result (List search.SearchStep)
  | none => ok []
  | some active => runPolicy (policy nil P q arena active.policy) active.search fuel

theorem LaneTrace.standalone (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    {before after : Option Lane} {events : List search.SearchStep} (h : LaneTrace before events after) :
    runLane nil P q arena events.length before = ok events := by
  induction h with
  | nil cursor => cases cursor <;> rfl
  | @step active event tail after hn ht ih =>
    simp only [runLane, List.length_cons, runPolicy, ← policy_advance_eq nil P q arena, hn, bind_ok]
    cases hnext : event.next with
    | none =>
      have hnone : nextLane active event = none := by simp [nextLane, hnext]
      rw [hnone] at ht
      cases ht
      rfl
    | some next =>
      have hsome : nextLane active event = some {active with search := next} := by simp [nextLane, hnext]
      rw [hsome] at ih
      dsimp only [runLane] at ih
      dsimp only
      simp only [ih, bind_ok]

def reports (ticks : List Tick) : List (Side × search.SearchStep) :=
  ticks.filterMap fun tick => tick.turn.publication

def eventsFor (which : Side) (ticks : List Tick) : List search.SearchStep :=
  (reports ticks).filterMap fun (side, event) =>
    if side.key = which.key then some event else none

def owners (ticks : List Tick) : List CompetingSchedule.Lane :=
  ticks.filterMap fun tick => tick.turn.side?.map Side.key

def checks (ticks : List Tick) : Nat := (ticks.map fun tick => tick.selection_checks.val).sum

def SoundReport (nm : Option Nat → Sym) (P : Program) (q : Rel) (event : search.SearchStep) : Prop :=
  event.pairs nm P ⊆ P.pairs q ∧ (event.isComplete → event.pairs nm P = P.pairs q)

private theorem side_key_other (side : Side) : side.key ≠ side.other.key := by
  cases side <;> simp [Side.key, Side.other]

private theorem nextLane_at {P : Program} {q : Rel} {active : Lane} {event : search.SearchStep}
    (hmode : PolicySymbolsAt nm P active.policy)
    (hstep : PolicyStep nm names (policy (nm none) P q active.search.unfolding.arena active.policy) active.search event) :
    LaneAt nm names P q (nextLane active event) := by
  cases hnext : event.next with
  | none => simp [nextLane, hnext, LaneAt]
  | some next =>
    have hn := (hstep.next_state hnext).1
    simpa only [nextLane, hnext, Option.map_some, LaneAt] using And.intro hn hmode

private theorem place_at {branch : Side → Program} {q : Rel} (side : Side) (selected other : Option Lane) (slot : Usize)
    (hs : LaneAt nm names (branch side) q selected) (ho : LaneAt nm names (branch side.other) q other) :
    CursorAtBy nm names branch q (place side selected other slot) := by
  intro which
  rcases side_partition side which with rfl | rfl
  · simpa only [place_lane] using hs
  · simpa only [place_other] using ho

private theorem selected_cursor_at {branch : Side → Program} {q : Rel} {state : CompetingSearch}
    {side : Side} {slot : Usize} {turn : Turn} (hs : CursorAtBy nm names branch q state)
    (h : SelectedAt nm names (branch side) q state side slot turn) : CursorAtBy nm names branch q turn.cursor := by
  cases h with
  | idle => exact place_at side none _ slot trivial (hs side.other)
  | event active event ha _ hc =>
    rw [eventTurn_cursor]
    have hmode := hs side
    rw [ha] at hmode
    exact place_at side _ _ slot (nextLane_at hmode.2 hc) (hs side.other)

theorem TickAt.cursor_at {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Side} {out : Tick}
    (h : TickAtBy nm names branch q state advice out) (hs : CursorAtBy nm names branch q state) :
    CursorAtBy nm names branch q out.turn.cursor := by
  cases h with
  | capped | exhausted => exact hs
  | served _ _ _ _ _ ht => exact selected_cursor_at hs ht

theorem TickAt.sound {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice side : Side} {out : Tick}
    {event : search.SearchStep} (h : TickAtBy nm names branch q state advice out)
    (hp : out.turn.publication = some (side, event)) : SoundReport nm (branch side) q event := by
  cases h with
  | capped | exhausted => simp [Turn.publication] at hp
  | served slot count turn hs hc ht =>
    cases ht with
    | idle => simp [Turn.publication] at hp
    | event active emitted ha hn he =>
      rw [eventTurn_publication] at hp
      have hside := congrArg Prod.fst (Option.some.inj hp)
      have hevent := congrArg Prod.snd (Option.some.inj hp)
      change choose advice state.slot.val = side at hside
      change emitted = event at hevent
      subst event
      subst side
      exact ⟨he.sound, he.exact_report⟩

theorem TickAt.project {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Side} {out : Tick}
    (h : TickAtBy nm names branch q state advice out) (which : Side) :
    LaneTrace (lane state which) (eventsFor which [out]) (lane out.turn.cursor which) := by
  cases h with
  | capped | exhausted => exact .nil _
  | served slot count turn hs hc ht =>
    let picked := choose advice state.slot.val
    cases ht with
    | idle hi =>
      change LaneTrace (lane state which) [] (lane (place picked none (lane state picked.other) slot) which)
      rcases side_partition picked which with rfl | rfl
      · rw [place_lane, hi]; exact .nil _
      · rw [place_other]; exact .nil _
    | event active event hactive hnative hcorrect =>
      rcases side_partition (choose advice state.slot.val) which with rfl | rfl
      · simp only [eventsFor, reports, List.filterMap_cons, eventTurn_publication, List.filterMap_nil,
          ite_true, eventTurn_cursor, place_lane, hactive]
        exact .step active event hnative (.nil _)
      · simp only [eventsFor, reports, List.filterMap_cons, eventTurn_publication, List.filterMap_nil,
          side_key_other, ite_false, eventTurn_cursor, place_other]
        exact .nil _

theorem TickAt.ordered_owner {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Nat → Side} {out : Tick}
    (h : TickAtBy nm names branch q state (advice state.slot.val) out) :
    owners [out] = CompetingSchedule.owners (CompetingSchedule.guided (fun i => (advice i).key))
      state.slot.val (owners [out]).length ∧ out.turn.cursor.slot.val = state.slot.val + (owners [out]).length := by
  cases h with
  | capped | exhausted => simp [owners, Turn.side?, Turn.cursor, CompetingSchedule.owners]
  | served slot count turn hslot hc hselected =>
    have hr : turn.side? = some (choose (advice state.slot.val) state.slot.val) ∧ turn.cursor.slot = slot := by
      cases hselected with
      | idle => exact ⟨rfl, place_slot _ _ _ _⟩
      | event active event => rw [eventTurn_side, eventTurn_cursor, place_slot]; exact ⟨rfl, rfl⟩
    simp [owners, hr.1, hr.2, hslot, choose_key, CompetingSchedule.owners]

private theorem TickAt.checks_eq {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Side} {out : Tick}
    (h : TickAtBy nm names branch q state advice out) :
    Portfolio.selectionWork state.slot.val + out.selection_checks.val =
      Portfolio.selectionWork out.turn.cursor.slot.val := by
  cases h with
  | capped | exhausted => simp [Turn.cursor]
  | served slot count turn hslot hcount hselected =>
    have hn : turn.cursor.slot = slot := by
      cases hselected with
      | idle => exact place_slot _ _ _ _
      | event active event => rw [eventTurn_cursor, place_slot]
    simp only [hn, hslot, hcount, Portfolio.selectionWork]

private theorem TickAt.live_count {branch : Side → Program} {q : Rel} {state : CompetingSearch} {advice : Side} {out : Tick}
    (h : TickAtBy nm names branch q state advice out) (which : Side)
    (live : ∃ active, lane out.turn.cursor which = some active) :
    (eventsFor which [out]).length = (owners [out]).count which.key := by
  cases h with
  | capped | exhausted => rfl
  | served slot count turn hs hc ht =>
    cases ht with
    | idle hinactive =>
      rcases side_partition (choose advice state.slot.val) which with rfl | rfl
      · simp [Turn.cursor] at live
      · simp [eventsFor, reports, Turn.publication, owners, Turn.side?, side_key_other]
    | event active event hactive hnative hcorrect =>
      rcases side_partition (choose advice state.slot.val) which with rfl | rfl <;>
        simp [eventsFor, reports, eventTurn_publication, owners, eventTurn_side, side_key_other]

/-- Successful native observations under advice that can change on every slot.
The only resource premise is room for the selected live policy’s next step. -/
inductive ExecutionBy (nil : Sym) (branch : Side → Program) (q : Rel) (advice : Nat → Side) :
    CompetingSearch → List Tick → CompetingSearch → Prop where
  | nil (state : CompetingSearch) : ExecutionBy nil branch q advice state [] state
  | step (state : CompetingSearch) (tick : Tick) {rest after}
      (room : CanAdvance nil (branch (choose (advice state.slot.val) state.slot.val)) q
        (lane state (choose (advice state.slot.val) state.slot.val)))
      (native : state.tick (advice state.slot.val) = ok tick)
      (continuation : ExecutionBy nil branch q advice tick.turn.cursor rest after) :
      ExecutionBy nil branch q advice state (tick :: rest) after

abbrev Execution (nil : Sym) (P : Program) (q : Rel) := ExecutionBy nil (fun _ => P) q

structure AuditBy (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (branch : Side → Program) (q : Rel)
    (advice : Nat → Side) (before : CompetingSearch) (ticks : List Tick) (after : CompetingSearch) : Prop where
  cursorAt : CursorAtBy nm names branch q after
  ordered : ∀ side, LaneTrace (lane before side) (eventsFor side ticks) (lane after side)
  sound : ∀ packet ∈ reports ticks, SoundReport nm P q packet.2
  allocated : owners ticks = CompetingSchedule.owners
    (CompetingSchedule.guided (fun i => (advice i).key)) before.slot.val (owners ticks).length
  slot : after.slot.val = before.slot.val + (owners ticks).length
  live_count : ∀ side, (∃ active, lane after side = some active) →
    (eventsFor side ticks).length = (owners ticks).count side.key
  selection_checks : Portfolio.selectionWork before.slot.val + checks ticks = Portfolio.selectionWork after.slot.val

abbrev Audit (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) :=
  AuditBy nm names P (fun _ => P) q

private theorem sound_report_transport {P compiled : Program} {q : Rel} {event : search.SearchStep}
    (hsorts : compiled.sorts = P.sorts) (hpairs : compiled.pairs q = P.pairs q)
    (h : SoundReport nm compiled q event) : SoundReport nm P q event := by
  simpa only [SoundReport, SearchStep.pairs, hsorts, hpairs] using h

/-- Every run follows the declared reservation, preserves both ordered
private traces and publishes only sound pairs. A Complete event is exact for
the common source regardless of which lane or advice produced it. -/
theorem audit_by (hnm : Function.Injective nm) (hnames : Function.Injective names) {P : Program} {q : Rel}
    {branch : Side → Program} {advice : Nat → Side} {before after : CompetingSearch} {ticks : List Tick}
    (hsorts : ∀ side, (branch side).sorts = P.sorts) (hpairs : ∀ side, (branch side).pairs q = P.pairs q)
    (run : ExecutionBy (nm none) branch q advice before ticks after) (hs : CursorAtBy nm names branch q before) :
    AuditBy nm names P branch q advice before ticks after := by
  induction run with
  | nil cursor =>
    exact ⟨hs, fun _ => .nil _, by simp [reports], rfl, by simp [owners], fun _ _ => rfl, by simp [checks]⟩
  | @step cursor tick tail after hr hn _ ih =>
    have ht : TickAtBy nm names branch q cursor (advice cursor.slot.val) tick :=
      (WP.spec_ok tick).mp (hn ▸ tick_spec_by hnm hnames cursor (advice cursor.slot.val) hs hr)
    have htail := ih (TickAt.cursor_at ht hs)
    have howners := TickAt.ordered_owner ht
    have htrace : owners (tick :: tail) = owners [tick] ++ owners tail := by
      change owners ([tick] ++ tail) = _
      simp only [owners, List.filterMap_append]
    have hevents (side : Side) : eventsFor side (tick :: tail) = eventsFor side [tick] ++ eventsFor side tail := by
      change eventsFor side ([tick] ++ tail) = _
      simp only [eventsFor, reports, List.filterMap_append]
    refine ⟨htail.cursorAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro side
      rw [hevents side]
      exact (TickAt.project ht side).append (htail.ordered side)
    · intro packet hp
      cases he : tick.turn.publication with
      | none =>
        apply htail.sound packet
        simpa [reports, he] using hp
      | some stamped =>
        have hm : packet ∈ stamped :: reports tail := by simpa [reports, he] using hp
        rcases List.mem_cons.mp hm with rfl | hm
        · cases packet with
          | mk side event => exact sound_report_transport (hsorts side) (hpairs side) (TickAt.sound ht he)
        · exact htail.sound packet hm
    · rw [htrace, List.length_append, CompetingSchedule.owners_append, ← howners.2, ← htail.allocated, ← howners.1]
    · rw [htrace, List.length_append, htail.slot, howners.2, Nat.add_assoc]
    · intro side live
      rw [hevents side, htrace, List.length_append, List.count_append,
        TickAt.live_count ht side ((htail.ordered side).before_live live), htail.live_count side live]
    · have hc := TickAt.checks_eq ht
      have hrest := htail.selection_checks
      simp only [checks, List.map_cons, List.sum_cons] at hrest ⊢
      omega

theorem audit (hnm : Function.Injective nm) (hnames : Function.Injective names) {P : Program} {q : Rel}
    {advice : Nat → Side} {before after : CompetingSearch} {ticks : List Tick}
    (run : Execution (nm none) P q advice before ticks after) (hs : CursorAt nm names P q before) :
    Audit nm names P q advice before ticks after :=
  audit_by hnm hnames (fun _ => rfl) (fun _ => rfl) run hs

theorem Audit.standalone_reports {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (side : Side) (arena : store.Store) :
    runLane (nm none) P q arena (eventsFor side ticks).length (lane before side) = ok (eventsFor side ticks) :=
  (h.ordered side).standalone (nm none) P q arena

theorem Audit.public_union_sound {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) :
    (⋃ packet ∈ reports ticks, packet.2.pairs nm P) ⊆ P.pairs q := by
  simp only [Set.iUnion_subset_iff]
  exact fun packet hp => (h.sound packet hp).1

theorem Audit.complete_report {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) {side : Side} {depth : Usize}
    {answers : eval.Answers} {session : eval.Unfolding}
    (hp : (side, .Complete depth answers session) ∈ reports ticks) :
    rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q :=
  (h.sound _ hp).2 trivial

theorem Audit.required_reservation {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (hzero : before.slot.val = 0)
    (n : Nat) (hhorizon : (owners ticks).length = 2 * n) :
    n ≤ (owners ticks).count .required := by
  conv_rhs => rw [h.allocated, hzero, hhorizon]
  exact CompetingSchedule.guided_required_bound _ n

theorem Audit.alternative_reservation {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (hzero : before.slot.val = 0)
    (n : Nat) (hhorizon : (owners ticks).length = 4 * n) :
    n ≤ (owners ticks).count .alternative := by
  conv_rhs => rw [h.allocated, hzero, hhorizon]
  exact CompetingSchedule.guided_alternative_bound _ n

theorem Audit.equal_reservation {P : Program} {q : Rel} {branch : Side → Program} {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q (fun _ => .Alternative) before ticks after) (hzero : before.slot.val = 0)
    (n : Nat) (hhorizon : (owners ticks).length = 2 * n) :
    (owners ticks).count .required = n ∧ (owners ticks).count .alternative = n := by
  have hg : CompetingSchedule.guided (fun _ => (Side.Alternative : Side).key) = CompetingSchedule.alternate := by
    funext slot
    exact (choose_key (fun _ => .Alternative) slot).symm.trans (choose_alternating slot)
  have howners := h.allocated
  rw [hg, hzero, hhorizon] at howners
  rw [howners]
  exact CompetingSchedule.alternate_visits n

theorem Audit.required_live_progress {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (hzero : before.slot.val = 0)
    (n : Nat) (hhorizon : (owners ticks).length = 2 * n) (hlive : ∃ active, after.required = some active) :
    n ≤ (eventsFor .Required ticks).length := by
  rw [h.live_count .Required hlive]
  exact Audit.required_reservation h hzero n hhorizon

theorem Audit.alternative_live_progress {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (hzero : before.slot.val = 0)
    (n : Nat) (hhorizon : (owners ticks).length = 4 * n) (hlive : ∃ active, after.alternative = some active) :
    n ≤ (eventsFor .Alternative ticks).length := by
  rw [h.live_count .Alternative hlive]
  exact Audit.alternative_reservation h hzero n hhorizon

theorem Audit.selection_budget {P : Program} {q : Rel} {branch : Side → Program} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) (hzero : before.slot.val = 0) :
    checks ticks ≤ 2 * (owners ticks).length := by
  have hc := h.selection_checks
  rw [hzero, Portfolio.selectionWork, Nat.zero_add, h.slot, hzero, Nat.zero_add] at hc
  rw [hc]
  exact Portfolio.selectionWork_le _

end RwLogVerified.LiveCompeting
