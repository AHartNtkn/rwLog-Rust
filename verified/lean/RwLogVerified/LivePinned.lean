import RwLogVerified.LiveLinearized

/-! Finite-horizon coverage and completion for native competing search. -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified.LivePinned

open RwLogVerified.RequiredSchedule RwLogVerified.LiveCompeting
open competing_search (Side Lane CompetingSearch Turn Tick)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Each policy that the native scheduler can select has the pinned
observation and completion obligations on its own source program. -/
theorem policy_observes_pinned (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (mode : required_schedule.Policy) :
    (policy nil P q arena mode).pairs = (pinnedPolicy nil P q).pairs ∧
      (policy nil P q arena mode).closes = (pinnedPolicy nil P q).closes := by
  cases mode <;> exact ⟨rfl, rfl⟩

def publicEvents (ticks : List Tick) : List SearchStep := (reports ticks).map Prod.snd

private theorem eventsFor_mem_public {ticks : List Tick} {side : Side} {event : SearchStep}
    (h : event ∈ eventsFor side ticks) : event ∈ publicEvents ticks := by
  obtain ⟨packet, hpacket, he⟩ := List.mem_filterMap.mp h
  rcases packet with ⟨other, observed⟩
  change (if other.key = side.key then some observed else none) = some event at he
  split at he
  · exact List.mem_map.mpr ⟨(other, observed), hpacket, Option.some.inj he⟩
  · simp at he

private theorem side_partition (selected which : Side) : which = selected ∨ which = selected.other := by
  cases selected <;> cases which <;> simp [Side.other]

private theorem side_key_other (side : Side) : side.key ≠ side.other.key := by
  cases side <;> decide

private theorem eventTurn_eq (side : Side) (active : Lane) (other : Option Lane) (slot : Usize)
    (event : SearchStep) :
    (eventTurn side active other slot event).publication = some (side, event) ∧
      (eventTurn side active other slot event).cursor = place side (nextLane active event) other slot := by
  cases event <;> simp [eventTurn, Turn.publication, Turn.cursor, nextLane, SearchStep.next]

/-- Preserve the per-step obligations from the actual selected native calls.
The ordinary audit also retains their exact ordered native trace. -/
inductive WitnessedTrace (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel) :
    Option Lane → List SearchStep → Option Lane → Prop where
  | nil (cursor : Option Lane) : WitnessedTrace nm names P q cursor [] cursor
  | step (active : Lane) (event : SearchStep) {events after}
      (correct : PolicyStep nm names
        (policy (nm none) P q active.search.unfolding.arena active.policy) active.search event)
      (tail : WitnessedTrace nm names P q (nextLane active event) events after) :
      WitnessedTrace nm names P q (some active) (event :: events) after

private theorem WitnessedTrace.append {P : Program} {q : Rel}
    {before middle after : Option Lane} {first rest : List SearchStep}
    (h : WitnessedTrace nm names P q before first middle)
    (ht : WitnessedTrace nm names P q middle rest after) :
    WitnessedTrace nm names P q before (first ++ rest) after := by
  induction h with
  | nil => exact ht
  | step active event hc _ ih => exact .step active event hc (ih ht)

private theorem tickWitness {branch : Side → Program} {q : Rel} {state : CompetingSearch}
    {advice : Side} {out : Tick} (h : TickAtBy nm names branch q state advice out) (which : Side) :
    WitnessedTrace nm names (branch which) q
      (lane state which) (eventsFor which [out]) (lane out.turn.cursor which) := by
  cases h with
  | capped | exhausted => exact .nil _
  | served slot count turn hs hc ht =>
    let picked := choose advice state.slot.val
    cases ht with
    | idle hi =>
      change WitnessedTrace nm names (branch which) q (lane state which) []
        (lane (place picked none (lane state picked.other) slot) which)
      rcases side_partition picked which with rfl | rfl
      · rw [place_lane, hi]; exact .nil _
      · rw [place_other]; exact .nil _
    | event active event hactive hnative hcorrect =>
      have ⟨hpublication, hcursor⟩ :=
        eventTurn_eq (choose advice state.slot.val) active (lane state (choose advice state.slot.val).other) slot event
      rcases side_partition (choose advice state.slot.val) which with rfl | rfl
      · simp only [eventsFor, reports, List.filterMap_cons, hpublication, List.filterMap_nil,
          ite_true, hcursor, place_lane, hactive]
        exact .step active event hcorrect (.nil _)
      · simp only [eventsFor, reports, List.filterMap_cons, hpublication, List.filterMap_nil,
          side_key_other, ite_false, hcursor, place_other]
        exact .nil _

theorem execution_witnessed (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} {advice : Nat → Side} {before after : CompetingSearch} {ticks : List Tick}
    (run : ExecutionBy (nm none) branch q advice before ticks after)
    (hs : CursorAtBy nm names branch q before) (side : Side) :
    WitnessedTrace nm names (branch side) q (lane before side) (eventsFor side ticks) (lane after side) := by
  induction run with
  | nil => exact .nil _
  | @step cursor tick rest after hr hn _ ih =>
    have ht := (WP.spec_ok tick).mp (hn ▸ tick_spec_by hnm hnames cursor (advice cursor.slot.val) hs hr)
    have hevents : eventsFor side (tick :: rest) = eventsFor side [tick] ++ eventsFor side rest := by
      change eventsFor side ([tick] ++ rest) = _
      simp only [eventsFor, reports, List.filterMap_append]
    rw [hevents]
    exact (tickWitness ht side).append (ih (TickAt.cursor_at ht hs))

private theorem trace_live_before {before after : Option Lane} {events : List SearchStep}
    (h : LaneTrace before events after) (hlive : ∃ x, after = some x) : ∃ x, before = some x := by
  cases h with
  | nil => exact hlive
  | step active => exact ⟨active, rfl⟩

private theorem witnessed_live_before {P : Program} {q : Rel} {before after : Option Lane} {events : List SearchStep}
    (h : WitnessedTrace nm names P q before events after) (hlive : ∃ x, after = some x) : ∃ x, before = some x := by
  cases h with
  | nil => exact hlive
  | step active => exact ⟨active, rfl⟩

private theorem eventsFor_length (side : Side) (ticks : List Tick) :
    (eventsFor side ticks).length ≤ ticks.length := by
  exact (List.length_filterMap_le _ _).trans (List.length_filterMap_le _ _)

private theorem WitnessedTrace.stays_live {P : Program} {q : Rel}
    {before after : Option Lane} {events : List SearchStep}
    (h : WitnessedTrace nm names P q before events after) {initial : Lane}
    (hbefore : before = some initial)
    (hroom : initial.search.depth.val + events.length ≤ Usize.max)
    (hopen : ∀ event ∈ events, ¬ event.isComplete) : ∃ active, after = some active := by
  induction h generalizing initial with
  | nil => exact ⟨initial, hbefore⟩
  | @step active event rest after hc ht ih =>
    cases hbefore
    have hnot := hopen event List.mem_cons_self
    cases hn : event.next with
    | none =>
      have hlast := hc.exhausted_depth hn hnot
      simp only [List.length_cons] at hroom
      omega
    | some next =>
      have hnext := (hc.next_state hn).2.1
      have hs : nextLane active event = some {active with search := next} := by simp [nextLane, hn]
      exact ih hs (by simp only [List.length_cons] at hroom; dsimp only; omega)
        (fun e he => hopen e (List.mem_cons_of_mem _ he))

private theorem WitnessedTrace.step_at {P : Program} {q : Rel}
    {before after : Option Lane} {events : List SearchStep}
    (h : WitnessedTrace nm names P q before events after) {initial : Lane}
    (hbefore : before = some initial) (depth : Nat) (hdepth : depth < events.length) :
    ∃ active : Lane, ∃ event ∈ events, active.search.depth.val = initial.search.depth.val + depth ∧
      PolicyStep nm names (policy (nm none) P q active.search.unfolding.arena active.policy) active.search event := by
  induction h generalizing initial depth with
  | nil => simp at hdepth
  | @step active event rest after hc ht ih =>
    cases hbefore
    cases depth with
    | zero => exact ⟨active, event, List.mem_cons_self, rfl, hc⟩
    | succ depth =>
      cases hn : event.next with
      | none =>
        have he : nextLane active event = none := by simp [nextLane, hn]
        rw [he] at ht
        cases ht
        simp at hdepth
      | some next =>
        have hs : nextLane active event = some {active with search := next} := by simp [nextLane, hn]
        obtain ⟨stepped, observed, hm, hd, ho⟩ := ih hs depth (by simpa using hdepth)
        have hnext := (hc.next_state hn).2.1
        exact ⟨stepped, observed, List.mem_cons_of_mem _ hm, by dsimp only at hd; omega, ho⟩

private theorem execution_served (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} {advice : Nat → Side} {before after : CompetingSearch} {ticks : List Tick}
    (run : ExecutionBy (nm none) branch q advice before ticks after)
    (hs : CursorAtBy nm names branch q before) (hslot : before.slot.val + ticks.length ≤ Usize.max)
    (hlive : ∃ lane, after.required = some lane) :
    (owners ticks).length = ticks.length := by
  induction run with
  | nil => rfl
  | @step before tick tail after hr hn continuation ih =>
    have ht := (WP.spec_ok tick).mp (hn ▸ tick_spec_by hnm hnames before (advice before.slot.val) hs hr)
    have htail := execution_witnessed hnm hnames continuation (TickAt.cursor_at ht hs) .Required
    have hbefore := trace_live_before (TickAt.project ht .Required) (witnessed_live_before htail hlive)
    have hslot' := (TickAt.ordered_owner ht).2
    have hnextbound : tick.turn.cursor.slot.val + tail.length ≤ Usize.max := by
      have hsize : (owners [tick]).length ≤ 1 := by
        simpa only [owners, List.length_cons, List.length_nil, Nat.zero_add] using
          (List.length_filterMap_le (f := fun tick : Tick => tick.turn.side?.map Side.key) (l := [tick]))
      simp only [List.length_cons] at hslot
      omega
    have hcount := ih (TickAt.cursor_at ht hs) hnextbound hlive
    cases ht with
    | capped hcap => simp only [List.length_cons] at hslot; omega
    | exhausted hnone =>
      obtain ⟨active, ha⟩ := hbefore
      have hsome : (some active : Option Lane) = none := ha.symm.trans hnone.1
      cases hsome
    | served slot count turn hsucc hc hselected =>
      have ht : turn.side? = some (choose (advice before.slot.val) before.slot.val) := by
        cases hselected with
        | idle => rfl
        | event active event => cases event <;> rfl
      simp only [owners, ht, Option.map_some, List.filterMap_cons, List.length_cons]
      exact congrArg (· + 1) hcount

private theorem audit_public_correct {P : Program} {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick}
    (h : AuditBy nm names P branch q advice before ticks after) :
    searchPairs nm P (publicEvents ticks) ⊆ P.pairs q ∧
      ∀ event ∈ publicEvents ticks, event.isComplete → event.pairs nm P = P.pairs q := by
  constructor
  · simp only [searchPairs, Set.iUnion_subset_iff]
    intro event he
    obtain ⟨packet, hp, rfl⟩ := List.mem_map.mp he
    exact (h.sound packet hp).1
  · intro event he hc
    obtain ⟨packet, hp, rfl⟩ := List.mem_map.mp he
    exact (h.sound packet hp).2 hc

/-- Every representable horizon of twice the required rounds gives the
original pinned coverage, or an exact final report has already supplied it.
Advice may change at every selected slot. The alternate program may differ
syntactically if it preserves sorts and query meaning. -/
theorem pinned_of_execution (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : CompetingSearch} {ticks : List Tick} {initial : Lane} {rounds : Nat}
    (hsorts : ∀ side, (branch side).sorts = P.sorts) (hpairs : ∀ side, (branch side).pairs q = P.pairs q)
    (horiginal : branch .Required = P) (hs : CursorAtBy nm names branch q before)
    (hzero : before.slot.val = 0) (hstart : before.required = some initial) (hdepth : initial.search.depth.val = 0)
    (hbound : 2 * rounds ≤ Usize.max)
    (run : ExecutionBy (nm none) branch q advice before ticks after)
    (hhorizon : ticks.length = 2 * rounds ∨ SearchCompleted (publicEvents ticks)) :
    PinnedPrefixCorrect nm P q rounds (publicEvents ticks) := by
  have audit := audit_by hnm hnames hsorts hpairs run hs
  have ⟨hsound, hexact⟩ := audit_public_correct audit
  have hcoverage :
      (∀ k < rounds, (pinnedPolicy (nm none) P q).pairs (0 + k) ⊆ searchPairs nm P (publicEvents ticks)) ∧
      (∀ k < rounds, (pinnedPolicy (nm none) P q).closes (0 + k) → SearchCompleted (publicEvents ticks)) := by
    by_cases hcomplete : SearchCompleted (publicEvents ticks)
    · obtain ⟨event, hm, hc⟩ := hcomplete
      have hfull : P.pairs q ⊆ searchPairs nm P (publicEvents ticks) := by
        rw [← hexact event hm hc]
        exact event_pairs_subset hm
      exact ⟨fun k _ => ((pinnedPolicy (nm none) P q).pairs_sound (0 + k)).trans hfull,
        fun _ _ _ => ⟨event, hm, hc⟩⟩
    have hlength := hhorizon.resolve_right hcomplete
    have htrace := execution_witnessed hnm hnames run hs .Required
    rw [horiginal] at htrace
    have hOpen : ∀ event ∈ eventsFor .Required ticks, ¬ event.isComplete :=
      fun event he hc => hcomplete ⟨event, eventsFor_mem_public he, hc⟩
    have hrequiredBound : initial.search.depth.val + (eventsFor .Required ticks).length ≤ Usize.max := by
      rw [hdepth, Nat.zero_add]
      exact (eventsFor_length _ _).trans (by simpa only [hlength] using hbound)
    have hlive := htrace.stays_live hstart hrequiredBound hOpen
    have hserved := execution_served hnm hnames run hs (by rwa [hzero, Nat.zero_add, hlength]) hlive
    have hprogress := Audit.required_live_progress audit hzero rounds (hserved.trans hlength) hlive
    have hvisit : ∀ k < rounds, ∃ event ∈ publicEvents ticks,
        (pinnedPolicy (nm none) P q).pairs k ⊆ event.pairs nm P ∧
        ((pinnedPolicy (nm none) P q).closes k → event.isComplete) := by
      intro k hk
      obtain ⟨active, event, hm, hd, hc⟩ := htrace.step_at hstart k (hk.trans_le hprogress)
      have ⟨hp, hf⟩ := policy_observes_pinned (nm none) P q active.search.unfolding.arena active.policy
      rw [hdepth, Nat.zero_add] at hd
      refine ⟨event, eventsFor_mem_public hm, ?_, ?_⟩
      · simpa only [hp, hd] using hc.covered
      · simpa only [hf, hd] using hc.completes
    constructor
    · intro k hk
      obtain ⟨event, hm, hc, _⟩ := hvisit k hk
      simpa only [Nat.zero_add] using hc.trans (event_pairs_subset hm)
    · intro k hk hf
      obtain ⟨event, hm, _, hc⟩ := hvisit k hk
      exact ⟨event, hm, hc (by simpa only [Nat.zero_add] using hf)⟩
  exact ⟨hsound, hexact, hcoverage.1, hcoverage.2⟩

private def finishes (tick : Tick) : Bool :=
  match tick.turn with
  | .Complete .. => true
  | _ => false

private theorem publicEvents_cons (tick : Tick) (ticks : List Tick) :
    publicEvents (tick :: ticks) = publicEvents [tick] ++ publicEvents ticks := by
  change publicEvents ([tick] ++ ticks) = _
  simp only [publicEvents, reports, List.filterMap_append, List.map_append]

private theorem finishes_iff (tick : Tick) :
    finishes tick = true ↔ SearchCompleted (publicEvents [tick]) := by
  cases tick with
  | mk count turn =>
    cases turn <;> simp [finishes, publicEvents, reports, Turn.publication, SearchCompleted, SearchStep.isComplete]

/-- Run the executable native tick for at most the given number of slots.
The caller may stop as soon as either lane publishes an exact completion. -/
def observe (advice : Nat → Side) (state : CompetingSearch) : Nat → Result (List Tick × CompetingSearch)
  | 0 => ok ([], state)
  | fuel + 1 => do
    let tick ← state.tick (advice state.slot.val)
    if finishes tick then
      ok ([tick], tick.turn.cursor)
    else
      let (rest, after) ← observe advice tick.turn.cursor fuel
      ok (tick :: rest, after)

/-- Room only for a selected live action reachable before the requested horizon
and before any successful completion. Alternative arena and policy budgets are
checked on those actual reachable states. -/
def PrefixRoom (nil : Sym) (branch : Side → Program) (q : Rel) (advice : Nat → Side)
    (before : CompetingSearch) (fuel : Nat) : Prop :=
  ∀ {ticks after}, ExecutionBy nil branch q advice before ticks after → ticks.length < fuel →
    ¬ SearchCompleted (publicEvents ticks) →
    CanAdvance nil (branch (choose (advice after.slot.val) after.slot.val))
      q (lane after (choose (advice after.slot.val) after.slot.val))

private theorem resultOfSpec {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis error cont => exact (WP.spec_vis error cont |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem observe_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} (advice : Nat → Side) (before : CompetingSearch) (fuel : Nat)
    (hs : CursorAtBy nm names branch q before) (hroom : PrefixRoom (nm none) branch q advice before fuel) :
    observe advice before fuel ⦃ ticks after =>
      ExecutionBy (nm none) branch q advice before ticks after ∧ ticks.length ≤ fuel ∧
        (ticks.length = fuel ∨ SearchCompleted (publicEvents ticks)) ⦄ := by
  induction fuel generalizing before with
  | zero =>
    rw [observe, WP.spec_ok]
    exact ⟨.nil _, Nat.le_refl _, Or.inl rfl⟩
  | succ fuel ih =>
    have hr := hroom (.nil before) (by simp) (by simp [publicEvents, reports, SearchCompleted])
    obtain ⟨tick, hn, ht⟩ := resultOfSpec (tick_spec_by hnm hnames before (advice before.slot.val) hs hr)
    rw [observe, hn, bind_ok]
    by_cases hf : finishes tick = true
    · rw [ite_eq_left hf, WP.spec_ok]
      exact ⟨.step before tick hr hn (.nil _), by simp, Or.inr ((finishes_iff tick).mp hf)⟩
    · rw [ite_eq_right hf]
      have hnext : PrefixRoom (nm none) branch q advice tick.turn.cursor fuel := by
        intro ticks after run hlength hopen
        refine hroom (.step before tick hr hn run) (by simpa using hlength) ?_
        rintro ⟨event, hm, hc⟩
        rw [publicEvents_cons, List.mem_append] at hm
        exact hm.elim (fun h => hf ((finishes_iff tick).mpr ⟨event, h, hc⟩))
          (fun h => hopen ⟨event, h, hc⟩)
      step with ih tick.turn.cursor (TickAt.cursor_at ht hs) hnext as ⟨ticks, after, run, hlength, hend⟩
      refine ⟨.step before tick hr hn run, by simpa using hlength, ?_⟩
      rcases hend with hend | ⟨event, hm, hc⟩
      · exact Or.inl (by simp [hend])
      · exact Or.inr ⟨event, by rw [publicEvents_cons]; exact List.mem_append.mpr (Or.inr hm), hc⟩

/-- End-to-end contract for the actual observed native ticks. The source-level
round count is protected even when successful early completion comes from
another verified lane. -/
theorem observe_pinned (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel}
    (advice : Nat → Side) (before : CompetingSearch) (rounds : Nat) (initial : Lane)
    (hsorts : ∀ side, (branch side).sorts = P.sorts) (hpairs : ∀ side, (branch side).pairs q = P.pairs q)
    (horiginal : branch .Required = P) (hs : CursorAtBy nm names branch q before)
    (hzero : before.slot.val = 0) (hstart : before.required = some initial) (hdepth : initial.search.depth.val = 0)
    (hbound : 2 * rounds ≤ Usize.max) (hroom : PrefixRoom (nm none) branch q advice before (2 * rounds)) :
    observe advice before (2 * rounds) ⦃ ticks after =>
      ExecutionBy (nm none) branch q advice before ticks after ∧ ticks.length ≤ 2 * rounds ∧
        PinnedPrefixCorrect nm P q rounds (publicEvents ticks) ⦄ := by
  refine WP.spec_mono (observe_spec hnm hnames advice before _ hs hroom) ?_
  rintro ⟨ticks, after⟩ ⟨run, hlength, hstop⟩
  exact ⟨run, hlength, pinned_of_execution hnm hnames hsorts hpairs horiginal hs hzero hstart hdepth hbound run hstop⟩

/-- The original lane keeps the same symbolic guarantee when the alternate
lane is the result of checked linearization. -/
theorem observe_linearized (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P compiled : Program} {q : Rel} (advice : Nat → Side) (before : CompetingSearch) (rounds : Nat)
    (initial : Lane) (meaning : LiveLinearized.MeaningEq P compiled)
    (hs : CursorAtBy nm names (LiveLinearized.lanePrograms P compiled) q before)
    (hzero : before.slot.val = 0) (hstart : before.required = some initial) (hdepth : initial.search.depth.val = 0)
    (hbound : 2 * rounds ≤ Usize.max)
    (hroom : PrefixRoom (nm none) (LiveLinearized.lanePrograms P compiled) q advice before (2 * rounds)) :
    observe advice before (2 * rounds) ⦃ ticks after =>
      ExecutionBy (nm none) (LiveLinearized.lanePrograms P compiled) q advice before ticks after ∧
        ticks.length ≤ 2 * rounds ∧ PinnedPrefixCorrect nm P q rounds (publicEvents ticks) ⦄ := by
  apply observe_pinned hnm hnames advice before rounds initial _ _ rfl hs hzero hstart hdepth hbound hroom
  · intro side
    cases side
    · rfl
    · exact meaning.sorts
  · intro side
    cases side
    · rfl
    · exact meaning.pairs q

/-- The checked launch retains the original query in the required lane. Both
policies interpret their answers with the source sorts and query meaning. -/
structure PinnedStartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (branch : Side → Program) (q : Rel) (before : CompetingSearch) : Prop where
  sorts : ∀ side, (branch side).sorts = P.sorts
  pairs : ∀ side, (branch side).pairs q = P.pairs q
  original : branch .Required = P
  cursor : CursorAtBy nm names branch q before
  slot : before.slot.val = 0
  required : ∃ initial, before.required = some initial ∧ initial.search.depth.val = 0

theorem start_pinned_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (required alternative : required_schedule.Policy)
    (hs : UnfoldingAt nm names P session)
    (hd : SourceValidation.DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hr : Room session.arena (SourceValidation.checkBudget P q)) :
    competing_search.CompetingSearch.start session query required alternative ⦃ out =>
      match out with
      | .Invalid snapshot => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session snapshot
      | .Ready before => P.WellFormed q ∧ PinnedStartAt nm names P (fun _ => P) q before ⦄ := by
  refine WP.spec_mono (start_spec hnm session P q query required alternative hs hd hq hsorts hrequired halternative hr) ?_
  intro out h
  cases out with
  | Invalid => exact h
  | Ready =>
    obtain ⟨hwf, hc, hz, left, _, hl, _, _, _, hdepth, _, _, _, _⟩ := h
    exact ⟨hwf, fun _ => rfl, fun _ => rfl, rfl, hc, hz, left, hl, hdepth⟩

theorem start_linearized_pinned_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (required alternative : required_schedule.Policy) (index : Usize)
    (hs : UnfoldingAt nm names P session)
    (hd : SourceValidation.DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hrequired : PolicySymbolsAt nm P required) (halternative : PolicySymbolsAt nm P alternative)
    (hr : Room session.arena (SourceValidation.checkBudget P q)) :
    competing_search.CompetingSearch.start_linearized session query required alternative index ⦃ out =>
      match out with
      | .Invalid snapshot => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session snapshot
      | .Ready _ before => P.WellFormed q ∧
          ∃ compiled, PinnedStartAt nm names P (LiveLinearized.lanePrograms P compiled) q before ⦄ := by
  refine WP.spec_mono
    (LiveLinearized.start_linearized_spec hnm session P q query required alternative index
      hs hd hq hsorts hrequired halternative hr) ?_
  intro out h
  cases out with
  | Invalid => exact h
  | Ready =>
    obtain ⟨hwf, hz, compiled, left, _, hl, _, _, _, _, _, hdepth, _, _, hf, hc⟩ := h
    refine ⟨hwf, compiled, ?_, ?_, rfl, hc, hz, left, hl, hdepth⟩
    · intro side
      cases side
      · rfl
      · exact hf.meaning.sorts
    · intro side
      cases side
      · rfl
      · exact hf.meaning.pairs q

theorem PinnedStartAt.observe_pinned (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {before : CompetingSearch}
    (start : PinnedStartAt nm names P branch q before) (advice : Nat → Side) (rounds : Nat)
    (hbound : 2 * rounds ≤ Usize.max) (hroom : PrefixRoom (nm none) branch q advice before (2 * rounds)) :
    observe advice before (2 * rounds) ⦃ ticks after =>
      ExecutionBy (nm none) branch q advice before ticks after ∧ ticks.length ≤ 2 * rounds ∧
        PinnedPrefixCorrect nm P q rounds (publicEvents ticks) ⦄ := by
  obtain ⟨initial, hstart, hdepth⟩ := start.required
  exact LivePinned.observe_pinned hnm hnames advice before rounds initial start.sorts start.pairs start.original
    start.cursor start.slot hstart hdepth hbound hroom

/-- Whole symbolic-family coverage for a source derivation, at a horizon
chosen from that derivation. A checked final report from either lane suffices. -/
theorem PinnedStartAt.covers_reference_derivation (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {before : CompetingSearch}
    (start : PinnedStartAt nm names P branch q before) (advice : Nat → Side) {a : Span}
    (hd : Epoch1.Reference.Derives (Epoch1.ofProgram P) (Epoch1.ofRel q) (Epoch1.Span.ofSource a)) :
    ∃ rounds, 2 * rounds ≤ Usize.max → PrefixRoom (nm none) branch q advice before (2 * rounds) →
      observe advice before (2 * rounds) ⦃ ticks _after =>
        a.denAt P.sorts.interp ⊆ searchPairs nm P (publicEvents ticks) ⦄ := by
  obtain ⟨rounds, hcover⟩ := pinned_covers_reference_derivation (nm := nm) hd
  refine ⟨rounds, fun hbound hr => WP.spec_mono (start.observe_pinned hnm hnames advice rounds hbound hr) ?_⟩
  rintro ⟨ticks, after⟩ ⟨_, _, hp⟩
  exact hcover hp

theorem PinnedStartAt.covers_reference_emission (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {before : CompetingSearch}
    (start : PinnedStartAt nm names P branch q before) (advice : Nat → Side) {depth : Nat} {a : Span}
    (ha : a ∈ EpochTrace.runtime.emitted (EpochTrace.runtime.init P q) depth) :
    ∃ rounds, 2 * rounds ≤ Usize.max → PrefixRoom (nm none) branch q advice before (2 * rounds) →
      observe advice before (2 * rounds) ⦃ ticks _after =>
        a.denAt P.sorts.interp ⊆ searchPairs nm P (publicEvents ticks) ⦄ := by
  obtain ⟨rounds, hcover⟩ := pinned_covers_reference_emission (nm := nm) ha
  refine ⟨rounds, fun hbound hr => WP.spec_mono (start.observe_pinned hnm hnames advice rounds hbound hr) ?_⟩
  rintro ⟨ticks, after⟩ ⟨_, _, hp⟩
  exact hcover hp

/-- Any termination witness of the pinned reference supplies a slot horizon
for a public exact completion under arbitrary advice. The resource premises
ensure that horizon and its selected actions fit the native representation. -/
theorem PinnedStartAt.preserves_reference_completion (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {before : CompetingSearch}
    (start : PinnedStartAt nm names P branch q before) (advice : Nat → Side)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ rounds, 2 * rounds ≤ Usize.max → PrefixRoom (nm none) branch q advice before (2 * rounds) →
      observe advice before (2 * rounds) ⦃ ticks after =>
        ExecutionBy (nm none) branch q advice before ticks after ∧ ticks.length ≤ 2 * rounds ∧
        SearchCompleted (publicEvents ticks) ∧ searchPairs nm P (publicEvents ticks) = P.pairs q ⦄ := by
  obtain ⟨depth, hfinal⟩ := (EpochTrace.terminates_iff_finalRound (P := P) (q := q)).mp
    ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hbound hr => WP.spec_mono (start.observe_pinned hnm hnames advice (depth + 1) hbound hr) ?_⟩
  rintro ⟨ticks, after⟩ ⟨hrun, hlength, hp⟩
  have hclosed : (pinnedPolicy (nm none) P q).closes (0 + depth) := by
    rw [Nat.zero_add]
    exact Or.inr hfinal
  have hcomplete := hp.completes depth (Nat.lt_succ_self _) hclosed
  obtain ⟨event, hm, hc⟩ := hcomplete
  refine ⟨hrun, hlength, ⟨event, hm, hc⟩, Set.Subset.antisymm hp.sound ?_⟩
  rw [← hp.final_exact event hm hc]
  exact event_pairs_subset hm

/-- A completed public observation has exactly the denotation of the pinned
reference enumeration. -/
theorem completed_equals_reference {P : Program} {q : Rel} {rounds : Nat} {ticks : List Tick}
    (hwf : P.WellFormed q) (hp : PinnedPrefixCorrect nm P q rounds (publicEvents ticks))
    (hcomplete : SearchCompleted (publicEvents ticks)) :
    searchPairs nm P (publicEvents ticks) = EpochTrace.runtime.allEmittedPairs P q := by
  obtain ⟨event, hm, hc⟩ := hcomplete
  rw [← hp.final_eq_emitted hm hc, hp.final_exact event hm hc, EpochTrace.allEmittedPairs_eq_pairs hwf]

end RwLogVerified.LivePinned
