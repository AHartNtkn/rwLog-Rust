import RwLogVerified.RequiredScheduleTrace

/-! The required native observation sequence is exactly the observation
sequence of running that native policy alone for the reserved prefix. -/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.RequiredScheduleTrace

open rwlog_core rwlog_core.search RwLog RwLog.Optimized
open RwLogVerified.RequiredSchedule

private theorem result_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private def nativePolicyStep (model : required_schedule.Policy) (state : search.Search) :
    Result search.SearchStep :=
  match model with
  | .Planned cap => search.Search.advance_planned state cap
  | .Word symbols cap => search.Search.advance_word state symbols cap
  | .Optimized config => required_schedule.ScheduledConfig.advance config state
  | .Preimage config => required_schedule.ScheduledPreimage.advance config state

private theorem nativePolicyStep_eq (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (model : required_schedule.Policy) (state : search.Search) :
    nativePolicyStep model state = (policy nil P q arena model).advance state := by
  cases model with
  | Planned _ | Word _ _ => rfl
  | Optimized config => exact scheduledConfig_advance_eq config state
  | Preimage config => exact scheduledPreimage_advance_eq config state

private def wrapRequired (state : Scheduled) (nextSlot : Usize) :
    search.SearchStep → required_schedule.Slot
  | .Emitted d a next => .Emitted d a { state with required := next, slot := nextSlot }
  | .Complete d a u => .Complete d a u
  | .DepthLimit d a u => .DepthLimit d a u

private theorem reserved_tick_eq (state : Scheduled) (hslot : state.slot.val < Usize.max)
    (howner : (Portfolio.select state.slot.val).1 = 0) :
    ∃ nextSlot, nextSlot.val = state.slot.val + 1 ∧
      required_schedule.ScheduledSearch.tick state = (do
        let event ← nativePolicyStep state.policy state.required
        ok (wrapRequired state nextSlot event)) := by
  have hne : state.slot ≠ core.num.Usize.MAX := by
    intro he
    rw [he] at hslot
    exact (Nat.lt_irrefl Usize.max) hslot
  obtain ⟨chosen, hc, hchosen⟩ := result_of_spec (portfolio_select_spec state.slot)
  obtain ⟨owner, checks⟩ := chosen
  have hzero : owner = 0#usize := by
    apply UScalar.eq_of_val_eq
    change owner.val = 0
    exact (congrArg Prod.fst hchosen).trans howner
  have hadd : state.slot.val + (1#usize).val ≤ Usize.max := by
    change state.slot.val + 1 ≤ Usize.max
    omega
  obtain ⟨nextSlot, hnextSlot, hnextVal⟩ := result_of_spec
    (Usize.add_spec (x := state.slot) (y := 1#usize) hadd)
  refine ⟨nextSlot, hnextVal, ?_⟩
  rw [required_schedule.ScheduledSearch.tick, ite_eq_right hne, hc]
  simp only [Aeneas.Std.bind_ok, hnextSlot]
  change (if owner = 0#usize then _ else _) = _
  rw [ite_eq_left hzero]
  cases hmodel : state.policy <;>
    change Aeneas.Std.bind (Aeneas.Std.bind _ _) _ = _
  all_goals
    rw [Aeneas.Std.bind_assoc]
    simp only [nativePolicyStep]
    apply congrArg (Aeneas.Std.bind _)
    funext event
    rw [Aeneas.Std.bind_ok]
    cases event <;> simp [wrapRequired, hmodel]

private theorem speculative_tick_eq (state : Scheduled) (hslot : state.slot.val < Usize.max)
    (howner : (Portfolio.select state.slot.val).1 ≠ 0) :
    ∃ next, required_schedule.ScheduledSearch.tick state = ok (.Speculated next) ∧
      next.slot.val = state.slot.val + 1 ∧ next.required = state.required ∧ next.policy = state.policy := by
  have hne : state.slot ≠ core.num.Usize.MAX := by
    intro he
    rw [he] at hslot
    exact (Nat.lt_irrefl Usize.max) hslot
  obtain ⟨chosen, hc, hchosen⟩ := result_of_spec (portfolio_select_spec state.slot)
  obtain ⟨owner, checks⟩ := chosen
  have hzero : owner ≠ 0#usize := by
    intro hz
    apply howner
    rw [hz] at hchosen
    exact (congrArg Prod.fst hchosen).symm
  have hadd : state.slot.val + (1#usize).val ≤ Usize.max := by
    change state.slot.val + 1 ≤ Usize.max
    omega
  obtain ⟨nextSlot, hnextSlot, hnextVal⟩ := result_of_spec
    (Usize.add_spec (x := state.slot) (y := 1#usize) hadd)
  obtain ⟨preview, hpreview, _⟩ := result_of_spec (preview_tick_spec state.preview)
  refine ⟨{state with slot := nextSlot, preview}, ?_, hnextVal, rfl, rfl⟩
  rw [required_schedule.ScheduledSearch.tick, ite_eq_right hne, hc]
  simp only [Aeneas.Std.bind_ok, hnextSlot, hpreview]
  change (if owner = 0#usize then _ else _) = _
  exact ite_eq_right hzero

private theorem visits_next (slot fuel : Nat) (hslot : slot < Usize.max) :
    availableVisits slot (fuel + 1) =
      (if (Portfolio.select slot).1 = 0 then 1 else 0) + availableVisits (slot + 1) fuel := by
  have hmin : min (fuel + 1) (Usize.max - slot) =
      min fuel (Usize.max - (slot + 1)) + 1 := by omega
  unfold availableVisits
  rw [hmin]
  rfl

private theorem visits_zero (slot : Nat) : availableVisits slot 0 = 0 := by
  simp [availableVisits, RequiredSchedule.requiredVisits]

private theorem visits_limit (fuel : Nat) : availableVisits Usize.max fuel = 0 := by
  simp [availableVisits, RequiredSchedule.requiredVisits]

private theorem result_bind_eq {α β : Type} (m : Result α) (f : α → Result β) :
    (Bind.bind m f) = Aeneas.Std.bind m f := rfl

/-- The projected scheduled reports are exactly those from running the same
native policy alone for the available protected visits. -/
theorem observe_reports_eq (nil : Sym) (P : Program) (q : Rel) (initial : store.Store)
    (state : Scheduled) (slots : Usize) :
    (do
      let trace ← required_schedule_trace.observe state slots
      ok (reports trace)) =
    (do
      let events ← runPolicy (policy nil P q initial state.policy) state.required
        (availableVisits state.slot.val slots.val)
      ok (events.map Report.ofEvent)) := by
  rw [required_schedule_trace.observe]
  by_cases hzero : slots = 0#usize
  · rw [ite_eq_left hzero]
    have hz : slots.val = 0 := by rw [hzero]; rfl
    rw [hz, visits_zero, runPolicy]
    simp [Aeneas.Std.bind_ok, reports]
  rw [ite_eq_right hzero]
  by_cases hmax : state.slot = core.num.Usize.MAX
  · have hs : state.slot.val = Usize.max := by rw [hmax]; rfl
    have ht : required_schedule.ScheduledSearch.tick state = ok (.SlotLimit state) := by
      rw [required_schedule.ScheduledSearch.tick, ite_eq_left hmax]
    rw [ht, hs, visits_limit, runPolicy]
    simp [Aeneas.Std.bind_ok, reports]
  have hl : state.slot.val < Usize.max := by scalar_tac
  have hp : 0 < slots.val := by scalar_tac
  have hone : (1#usize).val ≤ slots.val := by
    change 1 ≤ slots.val
    omega
  obtain ⟨left, hsub, hleft, _⟩ := result_of_spec (Usize.sub_spec (x := slots) (y := 1#usize) hone)
  change left.val = slots.val - 1 at hleft
  have hsum : slots.val = left.val + 1 := by omega
  by_cases howner : (Portfolio.select state.slot.val).1 = 0
  · obtain ⟨nextSlot, hs, ht⟩ := reserved_tick_eq state hl howner
    rw [ht, hsum, visits_next _ _ hl, ite_eq_left howner, Nat.one_add, runPolicy]
    rw [← hs, ← nativePolicyStep_eq]
    simp only [result_bind_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    apply congrArg (Aeneas.Std.bind (nativePolicyStep state.policy state.required))
    funext event
    cases event with
    | Emitted depth answers next =>
      let cursor : Scheduled := {state with required := next, slot := nextSlot}
      have ih := observe_reports_eq nil P q initial cursor left
      simp only [wrapRequired, hsub, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc,
        reports, SearchStep.next, List.map_cons, Report.ofEvent]
      have hprepend := congrArg
        (fun outcome => Aeneas.Std.bind outcome (fun rs => ok (Report.emission depth answers :: rs))) ih
      change Aeneas.Std.bind (Aeneas.Std.bind _ _) _ =
        Aeneas.Std.bind (Aeneas.Std.bind _ _) _ at hprepend
      rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc] at hprepend
      simpa only [Aeneas.Std.bind_ok] using hprepend
    | Complete depth answers unfolding =>
      simp [wrapRequired, reports, SearchStep.next, Report.ofEvent]
    | DepthLimit depth answers unfolding =>
      simp [wrapRequired, reports, SearchStep.next, Report.ofEvent]
  · obtain ⟨next, ht, hs, hrequired, hpolicy⟩ := speculative_tick_eq state hl howner
    rw [ht, hsum, visits_next _ _ hl, ite_eq_right howner, Nat.zero_add, ← hs]
    have ih := observe_reports_eq nil P q initial next left
    rw [hrequired, hpolicy] at ih
    simpa only [Aeneas.Std.bind_ok, hsub] using ih
termination_by slots.val

end RwLogVerified.RequiredScheduleTrace
