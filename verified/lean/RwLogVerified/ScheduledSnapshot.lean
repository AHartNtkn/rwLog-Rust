import RwLogVerified.RequiredScheduleTrace
import RwLogVerified.SnapshotJoin

/-!
# Bounded snapshot work in spare native slots

A native slot keeps the existing protected value. Only its speculative
branch can service the snapshot. The native trace exposes side results
separately and gives back both cursors at the slot boundary.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.ScheduledSnapshot

open rwlog_core RwLog
open RwLogVerified.RequiredSchedule (ScheduledAt PolicySymbolsAt policy)
open RwLogVerified.RequiredScheduleTrace (Scheduled PrefixCorrect arenaBudget availableVisits finalReport)
open RwLogVerified.SnapshotJoin (Join CursorAt)

abbrev RawEntry := producer_streams.Entry
abbrev Pair := snapshot_join.Candidate

def SpareAt (snapshot : Join) (left right : List RawEntry) (seen : List Pair)
    (out : scheduled_snapshot.Tick) : Prop :=
  match out.protected with
  | .Speculated _ => ∃ event, out.spare = some event ∧
      RwLogVerified.SnapshotJoin.TickAt snapshot out.snapshot left right seen event
  | _ => out.spare = none ∧ out.snapshot = snapshot

/-- The required tick can retain its existing postcondition. The additional
checked work is confined to its native speculative branch. -/
theorem tick_spec (state : Scheduled) (snapshot : Join) (left right : List RawEntry)
    (seen : List Pair) (h : CursorAt snapshot left right seen)
    (post : required_schedule.Slot → Prop) (hs : state.tick ⦃ post ⦄) :
    scheduled_snapshot.tick state snapshot ⦃ out =>
      post out.protected ∧ SpareAt snapshot left right seen out ⦄ := by
  unfold scheduled_snapshot.tick
  step with hs as ⟨slot, hslot⟩
  cases slot
  case Speculated next =>
    step with RwLogVerified.SnapshotJoin.tick_spec snapshot left right seen h as ⟨event, out, ht⟩
    exact ⟨hslot, ⟨event, rfl, ht⟩⟩
  all_goals exact (WP.spec_ok _).mpr ⟨hslot, rfl, rfl⟩

private theorem result_ok_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- The complete protected native trace, including its resource-stop cursor,
is identical to the trace observed without snapshot work. -/
theorem observe_protected_eq (state : Scheduled) (snapshot : Join) (slots : Usize)
    (left right : List RawEntry) (seen : List Pair) (h : CursorAt snapshot left right seen) :
    Aeneas.Std.bind (scheduled_snapshot.observe state snapshot slots)
        (fun out => ok out.protected) =
      required_schedule_trace.observe state slots := by
  rw [scheduled_snapshot.observe, required_schedule_trace.observe]
  by_cases hzero : slots = 0#usize
  · rw [ite_eq_left hzero, ite_eq_left hzero]
    simp [Aeneas.Std.bind_ok]
  rw [ite_eq_right hzero, ite_eq_right hzero]
  have hpos : 0 < slots.val := by scalar_tac
  have hword : (1#usize).val ≤ slots.val := by
    change 1 ≤ slots.val
    omega
  obtain ⟨remaining, hsub, hremaining, _⟩ :=
    result_ok_of_spec (Usize.sub_spec (x := slots) (y := 1#usize) hword)
  have hlt : remaining.val < slots.val := by
    change remaining.val = slots.val - 1 at hremaining
    omega
  unfold scheduled_snapshot.tick
  simp only [Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind state.tick)
  funext slot
  cases slot with
  | Speculated next =>
    obtain ⟨⟨event, out⟩, ht, hwork⟩ := result_ok_of_spec
      (RwLogVerified.SnapshotJoin.tick_spec snapshot left right seen h)
    have ih := observe_protected_eq next out remaining left right
      (seen ++ RwLogVerified.SnapshotJoin.reports event) hwork.cursor
    simpa [ht, hsub] using ih
  | Emitted depth answers next =>
    have ih := observe_protected_eq next snapshot remaining left right seen h
    have hprepend := congrArg (fun result =>
      Aeneas.Std.bind result (fun rest => ok (required_schedule_trace.Trace.Emission depth answers rest))) ih
    simpa [hsub] using hprepend
  | Complete depth answers unfolding => simp
  | DepthLimit depth answers unfolding => simp
  | SlotLimit next => simp
termination_by slots.val

private theorem protected_post {α β : Type} {m : Result α} {get : α → β} {p : β → Prop}
    (h : (Aeneas.Std.bind m (fun x => ok (get x))) ⦃ p ⦄) :
    m ⦃ x => p (get x) ⦄ := by
  cases m using Result.cases with
  | ret x =>
    rw [Aeneas.Std.bind_ok, WP.spec_ok] at h
    exact (WP.spec_ok x).mpr h
  | vis e k =>
    rw [Aeneas.Std.bind_vis, WP.spec_vis] at h
    exact h.elim
  | div =>
    rw [Aeneas.Std.bind_div, WP.spec_div] at h
    exact h.elim

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The earlier native protected prefix contract applies unchanged at the
caller-facing entry with snapshot work attached. -/
theorem observe_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : Scheduled) (slots : Usize)
    (hs : ScheduledAt nm names P q state) (hsyms : PolicySymbolsAt nm P state.policy)
    (hdepth : state.required.depth.val + availableVisits state.slot.val slots.val ≤ Usize.max + 1)
    (hroom : Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val))
    (snapshot : Join) (left right : List RawEntry) (seen : List Pair)
    (h : CursorAt snapshot left right seen) :
    scheduled_snapshot.observe state snapshot slots ⦃ out =>
      PrefixCorrect nm names P q state slots.val out.protected ⦄ := by
  apply protected_post (get := scheduled_snapshot.Observation.protected)
  rw [observe_protected_eq state snapshot slots left right seen h]
  exact RwLogVerified.RequiredScheduleTrace.observe_spec hnm hnames state slots hs hsyms hdepth hroom

set_option maxHeartbeats 1000000 in
theorem observe_preserves_pinned_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} (state : Scheduled)
    (hs : ScheduledAt nm names P q state) (hsyms : PolicySymbolsAt nm P state.policy)
    (hslot : state.slot.val = 0) (hdepth : state.required.depth.val = 0)
    (hreference : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q))
    (snapshot : Join) (left right : List RawEntry) (seen : List Pair)
    (h : CursorAt snapshot left right seen) :
    ∃ requiredSteps : Nat, ∀ slots : Usize, slots.val = 2 * requiredSteps →
      Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val) →
      scheduled_snapshot.observe state snapshot slots ⦃ out =>
        ∃ event, finalReport out.protected = some event ∧ event.isComplete ∧
          event.pairs nm P = P.pairs q ⦄ := by
  obtain ⟨n, hrequired⟩ := RwLogVerified.RequiredScheduleTrace.observe_preserves_pinned_completion
    (P := P) (q := q) hnm hnames state hs hsyms hslot hdepth hreference
  refine ⟨n, ?_⟩
  intro slots hslots hroom
  let contract (trace : required_schedule_trace.Trace) :=
    ∃ event : search.SearchStep, finalReport trace = some event ∧
      event.isComplete ∧ event.pairs nm P = P.pairs q
  have ht : required_schedule_trace.observe state slots ⦃ contract ⦄ :=
    hrequired slots hslots hroom
  rw [← observe_protected_eq state snapshot slots left right seen h] at ht
  exact protected_post (get := scheduled_snapshot.Observation.protected) (p := contract) ht

end RwLogVerified.ScheduledSnapshot
