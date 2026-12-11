import RwLogVerified.RequiredSchedule
import RwLog.Optimized.RequiredSchedule

/-!
# Native protected search prefixes

The extracted observer keeps required reports in order, charging one
external slot for every serviced scheduler tick. A machine-slot limit is
distinct from a depth limit, an unfinished prefix, and an exact final report.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.RequiredScheduleTrace

open rwlog_core RwLog RwLog.Optimized
open RwLogVerified.RequiredSchedule

variable {nm : Option Nat → Sym} {names : Nat → Name}

inductive Report where
  | emission (depth : Usize) (answers : eval.Answers)
  | complete (depth : Usize) (answers : eval.Answers) (unfolding : eval.Unfolding)
  | depthLimit (depth : Usize) (answers : eval.Answers) (unfolding : eval.Unfolding)

def Report.ofEvent : search.SearchStep → Report
  | .Emitted depth answers _ => .emission depth answers
  | .Complete depth answers unfolding => .complete depth answers unfolding
  | .DepthLimit depth answers unfolding => .depthLimit depth answers unfolding

abbrev Trace := required_schedule_trace.Trace
abbrev Scheduled := required_schedule.ScheduledSearch

def reports : Trace → List Report
  | .Emission depth answers tail => .emission depth answers :: reports tail
  | .Complete depth answers unfolding => [.complete depth answers unfolding]
  | .DepthLimit depth answers unfolding => [.depthLimit depth answers unfolding]
  | .SlotLimit _ | .FuelLimit _ => []

def finalReport : Trace → Option search.SearchStep
  | .Emission _ _ tail => finalReport tail
  | .Complete depth answers unfolding => some (.Complete depth answers unfolding)
  | .DepthLimit .. | .SlotLimit _ | .FuelLimit _ => none

inductive Stop where
  | fuel (cursor : Scheduled)
  | slot (cursor : Scheduled)
  | depth
  | complete

def stop : Trace → Stop
  | .Emission _ _ tail => stop tail
  | .Complete .. => .complete
  | .DepthLimit .. => .depth
  | .SlotLimit cursor => .slot cursor
  | .FuelLimit cursor => .fuel cursor

/-- The horizon excludes the unrepresentable first slot after the counter
is exhausted. Extra fuel at that boundary reports a separate SlotLimit. -/
def availableVisits (slot fuel : Nat) : Nat :=
  RequiredSchedule.requiredVisits slot (min fuel (Usize.max - slot))

private theorem availableVisits_succ (slot fuel : Nat) (hslot : slot < Usize.max) :
    availableVisits slot (fuel + 1) =
      (if (Portfolio.select slot).1 = 0 then 1 else 0) + availableVisits (slot + 1) fuel := by
  have hmin : min (fuel + 1) (Usize.max - slot) =
      min fuel (Usize.max - (slot + 1)) + 1 := by omega
  unfold availableVisits
  rw [hmin]
  rfl

theorem availableVisits_double (n : Nat) (h : 2 * n ≤ Usize.max) :
    availableVisits 0 (2 * n) = n := by
  rw [availableVisits, Nat.sub_zero, Nat.min_eq_left h, RequiredSchedule.requiredVisits_even]

/-- The extracted arena budget counts just protected visits, with the native
depth-zero planning allowance on the first visit when it applies. -/
def arenaBudget (nil : Sym) (P : Program) (q : Rel) (state : Scheduled) (slots : Nat) : Nat :=
  (policy nil P q state.required.unfolding.arena state.policy).prefixBudget
    state.required.depth.val (availableVisits state.slot.val slots)

/-- A cursor returned by a machine or caller boundary retains the immutable
query, the selected policy, and the exact required visit position. -/
def StopAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (start : Scheduled) (fuel : Nat) : Stop → Prop
  | .fuel cursor =>
    ScheduledAt nm names P q cursor ∧ cursor.policy = start.policy ∧
      cursor.slot.val = start.slot.val + fuel ∧
      cursor.required.depth.val = start.required.depth.val + availableVisits start.slot.val fuel
  | .slot cursor =>
    ScheduledAt nm names P q cursor ∧ cursor.policy = start.policy ∧
      cursor.slot.val = Usize.max ∧ Usize.max < start.slot.val + fuel ∧
      cursor.required.depth.val = start.required.depth.val + availableVisits start.slot.val fuel
  | .depth | .complete => True

structure PrefixCorrect (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (state : Scheduled) (fuel : Nat) (trace : Trace) : Prop where
  observations : ∃ events, reports trace = events.map Report.ofEvent ∧
    PolicyPrefixCorrect nm (pinnedPolicy (nm none) P q) state.required.depth.val
      (availableVisits state.slot.val fuel) events
  stop : StopAt nm names P q state fuel (stop trace)

private theorem availableVisits_zero (slot : Nat) : availableVisits slot 0 = 0 := by
  simp [availableVisits, RequiredSchedule.requiredVisits]

private theorem availableVisits_limit (fuel : Nat) : availableVisits Usize.max fuel = 0 := by
  simp [availableVisits, RequiredSchedule.requiredVisits]

private theorem emptyPrefix {P : Program} {q : Rel} (policy : SearchPolicy P q) (depth : Nat) :
    PolicyPrefixCorrect nm policy depth 0 [] := by
  refine ⟨by simp [searchPairs], by simp, ?_, ?_⟩
  · intro k hk; omega
  · intro k hk; omega

private theorem policy_pairs (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (implementation : required_schedule.Policy) :
    (policy nil P q arena implementation).pairs = (pinnedPolicy nil P q).pairs := by
  cases implementation <;> rfl

private theorem policy_closes (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (implementation : required_schedule.Policy) :
    (policy nil P q arena implementation).closes = (pinnedPolicy nil P q).closes := by
  cases implementation <;> rfl

private theorem policy_budget_positive (nil : Sym) (P : Program) (q : Rel)
    (before after : store.Store) (implementation : required_schedule.Policy) (depth fuel : Nat)
    (hdepth : 0 < depth) :
    (policy nil P q before implementation).prefixBudget depth fuel =
      (policy nil P q after implementation).prefixBudget depth fuel := by
  induction fuel generalizing depth with
  | zero => rfl
  | succ fuel ih =>
    have hz : depth ≠ 0 := Nat.ne_of_gt hdepth
    rw [SearchPolicy.prefixBudget, SearchPolicy.prefixBudget, ih (depth + 1) (by omega)]
    cases implementation <;>
      simp [policy, aliasPolicy_budget, SearchRegistry.policy, OptimizationPlan.policy,
        trianglePolicy, wordPolicy, plannedPolicy, hz]

private theorem protected_extend {P : Program} {q : Rel} (base : SearchPolicy P q)
    (stepPolicy : SearchPolicy P q) (first : search.Search) (event : search.SearchStep)
    (hn : PolicyStep nm names stepPolicy first event)
    (hpairs : stepPolicy.pairs = base.pairs) (hcloses : stepPolicy.closes = base.closes)
    (tail : List search.SearchStep) (fuel : Nat)
    (htail : PolicyPrefixCorrect nm base (first.depth.val + 1) fuel tail) :
    PolicyPrefixCorrect nm base first.depth.val (fuel + 1) (event :: tail) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [searchPairs_cons]
    exact Set.union_subset hn.sound htail.sound
  · intro e hm he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn.exact_report he
    · exact htail.final_exact _ hm he
  · intro k hk
    rw [searchPairs_cons]
    cases k with
    | zero =>
      simpa only [Nat.add_zero, hpairs] using hn.covered.trans Set.subset_union_left
    | succ k =>
      rw [show first.depth.val + (k + 1) = first.depth.val + 1 + k by omega]
      exact (htail.covers k (by omega)).trans Set.subset_union_right
  · intro k hk hclosed
    cases k with
    | zero =>
      refine ⟨event, List.mem_cons_self, hn.completes ?_⟩
      rwa [hcloses]
    | succ k =>
      rw [show first.depth.val + (k + 1) = first.depth.val + 1 + k by omega] at hclosed
      obtain ⟨e, hm, hc⟩ := htail.completes k (by omega) hclosed
      exact ⟨e, List.mem_cons_of_mem _ hm, hc⟩

private theorem protected_terminal {P : Program} {q : Rel} (base : SearchPolicy P q)
    (stepPolicy : SearchPolicy P q) (first : search.Search) (event : search.SearchStep)
    (hn : PolicyStep nm names stepPolicy first event)
    (hpairs : stepPolicy.pairs = base.pairs) (hcloses : stepPolicy.closes = base.closes)
    (fuel : Nat) (hdepth : first.depth.val + (fuel + 1) ≤ Usize.max + 1) (hnext : event.next = none) :
    PolicyPrefixCorrect nm base first.depth.val (fuel + 1) [event] := by
  have hsingle : searchPairs nm P [event] = event.pairs nm P := by
    rw [searchPairs_cons]
    simp [searchPairs]
  refine ⟨hsingle ▸ hn.sound, ?_, ?_, ?_⟩
  · intro e hm hc
    obtain rfl := List.mem_singleton.mp hm
    exact hn.exact_report hc
  · intro k hk
    rw [hsingle]
    by_cases hc : event.isComplete
    · rw [hn.exact_report hc]
      exact base.pairs_sound _
    · have hmax := hn.exhausted_depth hnext hc
      have hk0 : k = 0 := by omega
      simpa only [hk0, Nat.add_zero, hpairs] using hn.covered
  · intro k hk hclosed
    refine ⟨event, by simp, ?_⟩
    by_contra hc
    have hmax := hn.exhausted_depth hnext hc
    have hk0 : k = 0 := by omega
    exact hc (hn.completes (by simpa only [hk0, Nat.add_zero, hcloses] using hclosed))

private theorem stop_prepend {P : Program} {q : Rel} {state next : Scheduled} {fuel count : Nat}
    (hp : next.policy = state.policy) (hs : next.slot.val = state.slot.val + 1)
    (hd : next.required.depth.val = state.required.depth.val + count)
    (hv : availableVisits state.slot.val (fuel + 1) = count + availableVisits next.slot.val fuel)
    {ending : Stop} (h : StopAt nm names P q next fuel ending) :
    StopAt nm names P q state (fuel + 1) ending := by
  cases ending with
  | fuel cursor =>
    obtain ⟨hc, hpol, hslot, hdepth⟩ := h
    exact ⟨hc, hpol.trans hp, by omega, by omega⟩
  | slot cursor =>
    obtain ⟨hc, hpol, hslot, hmax, hdepth⟩ := h
    exact ⟨hc, hpol.trans hp, hslot, by omega, by omega⟩
  | depth | complete => trivial

private theorem room_after_required {P : Program} {q : Rel} {state next : Scheduled}
    {event : search.SearchStep} {fuel : Nat}
    (hpol : next.policy = state.policy)
    (hn : PolicyStep nm names (policy (nm none) P q state.required.unfolding.arena state.policy)
      state.required event)
    (hnext : event.next = some next.required)
    (hv : availableVisits state.slot.val (fuel + 1) = availableVisits next.slot.val fuel + 1)
    (hroom : Room state.required.unfolding.arena (arenaBudget (nm none) P q state (fuel + 1))) :
    Room next.required.unfolding.arena (arenaBudget (nm none) P q next fuel) := by
  obtain ⟨_, hd, ht⟩ := hn.next_state hnext
  unfold arenaBudget at hroom ⊢
  rw [hpol, hd]
  rw [policy_budget_positive _ _ _ next.required.unfolding.arena state.required.unfolding.arena
    _ _ _ (by omega)]
  rw [hv, SearchPolicy.prefixBudget] at hroom
  have hr := hroom.next ht (Nat.le_add_right _ _)
  simpa only [Nat.add_sub_cancel_left] using hr

/-- Observe the actual extracted native scheduler for a finite slot budget.
Only protected native events appear in the projection. Machine limits are
kept separate from completion and preserve their resumable cursor. -/
theorem observe_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : Scheduled) (slots : Usize)
    (hs : ScheduledAt nm names P q state) (hsyms : PolicySymbolsAt nm P state.policy)
    (hdepth : state.required.depth.val + availableVisits state.slot.val slots.val ≤ Usize.max + 1)
    (hroom : Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val)) :
    required_schedule_trace.observe state slots ⦃ trace =>
      PrefixCorrect nm names P q state slots.val trace ⦄ := by
  rw [required_schedule_trace.observe]
  split
  · rw [WP.spec_ok]
    have hzero : slots.val = 0 := by scalar_tac
    rw [hzero]
    exact ⟨⟨[], rfl, by rw [availableVisits_zero]; exact emptyPrefix _ _⟩,
      hs, rfl, by simp, by simp [availableVisits_zero]⟩
  · have hpos : 0 < slots.val := by scalar_tac
    have hword : (1#usize).val ≤ slots.val := by
      change 1 ≤ slots.val
      omega
    have hfuel : slots.val = (slots.val - 1) + 1 := by omega
    let first := policy (nm none) P q state.required.unfolding.arena state.policy
    let base := pinnedPolicy (nm none) P q
    have hpairs : first.pairs = base.pairs := policy_pairs _ _ _ _ _
    have hcloses : first.closes = base.closes := policy_closes _ _ _ _ _
    have hallow : state.slot.val < Usize.max → (Portfolio.select state.slot.val).1 = 0 →
        Room state.required.unfolding.arena (first.budget state.required.depth.val) := by
      intro hl ho
      refine hroom.mono ?_
      unfold arenaBudget
      rw [hfuel, availableVisits_succ _ _ hl]
      simp only [ho, ite_true, Nat.one_add, SearchPolicy.prefixBudget]
      exact Nat.le_add_right _ _
    step with RwLogVerified.RequiredSchedule.tick_spec hnm hnames state hs hsyms hallow as ⟨tick, hframe, hcase⟩
    cases tick with
    | SlotLimit cursor =>
      rw [WP.spec_ok]
      have he : cursor = state := hframe
      subst cursor
      have hmax : state.slot.val = Usize.max := hcase
      have hz : availableVisits state.slot.val slots.val = 0 := by rw [hmax, availableVisits_limit]
      exact ⟨⟨[], rfl, by rw [hz]; exact emptyPrefix _ _⟩,
        hs, rfl, hmax, by omega, by simp [hz]⟩
    | Speculated next =>
      obtain ⟨hrequired, hp, hslot, _, hnext⟩ := hframe
      obtain ⟨hlt, ho⟩ := hcase
      step with Usize.sub_spec (x := slots) (y := 1#usize) hword as ⟨left, hleft⟩
      have hleft' : slots.val = left.val + 1 := by
        change left.val = slots.val - 1 at hleft
        omega
      have hv : availableVisits state.slot.val (left.val + 1) = availableVisits next.slot.val left.val := by
        rw [availableVisits_succ _ _ hlt, hslot]
        simp [ho]
      have hdepth' : next.required.depth.val + availableVisits next.slot.val left.val ≤ Usize.max + 1 := by
        rw [hrequired, ← hv, ← hleft']
        exact hdepth
      have hroom' : Room next.required.unfolding.arena (arenaBudget (nm none) P q next left.val) := by
        unfold arenaBudget at hroom ⊢
        rwa [hrequired, hp, ← hv, ← hleft']
      have hrec := observe_spec hnm hnames next left hnext (hp.symm ▸ hsyms) hdepth' hroom'
      refine WP.spec_mono hrec ?_
      intro trace htrace
      obtain ⟨events, hevents, hprotected⟩ := htrace.observations
      refine ⟨⟨events, hevents, ?_⟩, ?_⟩
      · rw [hrequired] at hprotected
        rwa [hleft', hv]
      · rw [hleft']
        exact stop_prepend (count := 0) hp hslot (by simp [hrequired])
          (by simpa only [Nat.zero_add] using hv) htrace.stop
    | Emitted depth answers next =>
      obtain ⟨hp, hslot, _, hnext⟩ := hframe
      obtain ⟨hlt, ho, event, hevent, hn⟩ := hcase
      have he : event = .Emitted depth answers next.required := (Option.some.inj hevent).symm
      subst event
      have hEventNext : (search.SearchStep.Emitted depth answers next.required).next =
          some next.required := rfl
      obtain ⟨_, hd, _⟩ := hn.next_state hEventNext
      step with Usize.sub_spec (x := slots) (y := 1#usize) hword as ⟨left, hleft⟩
      have hleft' : slots.val = left.val + 1 := by
        change left.val = slots.val - 1 at hleft
        omega
      have hv : availableVisits state.slot.val (left.val + 1) =
          availableVisits next.slot.val left.val + 1 := by
        rw [availableVisits_succ _ _ hlt, hslot]
        simp [ho, Nat.add_comm]
      have hdepth' : next.required.depth.val + availableVisits next.slot.val left.val ≤ Usize.max + 1 := by
        rw [hleft', hv] at hdepth
        omega
      have hroom' : Room next.required.unfolding.arena (arenaBudget (nm none) P q next left.val) :=
        room_after_required hp hn hEventNext hv (by rwa [← hleft'])
      step with observe_spec hnm hnames next left hnext (hp.symm ▸ hsyms) hdepth' hroom'
        as ⟨trace, htrace⟩
      obtain ⟨events, hevents, hprotected⟩ := htrace.observations
      rw [hd] at hprotected
      refine ⟨⟨.Emitted depth answers next.required :: events, ?_, ?_⟩, ?_⟩
      · simp [reports, Report.ofEvent, hevents]
      · rw [hleft', hv]
        exact protected_extend base first state.required _ hn hpairs hcloses events _ hprotected
      · rw [hleft']
        exact stop_prepend hp hslot hd (by rw [hv, Nat.add_comm]) htrace.stop
    | Complete depth answers unfolding =>
      rw [WP.spec_ok]
      obtain ⟨hlt, ho, event, hevent, hn⟩ := hcase
      have he : event = .Complete depth answers unfolding := (Option.some.inj hevent).symm
      subst event
      rw [hfuel, availableVisits_succ _ _ hlt, ite_eq_left ho, Nat.one_add] at hdepth
      refine ⟨⟨[.Complete depth answers unfolding], rfl, ?_⟩, trivial⟩
      rw [hfuel, availableVisits_succ _ _ hlt, ite_eq_left ho, Nat.one_add]
      exact protected_terminal base first state.required _ hn hpairs hcloses _ hdepth rfl
    | DepthLimit depth answers unfolding =>
      rw [WP.spec_ok]
      obtain ⟨hlt, ho, event, hevent, hn⟩ := hcase
      have he : event = .DepthLimit depth answers unfolding := (Option.some.inj hevent).symm
      subst event
      rw [hfuel, availableVisits_succ _ _ hlt, ite_eq_left ho, Nat.one_add] at hdepth
      refine ⟨⟨[.DepthLimit depth answers unfolding], rfl, ?_⟩, trivial⟩
      rw [hfuel, availableVisits_succ _ _ hlt, ite_eq_left ho, Nat.one_add]
      exact protected_terminal base first state.required _ hn hpairs hcloses _ hdepth rfl
termination_by slots.val

/-- A prefix within the machine horizon cannot report slot exhaustion. -/
theorem PrefixCorrect.no_slot_limit {P : Program} {q : Rel} {state : Scheduled} {fuel : Nat}
    {trace : Trace} (h : PrefixCorrect nm names P q state fuel trace)
    (horizon : state.slot.val + fuel ≤ Usize.max) (cursor : Scheduled) :
    RequiredScheduleTrace.stop trace ≠ .slot cursor := by
  intro hs
  have hlimit := h.stop
  rw [hs] at hlimit
  have hmax := hlimit.2.2.2.1
  omega

theorem finalReport_iff_complete (trace : Trace) :
    (finalReport trace).isSome = true ↔ stop trace = .complete := by
  induction trace with
  | Emission _ _ _ ih => exact ih
  | Complete _ _ _ | DepthLimit _ _ _ | SlotLimit _ | FuelLimit _ =>
    simp [finalReport, stop]

private theorem final_of_reports (trace : Trace) (depth : Usize) (answers : eval.Answers)
    (unfolding : eval.Unfolding) (h : Report.complete depth answers unfolding ∈ reports trace) :
    finalReport trace = some (.Complete depth answers unfolding) := by
  induction trace with
  | Emission _ _ tail ih => exact ih (by simpa [reports] using h)
  | Complete _ _ _ =>
    have he := List.mem_singleton.mp h
    cases he
    rfl
  | DepthLimit _ _ _ | SlotLimit _ | FuelLimit _ => simp [reports] at h

/-- If the protected prefix reaches a proved closed depth, return an exact
native final report rather than a merely covered partial prefix. -/
theorem PrefixCorrect.exact_completion {P : Program} {q : Rel} {state : Scheduled}
    {fuel : Nat} {trace : Trace} (h : PrefixCorrect nm names P q state fuel trace)
    {k : Nat} (hvisit : k < availableVisits state.slot.val fuel)
    (hclosed : (pinnedPolicy (nm none) P q).closes (state.required.depth.val + k)) :
    ∃ event, finalReport trace = some event ∧ event.isComplete ∧ event.pairs nm P = P.pairs q := by
  obtain ⟨events, hreports, hp⟩ := h.observations
  obtain ⟨event, hm, hc⟩ := hp.completes k hvisit hclosed
  have hexact := hp.final_exact event hm hc
  cases event with
  | Emitted _ _ _ | DepthLimit _ _ _ => simp [search.SearchStep.isComplete] at hc
  | Complete depth answers unfolding =>
    refine ⟨.Complete depth answers unfolding, final_of_reports trace depth answers unfolding ?_,
      hc, hexact⟩
    rw [hreports]
    exact List.mem_map_of_mem hm

/-- A finite pinned epoch-1 witness is still a completion witness for the
native scheduler. Machine slot representability and arena room are explicit. -/
theorem observe_preserves_pinned_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} (state : Scheduled)
    (hs : ScheduledAt nm names P q state) (hsyms : PolicySymbolsAt nm P state.policy)
    (hslot : state.slot.val = 0) (hdepth : state.required.depth.val = 0)
    (hreference : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ requiredSteps : Nat, ∀ slots : Usize, slots.val = 2 * requiredSteps →
      Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val) →
      required_schedule_trace.observe state slots ⦃ trace =>
        ∃ event, finalReport trace = some event ∧ event.isComplete ∧ event.pairs nm P = P.pairs q ⦄ := by
  obtain ⟨depth, hclosed⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp hreference)
  refine ⟨depth + 1, ?_⟩
  intro slots hslots hroom
  have hmax : slots.val ≤ Usize.max := by scalar_tac
  have hcover : availableVisits state.slot.val slots.val = depth + 1 := by
    rw [hslot, hslots, availableVisits_double _ (by omega)]
  have hdepthRoom : state.required.depth.val + availableVisits state.slot.val slots.val ≤ Usize.max + 1 := by
    rw [hcover, hdepth]
    omega
  refine WP.spec_mono (observe_spec hnm hnames state slots hs hsyms hdepthRoom hroom) ?_
  intro trace ht
  apply ht.exact_completion (k := depth) (by omega)
  simpa only [hdepth, Nat.zero_add, pinnedPolicy] using Or.inr hclosed

end RwLogVerified.RequiredScheduleTrace
