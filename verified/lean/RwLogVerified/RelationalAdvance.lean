import RwLogVerified.FamilyPorts
import RwLogVerified.RelationalSource
import RwLogVerified.DirectReference.AdvancePrefix

/-! Charged lowering and demand service on the checked source. -/

namespace RwLogVerified.RelationalAdvance

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open SourceCertificate (returnedBind)
open RelationalSource (Record admittedReader patternReader)

abbrev State := demand.Execution FamilyPorts.Joint
abbrev keyIndex := index.Radix.Insts.Rwlog_relationalIndexIndex
abbrev workQueue := queue.Queue.Insts.Rwlog_relationalQueueFifo planner.Work.Insts.CoreMarkerCopy

/-- Each charged action lowers the instruction read from the admitted source,
or performs one actual demand tick with that same source's pattern reader. -/
inductive Run (source : gate.AdmittedSource) : State → Nat → Nat → Nat → State → Prop where
  | stop (state : State) : Run source state 0 0 0 state
  | lower {start final : State} {plan : planner.Planner index.Radix (queue.Queue planner.Work)}
      {position : Usize} {record : Record} {used probes reuses : Nat}
      (available : start.available = .ok true)
      (requested : planner.Planner.request keyIndex workQueue start.plan = .ok (some position))
      (read : admittedReader.record source position = .ok (some record))
      (lowered : planner.Planner.lower keyIndex workQueue start.plan record = .ok plan)
      (remaining : Run source { start with plan } used probes reuses final) :
      Run source start (used + 1) probes reuses final
  | tick {start middle final : State} {probe reuse : Bool} {used probes reuses : Nat}
      (available : start.available = .ok true)
      (requested : planner.Planner.request keyIndex workQueue start.plan = .ok none)
      (stepped : start.tick patternReader FamilyPorts.jointProduct source = .ok ((probe, reuse), middle))
      (remaining : Run source middle used probes reuses final) :
      Run source start (used + 1) (probes + probe.toNat) (reuses + reuse.toNat) final

theorem Run.counters_le {source : gate.AdmittedSource} {start final : State}
    {used probes reuses : Nat} (trace : Run source start used probes reuses final) :
    probes ≤ used ∧ reuses ≤ used := by
  induction trace with
  | stop => simp
  | lower _ _ _ _ _ ih => omega
  | @tick start middle final probe reuse used probes reuses _ _ _ _ ih =>
    cases probe <;> cases reuse <;> simp at ih ⊢ <;> omega

private theorem increment_value {before after : Usize}
    (step : (before + 1#usize : Result Usize) = .ok after) : after.val = before.val + 1 := by
  have measured := UScalar.add_equiv before 1#usize
  rw [step] at measured
  simpa using measured.2.1

private theorem counter_value {before after : Usize} {flag : Bool}
    (step : (if flag then before + 1#usize else ok before) = .ok after) :
    after.val = before.val + flag.toNat := by
  cases flag with
  | false =>
    have same : before = after := Result.ok_injective step
    simp [same]
  | true => simpa using increment_value step

private theorem loop_trace (source : gate.AdmittedSource) (credits : Usize) {start final : State}
    {spent probes reuses finalProbes finalReuses : Usize} (within : spent.val ≤ credits.val)
    (executed : demand.Execution.advance_loop admittedReader patternReader FamilyPorts.jointProduct start source credits
      spent probes reuses = .ok (final, finalProbes, finalReuses)) :
    ∃ used observedProbes observedReuses, Run source start used observedProbes observedReuses final ∧
      spent.val + used ≤ credits.val ∧ finalProbes.val = probes.val + observedProbes ∧
      finalReuses.val = reuses.val + observedReuses := by
  generalize ranked : credits.val - spent.val = rank
  induction rank using Nat.strong_induction_on generalizing start spent probes reuses with
  | h rank ih =>
    unfold demand.Execution.advance_loop at executed
    rw [loop.eq_1] at executed
    obtain ⟨outcome, step, finish⟩ := returnedBind executed
    change demand.Execution.advance_loop.body admittedReader patternReader FamilyPorts.jointProduct source credits
      start spent probes reuses = .ok outcome at step
    unfold demand.Execution.advance_loop.body at step
    split at step
    · rename_i openSlot
      have openSlotAt : spent.val < credits.val := by scalar_tac
      obtain ⟨available, readAvailable, step⟩ := returnedBind step
      cases available with
      | false =>
        obtain rfl := (Result.ok_injective step).symm
        cases Result.ok_injective finish
        exact ⟨0, 0, 0, .stop _, by omega, by simp, by simp⟩
      | true =>
        obtain ⟨requestedPosition, requested, step⟩ := returnedBind step
        cases requestedPosition with
        | none =>
          obtain ⟨⟨⟨probe, reuse⟩, middle⟩, stepped, step⟩ := returnedBind step
          obtain ⟨nextProbes, countedProbes, step⟩ := returnedBind step
          obtain ⟨nextReuses, countedReuses, step⟩ := returnedBind step
          obtain ⟨charged, clock, step⟩ := returnedBind step
          obtain rfl := (Result.ok_injective step).symm
          have stepCount := increment_value clock
          have probeCount := counter_value countedProbes
          have reuseCount := counter_value countedReuses
          change demand.Execution.advance_loop admittedReader patternReader FamilyPorts.jointProduct middle source credits
            charged nextProbes nextReuses = .ok (final, finalProbes, finalReuses) at finish
          obtain ⟨used, p, r, trace, bounds, pAt, rAt⟩ :=
            ih (credits.val - charged.val) (by omega) (by omega) finish rfl
          exact ⟨used + 1, p + probe.toNat, r + reuse.toNat,
            .tick readAvailable requested stepped trace, by omega, by omega, by omega⟩
        | some position =>
          obtain ⟨record, read, step⟩ := returnedBind step
          cases record with
          | none =>
            obtain rfl := (Result.ok_injective step).symm
            cases Result.ok_injective finish
            exact ⟨0, 0, 0, .stop _, by omega, by simp, by simp⟩
          | some record =>
            obtain ⟨plan, lowered, step⟩ := returnedBind step
            obtain ⟨charged, clock, step⟩ := returnedBind step
            obtain rfl := (Result.ok_injective step).symm
            have stepCount := increment_value clock
            change demand.Execution.advance_loop admittedReader patternReader FamilyPorts.jointProduct
              { start with plan } source credits charged probes reuses = .ok (final, finalProbes, finalReuses) at finish
            obtain ⟨used, p, r, trace, bounds, pAt, rAt⟩ :=
              ih (credits.val - charged.val) (by omega) (by omega) finish rfl
            exact ⟨used + 1, p, r, .lower readAvailable requested read lowered trace, by omega, pAt, rAt⟩
    · obtain rfl := (Result.ok_injective step).symm
      cases Result.ok_injective finish
      exact ⟨0, 0, 0, .stop _, by omega, by simp, by simp⟩

theorem advance_trace (source : gate.AdmittedSource) (credits : Usize) {start final : State}
    {probes reuses : Usize}
    (executed : demand.Execution.advance admittedReader patternReader FamilyPorts.jointProduct start source credits =
      .ok ((probes, reuses), final)) :
    ∃ used, Run source start used probes.val reuses.val final ∧ used ≤ credits.val := by
  unfold demand.Execution.advance at executed
  obtain ⟨⟨after, countedProbes, countedReuses⟩, ran, finish⟩ := returnedBind executed
  cases Result.ok_injective finish
  obtain ⟨used, p, r, trace, bounds, pAt, rAt⟩ := loop_trace source credits (Nat.zero_le _) ran
  simp only [show (0#usize).val = 0 by rfl, Nat.zero_add] at bounds pAt rAt
  exact ⟨used, by simpa only [pAt, rAt] using trace, bounds⟩

/-- The relational phase uses the protected gate's actual graph grant and
reads the post-gate source with the same checked automaton. -/
theorem advance_from_grant {source : gate.AdmittedSource} {gateAfter : gate.Query}
    {work : Usize} {available : Bool} {report : gate.Advance} {start final : State}
    {probes reuses : Usize}
    (granted : source.protected.advance work available = .ok (report, gateAfter))
    (planned : demand.Execution.advance admittedReader patternReader FamilyPorts.jointProduct start
      { source with «protected» := gateAfter } report.graph_slots = .ok ((probes, reuses), final)) :
    ∃ used, Run { source with «protected» := gateAfter } start used probes.val reuses.val final ∧
      used ≤ report.graph_slots.val ∧ probes.val ≤ report.graph_slots.val ∧
      reuses.val ≤ report.graph_slots.val ∧ report.graph_slots.val ≤ work.val := by
  obtain ⟨used, trace, within⟩ := advance_trace _ _ planned
  obtain ⟨probeBound, reuseBound⟩ := trace.counters_le
  obtain ⟨slots, spent, _⟩ := Gate.advance_portfolio_credits granted
  exact ⟨used, trace, within, probeBound.trans within, reuseBound.trans within, slots.trans spent⟩

end RwLogVerified.RelationalAdvance
