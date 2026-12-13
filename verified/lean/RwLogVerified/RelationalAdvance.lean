import RwLogVerified.RelationalSource
import RwLogVerified.DirectReference.AdvancePrefix

/-! Charged lowering on the concrete arena radix and FIFO. -/

namespace RwLogVerified.RelationalAdvance

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open SourceCertificate (returnedBind)

abbrev State := planner.Planner index.Radix (queue.Queue planner.Work)
abbrev keyIndex := index.Radix.Insts.Rwlog_relationalIndexIndex
abbrev workQueue := queue.Queue.Insts.Rwlog_relationalQueueFifo planner.Work.Insts.CoreMarkerCopy

/-- A planner trace reads the instruction requested by its concrete
frontier and performs the extracted lowering on exactly that record. -/
inductive Run (source : gate.Query) : State → Nat → State → Prop where
  | stop (state : State) : Run source state 0 state
  | next {start middle final : State} {position : Usize} {record : RelationalSource.Record}
      {rest : Nat}
      (requested : planner.Planner.request keyIndex workQueue start = .ok (some position))
      (read : source.plan_record position = .ok (some record))
      (lowered : planner.Planner.lower keyIndex workQueue start record = .ok middle)
      (remaining : Run source middle rest final) :
      Run source start (rest + 1) final

private theorem loop_trace (source : gate.Query) (credits : Usize) {start final : State}
    {consumed : Usize} (within : consumed.val ≤ credits.val)
    (executed : planner.Planner.advance_loop keyIndex workQueue RelationalSource.sourceReader
      start source credits consumed = .ok final) :
    ∃ used, Run source start used final ∧ consumed.val + used ≤ credits.val := by
  generalize ranked : credits.val - consumed.val = rank
  induction rank using Nat.strong_induction_on generalizing start consumed with
  | h rank ih =>
    unfold planner.Planner.advance_loop at executed
    rw [loop.eq_1] at executed
    obtain ⟨outcome, tick, finish⟩ := returnedBind executed
    change planner.Planner.advance_loop.body keyIndex workQueue RelationalSource.sourceReader
      source credits start consumed = .ok outcome at tick
    unfold planner.Planner.advance_loop.body at tick
    split at tick
    · rename_i openSlot
      have openSlotAt : consumed.val < credits.val := by scalar_tac
      obtain ⟨request, requested, tick⟩ := returnedBind tick
      cases request with
      | none =>
        obtain rfl := (Result.ok_injective tick).symm
        cases Result.ok_injective finish
        exact ⟨0, .stop _, by omega⟩
      | some position =>
        obtain ⟨record, read, tick⟩ := returnedBind tick
        cases record with
        | none =>
          obtain rfl := (Result.ok_injective tick).symm
          cases Result.ok_injective finish
          exact ⟨0, .stop _, by omega⟩
        | some record =>
          obtain ⟨middle, lowered, tick⟩ := returnedBind tick
          obtain ⟨charged, clock, tick⟩ := returnedBind tick
          obtain rfl := (Result.ok_injective tick).symm
          have chargedAt := UScalar.add_equiv consumed 1#usize
          rw [clock] at chargedAt
          have stepCount : charged.val = consumed.val + 1 := by simpa using chargedAt.2.1
          change planner.Planner.advance_loop keyIndex workQueue RelationalSource.sourceReader
            middle source credits charged = .ok final at finish
          obtain ⟨used, trace, bounds⟩ :=
            ih (credits.val - charged.val) (by omega) (by omega) finish rfl
          exact ⟨used + 1, .next requested read lowered trace, by omega⟩
    · obtain rfl := (Result.ok_injective tick).symm
      cases Result.ok_injective finish
      exact ⟨0, .stop _, by omega⟩

theorem advance_trace (source : gate.Query) (credits : Usize) {start final : State}
    (executed : planner.Planner.advance keyIndex workQueue RelationalSource.sourceReader
      start source credits = .ok final) :
    ∃ used, Run source start used final ∧ used ≤ credits.val := by
  obtain ⟨used, trace, bounds⟩ := loop_trace source credits (Nat.zero_le _) executed
  exact ⟨used, trace, by simpa using bounds⟩

/-- The live planner receives the graph slots reported by the actual gate
call. Its lowering trace fits inside those slots and the caller's budget. -/
theorem advance_from_grant {gateBefore gateAfter : gate.Query}
    {work : Usize} {available : Bool} {report : gate.Advance} {start final : State}
    (granted : gateBefore.advance work available = .ok (report, gateAfter))
    (planned : planner.Planner.advance keyIndex workQueue RelationalSource.sourceReader
      start gateAfter report.graph_slots = .ok final) :
    ∃ used, Run gateAfter start used final ∧
      used ≤ report.graph_slots.val ∧ report.graph_slots.val ≤ work.val := by
  obtain ⟨used, trace, within⟩ := advance_trace gateAfter report.graph_slots planned
  obtain ⟨slots, spent, _⟩ := Gate.advance_portfolio_credits granted
  exact ⟨used, trace, within, slots.trans spent⟩

end RwLogVerified.RelationalAdvance
