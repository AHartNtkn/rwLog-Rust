import RwLogVerified.GateBudget

/-! One slot of the concrete gate is total at every reachable pending state. -/
namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (RawProgram RawExpr)
open DirectReference (CheckedGate GateRoom finish_protected_slots)

private theorem head_step {before after : machine.Reference} {steps : Nat}
    {rows : List Usize} {status : gate.Status}
    (run : ReferenceRun before steps rows status after) (positive : 0 < steps) :
    ∃ event next, before.step = .ok (event, next) := by
  cases run with
  | pause => omega
  | complete ran | pending ran _ | emit ran _ => exact ⟨_, _, ran⟩

private theorem unit_tick (q : gate.Query) (available : Bool) (pending : q.status = .Pending)
    (space : q.published.val.length < Usize.max)
    {event : machine.Step} {next : machine.Reference} (stepAt : q.reference.step = .ok (event, next)) :
    ∃ ref reservation rows status graph,
      gate.Query.advance_loop.body 1#usize available q.reference q.reservation q.published q.status
        0#usize 0#usize = .ok (.cont (ref, reservation, rows, status, 1#usize, graph)) := by
  obtain ⟨lane, later, chosen⟩ : ∃ lane later, q.reservation.take available = .ok (lane, later) := by
    unfold portfolio.Reservation.take
    split_ifs <;> exact ⟨_, _, rfl⟩
  have within : 0#usize < 1#usize := by scalar_tac
  suffices reached : gate.Query.advance_loop.body 1#usize available q.reference q.reservation
      q.published q.status 0#usize 0#usize ⦃ r => ∃ ref reservation rows status graph,
        r = .cont (ref, reservation, rows, status, 1#usize, graph) ⦄ by
    obtain ⟨_, ran, ref, reservation, rows, status, graph, rfl⟩ := result_witness reached
    exact ⟨_, _, _, _, _, ran⟩
  simp (config := { zetaHave := true }) only [gate.Query.advance_loop.body, within, ite_true,
    pending, chosen, stepAt, bind_ok]
  cases lane with
  | Graph =>
    step
    step as ⟨clock, tick⟩
    rw [show clock = 1#usize by scalar_tac]
    exact ⟨_, _, _, _, _, rfl⟩
  | Reference =>
    cases event with
    | Pending | Complete | Malformed =>
      step as ⟨clock, tick⟩
      rw [show clock = 1#usize by scalar_tac]
      exact ⟨_, _, _, _, _, rfl⟩
    | Emit row =>
      step with alloc.vec.Vec.push_spec q.published row space as ⟨rows, stored⟩
      step as ⟨clock, tick⟩
      rw [show clock = 1#usize by scalar_tac]
      exact ⟨_, _, _, _, _, rfl⟩

/-- The checked prefix extends through the next protected step unless it
already ended. A graph reservation consumes the same slot without emitting. -/
theorem unit_total {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start state : gate.Query} {spent : Nat}
    (checked : CheckedGate raw query tape spell start) (room : DirectReference.RoomForSteps start.reference spent) (space : state.published.val.length < Usize.max)
    (run : BudgetRun start spent state) (pending : state.status = .Pending) (available : Bool) :
    ∃ out next, state.advance 1#usize available = .ok (out, next) := by
  obtain ⟨credits, actual, fewer, _⟩ := run.to_public
  obtain ⟨_, steps, _, status, _, _, plan, _, _, bound⟩ :=
    finish_protected_slots checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena spent room
  have enough : credits < steps ∨ status = .Complete := bound.imp_left (lt_of_le_of_lt fewer)
  obtain ⟨_, _, _, same | prior⟩ :=
    actual.compare checked.pending plan (enough.imp_left Nat.le_of_lt)
  · have complete := enough.resolve_left (by omega)
    cases pending.symm.trans (same.2.2.1.trans complete)
  obtain ⟨less, _, _, tail, _⟩ := prior
  obtain ⟨_, _, stepped⟩ := head_step tail (by omega)
  obtain ⟨ref, reservation, rows, current, graph, tick⟩ := unit_tick state available pending space stepped
  unfold gate.Query.advance gate.Query.advance_loop
  rw [loop.eq_1]
  simp only [tick, bind_ok]
  rw [loop.eq_1]
  simp only [gate.Query.advance_loop.body, lt_self_iff_false, ↓reduceIte, bind_ok]
  exact ⟨_, _, rfl⟩

end RwLogVerified.Gate
