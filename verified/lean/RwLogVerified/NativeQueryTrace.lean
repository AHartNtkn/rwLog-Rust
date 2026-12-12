import RwLogVerified.NativePumpFrame

open Aeneas Aeneas.Std Result

namespace rwlog_engine

theorem PumpTrace.retains_root {before after : NativeEngine} {count : Nat}
    (trace : PumpTrace count before after) :
    (⟨before⟩ : Query).rootRows <+: (⟨after⟩ : Query).rootRows := by
  induction trace with
  | zero _ => exact List.prefix_rfl
  | cons step _ ih => exact step.frames.1.trans ih

/-- The returned range is exactly the answer suffix appended by the actual
    public call, including a call that reports a failure. -/
theorem Query.advance_emitted_suffix {before after : Query} {work : Usize} {report : engine.Advance}
    (returned : before.advance work = .ok (report, after)) :
    after.rootRows = before.rootRows ++ RwLogVerified.NativeObservation.emittedRows report after := by
  obtain ⟨added, appended⟩ := (Query.advance_trace returned).2.1.retains_root
  obtain ⟨first, last⟩ := Query.advance_row_interval returned
  unfold RwLogVerified.NativeObservation.emittedRows
  rw [last, List.take_length, first, ← appended]
  simp

theorem Query.advance_denotation {M : RwLog.Interp} {names : Nat → RwLog.Sym}
    {before after : Query} {work : Usize} {report : engine.Advance}
    (returned : before.advance work = .ok (report, after))
    (extension : before.engine.plan.arena.nodes.val <+: after.engine.plan.arena.nodes.val)
    (captured : ∀ row ∈ before.rootRows, RwLogVerified.RuntimeRowArena.Captured
      (RwLogVerified.NativeObservation.termSlice before.engine.plan.arena) names
      (RwLogVerified.NativeObservation.rowFields row))
    (σ : RwLogAnswers.Assignment) :
    RwLogVerified.NativeObservation.rootDenotation M names after σ ↔
      RwLogVerified.NativeObservation.rootDenotation M names before σ ∨
        RwLogVerified.NativeObservation.emittedDenotation M names report after σ :=
  RwLogVerified.NativeObservation.advance_root_denotation returned
    (Query.advance_trace returned).2.1.retains_root extension captured σ

private theorem PumpStep.has_head {before after : NativeEngine} {effect : engine.StepEffect}
    (step : PumpStep before effect after) : ∃ head tail, ActiveHead before head tail := by
  cases step with
  | rejected offered _ => exact ⟨_, _, offered⟩
  | serviced offered _ _ => exact ⟨_, _, offered⟩

/-- By its original position in the real FIFO, a queued ticket is offered
    after that many charged steps if the returned trace runs long enough. -/
theorem PumpTrace.offers {before after : NativeEngine} {count : Nat}
    (trace : PumpTrace count before after) {position : Nat} {ticket : StartupTicket}
    (queued : before.pending[position]? = some ticket) (enough : position < count) :
    ∃ selected updated effect tail,
      PumpTrace position before selected ∧ ActiveHead selected ticket tail ∧
        PumpStep selected effect updated ∧ PumpTrace (count - (position + 1)) updated after := by
  induction trace generalizing position with
  | zero _ => omega
  | @cons prior middle last effect count step tail ih =>
    obtain ⟨head, rest, offered⟩ := step.has_head
    have queue := offered.queue
    cases position with
    | zero =>
      rw [queue] at queued
      have same : head = ticket := Option.some.inj queued
      subst head
      exact ⟨prior, middle, effect, rest, .zero prior, offered, step, by simpa using tail⟩
    | succ index =>
      have stored : rest[index]? = some ticket := by simpa [queue] using queued
      obtain ⟨added, suffix⟩ := step.frames.2 head rest queue
      have stays : middle.pending[index]? = some ticket := by
        rw [← suffix, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
      obtain ⟨selected, updated, result, nextTail, prefixTrace, picked, processed, remaining⟩ :=
        ih stays (by omega)
      exact ⟨selected, updated, result, nextTail, .cons step prefixTrace, picked, processed,
        by simpa using remaining⟩

/-- A returned public slice that charges enough work reaches each earlier
    queued ticket at its original FIFO offset. -/
theorem Query.advance_offers {before after : Query} {work : Usize} {report : engine.Advance}
    (returned : before.advance work = .ok (report, after)) {position : Nat} {ticket : StartupTicket}
    (queued : before.engine.pending[position]? = some ticket) (enough : position < report.spent.val) :
    ∃ selected updated effect tail,
      PumpTrace position before.engine selected ∧ ActiveHead selected ticket tail ∧
        PumpStep selected effect updated ∧ PumpTrace (report.spent.val - (position + 1)) updated after.engine :=
  (Query.advance_trace returned).2.1.offers queued enough

/-- Unreached tickets retain their exact offset after the charged prefix. -/
theorem PumpTrace.queued_after {before after : NativeEngine} {count : Nat}
    (trace : PumpTrace count before after) {position : Nat} {ticket : StartupTicket}
    (queued : before.pending[position]? = some ticket) (unreached : count ≤ position) :
    after.pending[position - count]? = some ticket := by
  induction trace generalizing position with
  | zero _ => simpa using queued
  | @cons prior middle last effect count step tail ih =>
    cases position with
    | zero => omega
    | succ index =>
      obtain ⟨head, rest, offered⟩ := step.has_head
      have stored : rest[index]? = some ticket := by simpa [offered.queue] using queued
      obtain ⟨added, suffix⟩ := step.frames.2 head rest offered.queue
      have stays : middle.pending[index]? = some ticket := by
        rw [← suffix, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
      simpa using ih stays (by omega)

theorem Query.advance_queued_after {before after : Query} {work : Usize} {report : engine.Advance}
    (returned : before.advance work = .ok (report, after)) {position : Nat} {ticket : StartupTicket}
    (queued : before.engine.pending[position]? = some ticket) (unreached : report.spent.val ≤ position) :
    after.engine.pending[position - report.spent.val]? = some ticket :=
  (Query.advance_trace returned).2.1.queued_after queued unreached

end rwlog_engine
