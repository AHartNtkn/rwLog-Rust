import RwlogEngine.Start

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

private abbrev fifo :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

/-- The physical head is offered only before failure or root closure. -/
structure ActiveHead (before : NativeEngine) (head : StartupTicket)
    (tail : List StartupTicket) : Prop where
  healthy : before.failure = none
  rootOpen : engine.Engine.root_closed nativeStorage before = .ok false
  queue : before.pending = head :: tail

/-- A charged pump return either services the checked head or records rejection
of its ticket. The recorded service receives the already shortened queue. -/
inductive PumpStep (before : NativeEngine) : engine.StepEffect → NativeEngine → Prop where
  | rejected {head tail}
      (offered : ActiveHead before head tail)
      (checked : rwlog_agenda.dispatch_ticket before.first_ticket before.next_ticket head.ticket =
        .ok none) :
      PumpStep before (.Failed .InvalidTask)
        { before with pending := tail, failure := some .InvalidTask }
  | serviced {head tail next result after}
      (offered : ActiveHead before head tail)
      (checked : rwlog_agenda.dispatch_ticket before.first_ticket before.next_ticket head.ticket =
        .ok (some next))
      (service : engine.Engine.service nativeStorage
        { before with pending := tail, first_ticket := next } head.work = .ok (result, after)) :
      PumpStep before
        (match result with | .Ok effect => effect | .Err error => .Failed error)
        (match result with | .Ok _ => after | .Err error => { after with failure := some error })

/-- These are the physical reasons why the pump can return without charging a credit. -/
def PumpStopped (state : NativeEngine) : Prop :=
  state.failure.isSome = true ∨ engine.Engine.root_closed nativeStorage state = .ok true ∨ state.pending = []

private theorem offer_nil (first allocated : U64) :
    rwlog_agenda.queue.offer fifo ([] : List StartupTicket) first allocated =
      .ok (.Idle, [], first) := by
  simp [rwlog_agenda.queue.offer,
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.take_front,
    alloc.collections.vec_deque.VecDeque.pop_front, StdStorage.removeFirst]

private theorem offer_cons (head : StartupTicket) (tail : List StartupTicket) (first allocated : U64) :
    rwlog_agenda.queue.offer fifo (head :: tail) first allocated = (do
      let checked ← rwlog_agenda.dispatch_ticket first allocated head.ticket
      match checked with
      | none => .ok (.Invalid, tail, first)
      | some next => .ok (.Ready head.work, tail, next)) := by
  simp [rwlog_agenda.queue.offer,
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.take_front,
    alloc.collections.vec_deque.VecDeque.pop_front, StdStorage.removeFirst]
  rfl

/-- A non-charging return keeps the current state. -/
inductive PumpReturn (before : NativeEngine) : Option engine.StepEffect → NativeEngine → Prop where
  | stopped (reason : PumpStopped before) : PumpReturn before none before
  | charged {effect after} (step : PumpStep before effect after) :
      PumpReturn before (some effect) after

/-- Invert an actual native pump call using its physical head and return values. -/
theorem engine.Engine.pump_returned {before after : NativeEngine} {effect : Option engine.StepEffect}
    (returned : engine.Engine.pump nativeStorage before = .ok (effect, after)) :
    PumpReturn before effect after := by
  unfold engine.Engine.pump at returned
  cases failure : before.failure with
  | some error =>
    have flagged : core.option.Option.is_some before.failure = true := by
      simp [failure, core.option.Option.is_some]
    simp only [flagged, ite_true] at returned
    cases Result.ok_injective returned
    exact .stopped (Or.inl (by simp [failure]))
  | none =>
    have clear : core.option.Option.is_some before.failure = false := by
      simp [failure, core.option.Option.is_some]
    simp only [clear, Bool.false_eq_true, ite_false] at returned
    obtain ⟨closed, reads, ran⟩ := returnedBind returned
    cases closed with
    | true =>
      simp only [ite_true] at ran
      cases Result.ok_injective ran
      exact .stopped (Or.inr (Or.inl reads))
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      obtain ⟨⟨offered, tail, cursor⟩, observed, ran⟩ := returnedBind ran
      cases pending : before.pending with
      | nil =>
        rw [pending] at observed
        have shape := Result.ok_injective ((offer_nil before.first_ticket before.next_ticket).symm.trans observed)
        cases shape
        cases Result.ok_injective ran
        have unchanged : { before with pending := [] } = before := by
          cases before
          simp_all
        rw [unchanged]
        exact .stopped (Or.inr (Or.inr pending))
      | cons head oldTail =>
        rw [pending, offer_cons] at observed
        obtain ⟨checked, accepted, receipt⟩ := returnedBind observed
        have active : ActiveHead before head oldTail := ⟨failure, reads, pending⟩
        cases checked with
        | none =>
          cases Result.ok_injective receipt
          cases Result.ok_injective ran
          exact .charged (.rejected active accepted)
        | some next =>
          cases Result.ok_injective receipt
          obtain ⟨⟨result, finished⟩, call, recorded⟩ := returnedBind ran
          cases result with
          | Ok out =>
            cases Result.ok_injective recorded
            exact .charged (.serviced active accepted call)
          | Err error =>
            cases Result.ok_injective recorded
            exact .charged (.serviced active accepted call)

/-- The accepted head matches the current ticket and advances it by exactly one. -/
theorem dispatch_ticket_ready {first allocated ticket next : U64}
    (accepted : rwlog_agenda.dispatch_ticket first allocated ticket = .ok (some next)) :
    first = ticket ∧ ticket.val < allocated.val ∧ next.val = first.val + 1 := by
  unfold rwlog_agenda.dispatch_ticket at accepted
  split at accepted
  · simp at accepted
  · rename_i matching
    have same : first = ticket := UScalar.eq_of_val_eq (by simpa using matching)
    split at accepted
    · simp at accepted
    · rename_i within
      have bounded : ticket.val < allocated.val := by scalar_tac
      obtain ⟨out, added, packed⟩ := returnedBind accepted
      have written : out = next := Option.some.inj (Result.ok_injective packed)
      subst next
      have counted := U64.add_spec (x := first) (y := 1#u64) (by scalar_tac)
      rw [added] at counted
      have grows := (WP.spec_ok (p := fun n : U64 => n.val = first.val + (1#u64).val) out).mp counted
      exact ⟨same, bounded, by simpa using grows⟩

/-- A returned native service has entered the actual dispatch. A dispatch error
returns the exact state produced by dispatch before any retirement. -/
theorem engine.Engine.service_dispatch {before after : NativeEngine} {work : StartupWork}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.service nativeStorage before work = .ok (result, after)) :
    ∃ outcome dispatched,
      engine.Engine.dispatch nativeStorage before work = .ok (outcome, dispatched) ∧
      ∀ error, outcome = .Err error → result = .Err error ∧ after = dispatched := by
  unfold engine.Engine.service at returned
  obtain ⟨_, _, ran⟩ := returnedBind returned
  obtain ⟨⟨outcome, dispatched⟩, called, rest⟩ := returnedBind ran
  refine ⟨outcome, dispatched, called, ?_⟩
  intro error refused
  subst outcome
  simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, eq_comm] using rest

/-- The charged prefix consists of actual FIFO steps in their execution order. -/
inductive PumpTrace : Nat → NativeEngine → NativeEngine → Prop where
  | zero (state : NativeEngine) : PumpTrace 0 state state
  | cons {before middle after : NativeEngine} {effect : engine.StepEffect} {count : Nat}
      (head : PumpStep before effect middle) (tail : PumpTrace count middle after) :
      PumpTrace (count + 1) before after

private theorem body_returned {before : NativeEngine} {work spent : Usize}
    {step : ControlFlow (NativeEngine × Usize) (NativeEngine × Usize)}
    (returned : engine.Engine.advance_loop.body nativeStorage work before spent = .ok step) :
    match step with
    | .done (after, final) => after = before ∧ final = spent ∧
        (¬spent < work ∨ (engine.Engine.pump nativeStorage before = .ok (none, before) ∧ PumpStopped before))
    | .cont (after, next) => spent < work ∧ next.val = spent.val + 1 ∧
        ∃ effect, PumpStep before effect after := by
  unfold engine.Engine.advance_loop.body at returned
  by_cases more : spent < work
  · rw [ite_eq_left more] at returned
    obtain ⟨⟨effect, after⟩, called, rest⟩ := returnedBind returned
    have receipt := engine.Engine.pump_returned called
    cases receipt with
    | stopped reason =>
      have same : ControlFlow.done (before, spent) = step := Result.ok_injective rest
      cases same
      exact ⟨rfl, rfl, Or.inr ⟨called, reason⟩⟩
    | charged head =>
      obtain ⟨next, added, continued⟩ := returnedBind rest
      cases Result.ok_injective continued
      have counted := Usize.add_spec (x := spent) (y := 1#usize) (by scalar_tac)
      rw [added] at counted
      have grew := (WP.spec_ok (p := fun z : Usize => z.val = spent.val + (1#usize).val) next).mp counted
      exact ⟨more, by simpa using grew, ⟨_, head⟩⟩
  · rw [ite_eq_right more] at returned
    cases Result.ok_injective returned
    exact ⟨rfl, rfl, Or.inl more⟩

/-- Count exactly the native head returns before exhaustion or the first quiet pump. -/
theorem engine.Engine.advance_loop_returned {before after : NativeEngine} {work spent final : Usize}
    (bounded : spent ≤ work)
    (returned : engine.Engine.advance_loop nativeStorage before work spent = .ok (after, final)) :
    spent.val ≤ final.val ∧ final.val ≤ work.val ∧
      PumpTrace (final.val - spent.val) before after ∧
      (final.val < work.val →
        engine.Engine.pump nativeStorage after = .ok (none, after) ∧ PumpStopped after) := by
  generalize distance : work.val - spent.val = remaining
  induction remaining using Nat.strong_induction_on generalizing before spent with
  | h remaining ih =>
    unfold engine.Engine.advance_loop at returned
    rw [loop] at returned
    obtain ⟨step, called, rest⟩ := returnedBind returned
    have receipt := body_returned called
    cases step with
    | done out =>
      obtain ⟨state, spentOut⟩ := out
      obtain ⟨same, counted, stopped⟩ := receipt
      cases same
      cases counted
      cases Result.ok_injective rest
      refine ⟨Nat.le_refl _, bounded, by simp; constructor, ?_⟩
      intro more
      exact stopped.resolve_left (fun paused => paused more)
    | cont next =>
      obtain ⟨pumped, nextSpent⟩ := next
      obtain ⟨more, grows, effect, serviced⟩ := receipt
      have nextBound : nextSpent ≤ work := by scalar_tac
      have smaller : work.val - nextSpent.val < remaining := by scalar_tac
      change engine.Engine.advance_loop nativeStorage pumped work nextSpent = .ok (after, final) at rest
      obtain ⟨lower, upper, tail, stopped⟩ :=
        ih (work.val - nextSpent.val) smaller nextBound rest rfl
      have count : final.val - spent.val = (final.val - nextSpent.val) + 1 := by omega
      refine ⟨by omega, upper, ?_, stopped⟩
      rw [count]
      exact .cons serviced tail

/-- Each recorded FIFO step can be run by the extracted native pump. -/
theorem PumpStep.runs {before after : NativeEngine} {effect : engine.StepEffect}
    (step : PumpStep before effect after) :
    engine.Engine.pump nativeStorage before = .ok (some effect, after) := by
  cases step with
  | @rejected head tail offered accepted =>
    have healthy : core.option.Option.is_some before.failure = false := by simp [offered.healthy]
    unfold engine.Engine.pump
    simp only [healthy, Bool.false_eq_true, ite_false, offered.rootOpen, Std.bind_ok, offered.queue]
    change Std.bind (rwlog_agenda.queue.offer fifo (head :: tail) before.first_ticket before.next_ticket) _ = _
    rw [offer_cons, accepted]
    simp only [Std.bind_ok]
    rfl
  | @serviced head tail next result after offered accepted service =>
    have healthy : core.option.Option.is_some before.failure = false := by simp [offered.healthy]
    unfold engine.Engine.pump
    simp only [healthy, Bool.false_eq_true, ite_false, offered.rootOpen, Std.bind_ok, offered.queue]
    change Std.bind (rwlog_agenda.queue.offer fifo (head :: tail) before.first_ticket before.next_ticket) _ = _
    rw [offer_cons, accepted]
    simp only [Std.bind_ok]
    cases result with
    | Ok event =>
      change Std.bind (engine.Engine.service nativeStorage
        { before with pending := tail, first_ticket := next } head.work) _ = .ok (some event, after)
      rw [service, Std.bind_ok]
      rfl
    | Err error =>
      change Std.bind (engine.Engine.service nativeStorage
        { before with pending := tail, first_ticket := next } head.work) _ =
          .ok (some (engine.StepEffect.Failed error), { after with failure := some error })
      rw [service, Std.bind_ok]
      rfl

/-- A finite native trace is realized by supplying precisely its remaining
credits to the extracted loop. -/
theorem PumpTrace.runs {count : Nat} {before after : NativeEngine}
    (trace : PumpTrace count before after) {work spent : Usize}
    (credits : spent.val + count = work.val) :
    engine.Engine.advance_loop nativeStorage before work spent = .ok (after, work) := by
  induction trace generalizing spent with
  | zero before =>
    have same : spent = work := UScalar.val_eq_imp _ _ (by simpa using credits)
    subst spent
    unfold engine.Engine.advance_loop
    rw [loop]
    simp [engine.Engine.advance_loop.body]
  | @cons before middle after effect count head tail ih =>
    have more : spent < work := by scalar_tac
    have addition := Usize.add_spec (x := spent) (y := 1#usize) (by scalar_tac)
    cases added : (spent + 1#usize : Result Usize) using Result.cases with
    | vis e resume => rw [added, WP.spec_vis] at addition; contradiction
    | div => rw [added, WP.spec_div] at addition; contradiction
    | ret incremented =>
      rw [added, WP.spec_ok] at addition
      have remaining : incremented.val + count = work.val := by scalar_tac
      have body : engine.Engine.advance_loop.body nativeStorage work before spent =
          .ok (.cont (middle, incremented)) := by
        simp [engine.Engine.advance_loop.body, more, head.runs, added]
      unfold engine.Engine.advance_loop
      rw [loop]
      change Std.bind (engine.Engine.advance_loop.body nativeStorage work before spent) _ = _
      rw [body, Std.bind_ok]
      exact ih remaining

/-- A returned public advance charges at most its requested budget, recording
every serviced or rejected head before its exact stopping boundary. -/
theorem Query.advance_trace {query next : Query} {work : Usize} {report : engine.Advance}
    (returned : query.advance work = .ok (report, next)) :
    report.spent.val ≤ work.val ∧ PumpTrace report.spent.val query.engine next.engine ∧
      (report.spent.val < work.val →
        engine.Engine.pump nativeStorage next.engine = .ok (none, next.engine) ∧ PumpStopped next.engine) := by
  unfold Query.advance at returned
  obtain ⟨⟨summary, updated⟩, ran, packaged⟩ := returnedBind returned
  cases Result.ok_injective packaged
  unfold engine.Engine.advance at ran
  obtain ⟨_, _, rest⟩ := returnedBind ran
  obtain ⟨⟨state, spent⟩, ranLoop, rest⟩ := returnedBind rest
  obtain ⟨_, _, rest⟩ := returnedBind rest
  obtain ⟨_, _, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  obtain ⟨_, bound, trace, stopped⟩ := engine.Engine.advance_loop_returned (by scalar_tac) ranLoop
  exact ⟨bound, by simpa using trace, stopped⟩

/-- A sequence of actual native steps determines the public advance on the
same number of credits, with the status and interval read from its endpoints. -/
theorem Query.advance_runs_trace {query next : Query} {work first last : Usize}
    {status : engine.EngineStatus} (trace : PumpTrace work.val query.engine next.engine)
    (earlier : engine.Engine.root_rows nativeStorage query.engine = .ok first)
    (later : engine.Engine.root_rows nativeStorage next.engine = .ok last)
    (readStatus : next.status = .ok status) :
    query.advance work = .ok ({ status, spent := work, emitted := { start := first, «end» := last } }, next) := by
  have ran := trace.runs (work := work) (spent := 0#usize) (by simp)
  change engine.Engine.status nativeStorage next.engine = .ok status at readStatus
  simp [Query.advance, engine.Engine.advance, ran, earlier, later, readStatus]

end rwlog_engine
