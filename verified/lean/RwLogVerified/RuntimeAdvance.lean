import RwLogVerified.RuntimeQueue
import RwLog.Runtime.SchedulerInvariant

namespace RwLogVerified.RuntimeAdvance

open Aeneas Aeneas.Std Result ControlFlow rwlog_agenda
open RwLog.Runtime.SchedulerInvariant

/-- Successful service counts one offer from the live FIFO. A failed offer
leaves the state in place and is not charged. -/
inductive Runs {S : Type} (offered : S → S → Prop) : Nat → S → S → Prop where
  | zero (state) : Runs offered 0 state state
  | snoc {n first before after} : Runs offered n first before → offered before after →
      Runs offered (n + 1) first after

structure ServiceAt {S Status Row : Type} (service : advance.Service S Status)
    (valid : S → Prop) (offered : S → S → Prop) (idle : S → Prop)
    (rows : S → List Row) (status : S → Status) : Prop where
  pump : ∀ state, valid state → service.pump_one state ⦃ result =>
    match result.1 with
    | some () => valid result.2 ∧ offered state result.2
    | none => result.2 = state ∧ idle state ⦄
  count : ∀ state, valid state → service.rows state ⦃ count => count.val = (rows state).length ⦄
  statusAt : ∀ state, valid state → service.status state ⦃ result => result = status state ⦄
  keepsRows : ∀ before after, offered before after → ∃ added, rows after = rows before ++ added

def Offered {S Work Row : Type} (queue : S → List Work) (rows : S → List Row)
    (before after : S) : Prop :=
  (∃ work, FifoStep (queue before) work (queue after)) ∧ ∃ added, rows after = rows before ++ added

def offerAt {S Work Row : Type} (valid : S → Prop) (tasks : S → List Work) (rows : S → List Row)
    (state : S) (event : queue.Offer Work × S) : Prop :=
  match event.1 with
  | .Idle => event.2 = state ∧ tasks state = []
  | .Invalid => False
  | .Ready work => valid event.2 ∧ rows event.2 = rows state ∧
      tasks state = work :: tasks event.2

/-- The storage adapter obtains the exact offer from its aligned native
queue. Its enclosing update installs the returned queue and frontier. -/
theorem offer_from_aligned {S Storage Work Row : Type}
    (native : queue.Fifo Storage (queue.Ticketed Work)) (view : Storage → List (queue.Ticketed Work))
    (fifo : RuntimeQueue.FifoAt native view) (valid : S → Prop) (tasks : S → List Work)
    (rows : S → List Row) (state : S) (storage : Storage) (first allocated : U64)
    (install : Storage → U64 → S)
    (alignment : RuntimeQueue.Contiguous first.val allocated.val (view storage))
    (queueBefore : tasks state = (view storage).map queue.Ticketed.work)
    (queueAfter : ∀ updated next, tasks (install updated next) = (view updated).map queue.Ticketed.work)
    (idle : ∀ updated next, view storage = [] → view updated = [] → next = first → install updated next = state)
    (framed : ∀ updated next, rows (install updated next) = rows state)
    (keeps : ∀ updated next, RuntimeQueue.Contiguous next.val allocated.val (view updated) →
      valid (install updated next)) :
    queue.offer native storage first allocated ⦃ (event, updated, next) =>
      offerAt valid tasks rows state (event, install updated next) ⦄ := by
  apply WP.spec_mono (RuntimeQueue.offer_aligned native view fifo storage first allocated alignment)
  rintro ⟨event, updated, next⟩ ⟨aligned, receipt⟩
  cases event with
  | Idle =>
    obtain ⟨empty, noneLeft, same⟩ := receipt
    exact ⟨idle updated next empty noneLeft same, by simp [queueBefore, empty]⟩
  | Invalid => exact receipt
  | Ready work =>
    obtain ⟨head, found, same, rest⟩ := receipt
    refine ⟨keeps updated next aligned, framed updated next, ?_⟩
    rw [queueBefore, queueAfter, rest]
    cases before : view storage with
    | nil => simp [before] at found
    | cons ticket tail =>
      have id : ticket = head := by simpa [before] using found
      subst ticket
      simp [same]

/-- Contracts at the production pump's storage and work boundaries. The
outer control flow and stop/failure handling come from extracted Rust. -/
structure PumpLaws {S Work Effect Error Row : Type} (pump : queue.Pump S Work Effect Error)
    (valid stopped : S → Prop) (queue : S → List Work) (rows : S → List Row) : Prop where
  stoppedAt : ∀ state, valid state → pump.stopped state ⦃ b => b = true ↔ stopped state ⦄
  front : ∀ state, valid state → ¬stopped state → pump.offer state ⦃ out => offerAt valid queue rows state out ⦄
  work : ∀ state task, valid state → pump.run state task ⦃ out =>
    valid out.2 ∧ (∃ spawned, queue out.2 = queue state ++ spawned) ∧ ∃ added, rows out.2 = rows state ++ added ⦄
  fail : ∀ state error, valid state → pump.fail state error ⦃ out =>
    valid out.2 ∧ stopped out.2 ∧ queue out.2 = queue state ∧ rows out.2 = rows state ⦄

/-- Each charged pulse is exactly one checked FIFO offer. Successful
dispatch and reported dispatch failure both preserve previously emitted rows. -/
theorem pump_spec {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {valid stopped : S → Prop} {queue : S → List Work} {rows : S → List Row}
    (laws : PumpLaws pump valid stopped queue rows) (state : S) (invalid : Error) (initial : valid state) :
    rwlog_agenda.queue.pump pump state invalid ⦃ (effect, final) =>
      valid final ∧ (match effect with
        | none => final = state ∧ (queue state = [] ∨ stopped state)
        | some _ => Offered queue rows state final) ⦄ := by
  unfold rwlog_agenda.queue.pump
  step with laws.stoppedAt state initial as ⟨stoppedNow, reflects⟩
  cases stoppedNow with
  | true =>
    exact (WP.spec_ok _).mpr ⟨initial, rfl, Or.inr (reflects.mp rfl)⟩
  | false =>
    have running : ¬stopped state := fun seen => Bool.noConfusion (reflects.mpr seen)
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with laws.front state initial running as ⟨event, popped, front⟩
    cases event with
    | Idle =>
      obtain ⟨rfl, empty⟩ := front
      exact (WP.spec_ok _).mpr ⟨initial, rfl, Or.inl empty⟩
    | Invalid => exact False.elim front
    | Ready work =>
      obtain ⟨ready, framedRows, head⟩ := front
      refine WP.spec_bind (laws.work popped work ready) ?_
      rintro ⟨outcome, serviced⟩ ⟨healthy, ⟨spawned, appended⟩, ⟨added, published⟩⟩
      cases outcome with
      | Ok effect =>
        exact (WP.spec_ok _).mpr ⟨healthy,
          ⟨work, queue popped, spawned, head, appended⟩, ⟨added, published.trans (congrArg (· ++ added) framedRows)⟩⟩
      | Err error =>
        step with laws.fail serviced error healthy as ⟨effect, failedState, stillValid, failedThere, sameTasks, sameRows⟩
        exact ⟨stillValid, ⟨work, queue popped, spawned, head, sameTasks.trans appended⟩,
          ⟨added, by rw [sameRows, published, framedRows]⟩⟩

/-- The production credit counter observes the same checked offer
whether dispatch returned an effect or latched a failure. -/
theorem pulse_spec {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {valid stopped : S → Prop} {queue : S → List Work} {rows : S → List Row}
    (laws : PumpLaws pump valid stopped queue rows) (state : S) (invalid : Error) (initial : valid state) :
    rwlog_agenda.queue.pulse pump state invalid ⦃ result =>
      match result.1 with
      | some () => valid result.2 ∧ Offered queue rows state result.2
      | none => result.2 = state ∧ (queue state = [] ∨ stopped state) ⦄ := by
  unfold rwlog_agenda.queue.pulse
  step with pump_spec laws state invalid initial as ⟨effect, final, healthy, transition⟩
  cases effect with
  | none => exact (WP.spec_ok _).mpr transition
  | some occurred => exact (WP.spec_ok _).mpr ⟨healthy, transition⟩

/-- Connect the budget loop to the extracted pulse implementation.
The remaining native observations read the root count and lifecycle. -/
theorem service_of_pulse {S Work Effect Error Row Status : Type}
    {service : advance.Service S Status} {pump : queue.Pump S Work Effect Error}
    {valid stopped : S → Prop} {queue : S → List Work} {rows : S → List Row} {status : S → Status}
    (laws : PumpLaws pump valid stopped queue rows) (invalid : Error)
    (usesPulse : ∀ state, service.pump_one state = rwlog_agenda.queue.pulse pump state invalid)
    (count : ∀ state, valid state → service.rows state ⦃ count => count.val = (rows state).length ⦄)
    (observe : ∀ state, valid state → service.status state ⦃ result => result = status state ⦄) :
    ServiceAt service valid (Offered queue rows) (fun state => queue state = [] ∨ stopped state) rows status := by
  refine ⟨?_, count, observe, fun _ _ h => h.2⟩
  intro state healthy
  rw [usesPulse]
  exact pulse_spec laws state invalid healthy

theorem Runs.rows_prefix {S Row : Type} {offered : S → S → Prop} {rows : S → List Row}
    (keeps : ∀ before after, offered before after → ∃ added, rows after = rows before ++ added)
    {n first final} (run : Runs offered n first final) : ∃ added, rows final = rows first ++ added := by
  induction run with
  | zero _ => exact ⟨[], by simp⟩
  | snoc _ pulse ih =>
    obtain ⟨old, before⟩ := ih
    obtain ⟨fresh, after⟩ := keeps _ _ pulse
    exact ⟨old ++ fresh, by rw [after, before, List.append_assoc]⟩

variable {S Task : Type} {offered : S → S → Prop} {queue : S → List Task}

theorem Runs.keeps_queued (fifo : ∀ before after, offered before after →
    ∃ task, FifoStep (queue before) task (queue after))
    {n first final offset task} (run : Runs offered n first final)
    (pending : (queue first)[offset]? = some task) (stillQueued : n ≤ offset) :
    (queue final)[offset - n]? = some task := by
  induction run with
  | zero _ => simpa using pending
  | @snoc n first before after run pulse ih =>
    obtain ⟨_, waiting, added, oldQueue, nextQueue⟩ := fifo before after pulse
    have old := ih pending (by omega)
    rw [oldQueue, show offset - n = (offset - (n + 1)) + 1 by omega] at old
    simp only [List.getElem?_cons_succ] at old
    rw [nextQueue, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]
    exact old

theorem Runs.visits_queued (fifo : ∀ before after, offered before after →
    ∃ task, FifoStep (queue before) task (queue after))
    {n first final offset task} (run : Runs offered n first final)
    (pending : (queue first)[offset]? = some task) (served : offset < n) :
    ∃ before after, Runs offered offset first before ∧ offered before after ∧
      FifoStep (queue before) task (queue after) := by
  induction run with
  | zero _ => omega
  | @snoc n first before after run pulse ih =>
    by_cases visited : offset < n
    · exact ih pending visited
    · have same : offset = n := by omega
      have current := run.keeps_queued fifo pending (by omega)
      obtain ⟨head, waiting, added, oldQueue, nextQueue⟩ := fifo before after pulse
      have atFront : head = task := by simpa [same, oldQueue] using current
      exact ⟨before, after, same ▸ run, pulse, waiting, added, atFront ▸ oldQueue, nextQueue⟩

private theorem loop_spec {S Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {offered : S → S → Prop} {idle : S → Prop}
    {rows : S → List Row} {status : S → Status} (laws : ServiceAt service valid offered idle rows status)
    (state : S) (work : Usize) (initial : valid state) :
    advance.advance_loop service state work 0#usize ⦃ out =>
      valid out.1 ∧ out.2.val ≤ work.val ∧ Runs offered out.2.val state out.1 ∧
        (out.2.val < work.val → idle out.1) ⦄ := by
  unfold advance.advance_loop
  let Inv : S × Usize → Prop := fun (current, spent) =>
    valid current ∧ spent.val ≤ work.val ∧ Runs offered spent.val state current
  apply loop.spec_decr_nat (fun st : S × Usize => work.val - st.2.val) Inv
  · rintro ⟨current, spent⟩ ⟨good, bound, trace⟩
    unfold advance.advance_loop.body
    dsimp only
    split
    · rename_i hasWork
      refine WP.spec_bind (laws.pump current good) ?_
      rintro ⟨dispatched, next⟩ receipt
      cases dispatched with
      | none =>
        obtain ⟨rfl, stopped⟩ : next = current ∧ idle current := by simpa using receipt
        simpa [WP.spec_ok] using And.intro good (And.intro bound (And.intro trace (fun _ => stopped)))
      | some served =>
        cases served
        have continued : valid next ∧ offered current next := by simpa using receipt
        step with Usize.add_spec (x := spent) (y := 1#usize) (by scalar_tac) as ⟨nextSpent, counted⟩
        have grows : nextSpent.val = spent.val + 1 := by scalar_tac
        exact ⟨⟨continued.1, by scalar_tac, grows ▸ trace.snoc continued.2⟩, by scalar_tac⟩
    · simp only [WP.spec_ok]
      exact ⟨good, bound, trace, fun more => False.elim (by scalar_tac)⟩
  · exact ⟨initial, Nat.zero_le _, .zero state⟩

/-- The production advance observes exactly a prefix of the pump offers.
Its emission range names the newly appended root rows, even across a pause. -/
theorem advance_spec {S Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {offered : S → S → Prop} {idle : S → Prop}
    {rows : S → List Row} {status : S → Status} (laws : ServiceAt service valid offered idle rows status)
    (state : S) (work : Usize) (initial : valid state) :
    advance.advance service state work ⦃ (report, final) =>
      valid final ∧ report.spent.val ≤ work.val ∧ Runs offered report.spent.val state final ∧
      (report.spent.val < work.val → idle final) ∧ report.status = status final ∧
      report.first.val = (rows state).length ∧ report.end.val = (rows final).length ∧
      ∃ added, rows final = rows state ++ added ∧ report.end.val = report.first.val + added.length ⦄ := by
  unfold advance.advance
  step with laws.count state initial as ⟨first, start⟩
  step with loop_spec laws state work initial as ⟨final, spent, good, bound, run, stopped⟩
  step with laws.statusAt final good as ⟨observed, readsStatus⟩
  step with laws.count final good as ⟨last, finish⟩
  obtain ⟨added, appends⟩ := run.rows_prefix laws.keepsRows
  refine ⟨good, bound, run, stopped, readsStatus, start, finish, added, appends, ?_⟩
  rw [finish, start, appends, List.length_append]

/-- An obligation already in the queue is visited within its FIFO position
when the caller supplies that many credits and the query still requires service. -/
theorem advance_visits_queued {Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {idle retired : S → Prop} {rows : S → List Row} {status : S → Status}
    (laws : ServiceAt service valid offered idle rows status)
    (fifo : ∀ before after, offered before after → ∃ task, FifoStep (queue before) task (queue after))
    (stops : ∀ state, valid state → idle state → queue state = [] ∨ retired state)
    (state : S) (work : Usize) (initial : valid state) {offset : Nat} {task : Task}
    (pending : (queue state)[offset]? = some task) (credit : offset < work.val) :
    advance.advance service state work ⦃ (_, final) => retired final ∨
      ∃ before after, Runs offered offset state before ∧ offered before after ∧
        FifoStep (queue before) task (queue after) ⦄ := by
  apply WP.spec_mono (advance_spec laws state work initial)
  rintro ⟨report, final⟩ ⟨good, _, run, stopped, _⟩
  by_cases enough : offset < report.spent.val
  · exact Or.inr (run.visits_queued fifo pending enough)
  · rcases stops final good (stopped (by omega)) with empty | failure
    · have unread := run.keeps_queued fifo pending (by omega)
      simp [empty] at unread
    · exact Or.inl failure

end RwLogVerified.RuntimeAdvance
