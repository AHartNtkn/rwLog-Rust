import RwlogAgenda.Funs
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
when the caller supplies that many credits and service does not fail. -/
theorem advance_visits_queued {Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {idle failed : S → Prop} {rows : S → List Row} {status : S → Status}
    (laws : ServiceAt service valid offered idle rows status)
    (fifo : ∀ before after, offered before after → ∃ task, FifoStep (queue before) task (queue after))
    (stops : ∀ state, valid state → idle state → queue state = [] ∨ failed state)
    (state : S) (work : Usize) (initial : valid state) {offset : Nat} {task : Task}
    (pending : (queue state)[offset]? = some task) (credit : offset < work.val) :
    advance.advance service state work ⦃ (_, final) => failed final ∨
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
