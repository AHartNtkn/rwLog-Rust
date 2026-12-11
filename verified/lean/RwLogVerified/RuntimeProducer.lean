import RwLogVerified.RuntimeQueue
import RwLogVerified.RuntimeComponent

/-! One per-table count includes both queued row-producing work and the
current item until it has queued its successors. -/

open Aeneas Aeneas.Std Result rwlog_agenda

namespace RwLogVerified.RuntimeProducer

def UpdatedAt (leading : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (receipt : producer.Admission) (after : Option completion.ComponentProbe) : Prop :=
  match leading with
  | none => receipt.updated = none ∧ after = probe
  | some owner =>
    owner.closed = false ∧
    (∃ owed, receipt.updated = some (owner.table, owed) ∧ owed.val = owner.outstanding.val + 1) ∧
    after = probe.map fun visit => { visit with dirty := visit.dirty || decide (owner.mark = visit.stamp) }

def AdmissionAt {T : Type} (queued : List (queue.Ticketed T)) (allocated : U64) (work : T)
    (owner : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (receipt : core.result.Result producer.Admission producer.ProducerError)
    (after : List (queue.Ticketed T)) (newProbe : Option completion.ComponentProbe) : Prop :=
  match receipt with
  | .Err .Invalid => (∃ table, owner = some table ∧ table.closed = true) ∧ after = queued ∧ newProbe = probe
  | .Err .Capacity => after = queued ∧ newProbe = probe ∧
      (U64.max < allocated.val + 1 ∨ ∃ table, owner = some table ∧ Usize.max < table.outstanding.val + 1)
  | .Ok admission =>
    admission.first_unused.val = allocated.val + 1 ∧ after = queued ++ [⟨allocated, work⟩] ∧
      UpdatedAt owner probe admission newProbe

/-- The production admission appends exactly one ticket and increments its
producer. A completion walk that has marked the producer is invalidated by
that same transition. A failed admission leaves the queue and probe intact. -/
theorem admit_spec {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) (work : T)
    (owner : Option producer.Producer) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe ⦄ := by
  unfold producer.admit
  cases owner with
  | none =>
    step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
    cases next with
    | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, .inl effect.1⟩
    | some _ => exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, rfl, rfl⟩
  | some table =>
    cases sealed : table.closed with
    | true =>
      simp only [sealed, ite_true, WP.spec_ok]
      exact ⟨⟨table, rfl, sealed⟩, rfl, rfl⟩
    | false =>
      simp only [sealed, Bool.false_eq_true, ite_false, lift, Std.bind_ok]
      have increase := Usize.checked_add_bv_spec table.outstanding 1#usize
      cases added : table.outstanding.checked_add 1#usize with
      | none =>
        rw [added] at increase
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inr ⟨table, rfl, increase⟩⟩
      | some owed =>
        rw [added] at increase
        step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
        cases next with
        | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, .inl effect.1⟩
        | some ticket =>
          cases probe with
          | none =>
            exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, sealed, ⟨owed, rfl, increase.2.1⟩, rfl⟩
          | some active =>
            step with RuntimeComponent.note_row_work_spec active table.mark as ⟨marked, changed⟩
            exact ⟨effect.1, effect.2, sealed, ⟨owed, rfl, increase.2.1⟩, congrArg some changed⟩

theorem retire_spec (outstanding : Usize) :
    producer.retire outstanding ⦃ (result, remaining) =>
      match result with
      | .Err error => error = .Invalid ∧ outstanding.val = 0 ∧ remaining = outstanding
      | .Ok _ => remaining.val + 1 = outstanding.val ⦄ := by
  unfold producer.retire
  simp only [lift, Std.bind_ok]
  have checked := Usize.checked_sub_bv_spec outstanding 1#usize
  cases removed : outstanding.checked_sub 1#usize with
  | none =>
    rw [removed] at checked
    exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, rfl⟩
  | some remaining =>
    rw [removed] at checked
    apply (WP.spec_ok _).mpr
    change remaining.val + 1 = outstanding.val
    have positive : 1 ≤ outstanding.val := checked.1
    have reduced : remaining.val = outstanding.val - 1 := checked.2.1
    rw [reduced, Nat.sub_add_cancel positive]

def queuedFor {T : Type} (owns : T → Option Usize) (table : Usize)
    (waiting : List (queue.Ticketed T)) : Nat :=
  waiting.countP fun ticket => owns ticket.work == some table

def Owed {T : Type} (owns : T → Option Usize) (table : Usize)
    (waiting : List (queue.Ticketed T)) (running : Option Usize) : Nat :=
  queuedFor owns table waiting + if running = some table then 1 else 0

/-- Moving the FIFO head into service preserves every table's count. -/
theorem offered_preserves_owed {T : Type} (owns : T → Option Usize) (target : Usize)
    (ticket : queue.Ticketed T) (remaining : List (queue.Ticketed T)) :
    Owed owns target (ticket :: remaining) none = Owed owns target remaining (owns ticket.work) := by
  simp [Owed, queuedFor, List.countP_cons]

def installedCount (target : Usize) (previous : Nat) : Option (Usize × Usize) → Nat
  | none => previous
  | some (table, count) => if table = target then count.val else previous

/-- A successful native admission adds precisely one unit to the owner,
and keeps every other table's count. The in-service item remains charged. -/
theorem admit_preserves_owed {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) (work : T)
    (owner : Option producer.Producer) (owns : T → Option Usize) (running : Option Usize)
    (target : Usize) (corresponds : owner.map producer.Producer.table = owns work)
    (counts : ∀ table, owner = some table →
      table.outstanding.val = Owed owns table.table (view queue) running) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe ∧
      match receipt with
      | .Err _ => Owed owns target (view after) running = Owed owns target (view queue) running
      | .Ok admission =>
        (admission.updated.map Prod.fst = owns work) ∧
        installedCount target (Owed owns target (view queue) running) admission.updated =
          Owed owns target (view after) running ⦄ := by
  refine WP.spec_mono (admit_spec native view laws queue probe allocated work owner) ?_
  rintro ⟨result, after, active⟩ transition
  refine ⟨transition, ?_⟩
  cases result with
  | Err error =>
    cases error with
    | Invalid =>
      change _ ∧ view after = view queue ∧ active = probe at transition
      rw [transition.2.1]
    | Capacity =>
      change view after = view queue ∧ _ at transition
      rw [transition.1]
  | Ok receipt =>
    obtain ⟨_, appended, producerAt⟩ := transition
    rw [appended]
    cases owner with
    | none =>
      have independent : owns work = none := corresponds.symm
      obtain ⟨read, _⟩ := producerAt
      simp [read, independent, installedCount, Owed, queuedFor]
    | some producer =>
      have produced : owns work = some producer.table := corresponds.symm
      obtain ⟨_, ⟨count, updated, increased⟩, _⟩ := producerAt
      refine ⟨by simp [updated, produced], ?_⟩
      by_cases here : producer.table = target
      · subst target
        simp [installedCount, updated, increased, counts producer rfl, produced, Owed, queuedFor]
        omega
      · simp [installedCount, updated, produced, here, Owed, queuedFor]

/-- Retiring an item only after its successors have been admitted leaves
the producer with exactly the number of queued obligations. -/
theorem retire_leaves_queue {T : Type} (owns : T → Option Usize) (target outstanding : Usize)
    (waiting : List (queue.Ticketed T))
    (accounted : outstanding.val = Owed owns target waiting (some target)) :
    producer.retire outstanding ⦃ (result, remaining) =>
      result = .Ok () ∧ remaining.val = Owed owns target waiting none ⦄ := by
  refine WP.spec_mono (retire_spec outstanding) ?_
  rintro ⟨result, remaining⟩ exactCount
  have positive : outstanding.val = queuedFor owns target waiting + 1 := by simpa [Owed] using accounted
  cases result with
  | Err error =>
    have zero : outstanding.val = 0 := exactCount.2.1
    omega
  | Ok done =>
    cases done
    refine ⟨rfl, ?_⟩
    have paid : remaining.val + 1 = outstanding.val := exactCount
    simpa [Owed] using Nat.add_right_cancel (paid.trans positive)

/-- Between work items, a zero count is exact absence of row-producing
tickets for this table. Unrelated work may still be queued. -/
theorem zero_owed {T : Type} (owns : T → Option Usize) (target : Usize)
    (waiting : List (queue.Ticketed T)) :
    Owed owns target waiting none = 0 ↔ ∀ ticket ∈ waiting, owns ticket.work ≠ some target := by
  simp [Owed, queuedFor]

theorem accounted_close_exact {T A B C : Type} (owns : T → Option Usize) (target pending : Usize)
    (waiting : List (queue.Ticketed T)) (accounted : pending.val = Owed owns target waiting none)
    (join : Bool) (left right : completion.InputProgress)
    {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C)
    (lhs : RuntimeCompletion.InputAt leftFull leftSeen left)
    (rhs : RuntimeCompletion.InputAt rightFull rightSeen right)
    (ran : (∀ ticket ∈ waiting, owns ticket.work ≠ some target) → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    completion.can_close pending join left right ⦃ sealed =>
      sealed = true → output = combine leftFull rightFull ⦄ := by
  apply RuntimeCompletion.can_close_exact pending join left right combine lhs rhs _ leftZero rightZero
  intro idle
  exact ran ((zero_owed owns target waiting).mp (accounted.symm.trans idle))

end RwLogVerified.RuntimeProducer
