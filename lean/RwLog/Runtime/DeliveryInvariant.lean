import Mathlib.Data.Set.Basic
import RwLog.Runtime.SchedulerInvariant

/-! A proof view of one Rust producer's reader slots and queue entries.
Storage observations supply unchanged lookups and preservation of tasks
other than the one popped. These are the local map, vector, and deque laws
needed by the delivery invariant. -/

namespace RwLog.Runtime.DeliveryInvariant

inductive Task where
  | consume (reader : Nat)
  | wake (next limit : Nat)

structure Cursor where
  next : Nat
  queued : Bool

structure Snapshot where
  rows : Nat
  count : Nat
  readers : Nat → Option Cursor
  pending : Set Task
  inBounds : ∀ {i r}, readers i = some r → i < count

variable {before after : Snapshot}

def WakeCovers (state : Snapshot) (reader : Nat) : Prop :=
  ∃ next limit, Task.wake next limit ∈ state.pending ∧ next ≤ reader ∧ reader < limit

def Healthy (state : Snapshot) : Prop :=
  ∀ i r, state.readers i = some r →
    r.next ≤ state.rows ∧
    (r.queued = true → Task.consume i ∈ state.pending) ∧
    (r.next < state.rows → r.queued = true ∨ WakeCovers state i)

theorem empty_healthy (empty : ∀ i, before.readers i = none) : Healthy before := by
  intro i reader stored
  rw [empty i] at stored
  cases stored

/-- Finish-publication appends a single row and wakes the reader count at
publication time. Subscriptions installed later get their own catch-up. -/
theorem publish_healthy (healthy : Healthy before)
    (rows : after.rows = before.rows + 1)
    (readers : ∀ i, after.readers i = before.readers i)
    (retains : before.pending ⊆ after.pending)
    (wake : 0 < before.count → Task.wake 0 before.count ∈ after.pending) :
    Healthy after := by
  intro i reader stored
  have lookup : before.readers i = some reader := (readers i).symm.trans stored
  have previous := healthy i reader lookup
  have within := before.inBounds lookup
  refine ⟨by rw [rows]; omega, fun armed => retains (previous.2.1 armed), fun _ => Or.inr ?_⟩
  exact ⟨0, before.count, wake (by omega), Nat.zero_le _, within⟩

/-- Registration begins at row zero and schedules the entire existing
producer prefix, even when its publication wake has already finished. -/
theorem subscribe_healthy (healthy : Healthy before)
    (rows : after.rows = before.rows)
    (atNew : after.readers before.count = some ⟨0, decide (0 < before.rows)⟩)
    (readerFrame : ∀ i, i ≠ before.count → after.readers i = before.readers i)
    (pendingFrame : before.pending ⊆ after.pending)
    (catchUp : 0 < before.rows → Task.consume before.count ∈ after.pending) :
    Healthy after := by
  intro i reader stored
  by_cases created : i = before.count
  · subst i
    have same := Option.some.inj (stored.symm.trans atNew)
    subst reader
    rw [rows]
    exact ⟨Nat.zero_le _, fun armed => catchUp (of_decide_eq_true armed), fun unread => Or.inl (decide_eq_true unread)⟩
  · have previous := healthy i reader ((readerFrame i created).symm.trans stored)
    rw [rows]
    refine ⟨previous.1, fun armed => pendingFrame (previous.2.1 armed), fun unread => ?_⟩
    rcases previous.2.2 unread with armed | ⟨next, limit, holds, l, r⟩
    · exact Or.inl armed
    · exact Or.inr ⟨next, limit, pendingFrame holds, l, r⟩

/-- Popping one wake hands its remaining reader range to a continuation and
schedules the scanned reader if it has unread rows. -/
theorem wake_healthy {next limit : Nat} {old : Cursor} (healthy : Healthy before)
    (rows : after.rows = before.rows)
    (readAt : before.readers next = some old)
    (changed : after.readers next = some ⟨old.next, old.queued || decide (old.next < before.rows)⟩)
    (readerFrame : ∀ i, i ≠ next → after.readers i = before.readers i)
    (pendingFrame : ∀ {task}, task ∈ before.pending → task ≠ .wake next limit → task ∈ after.pending)
    (arm : old.queued = false → old.next < before.rows → Task.consume next ∈ after.pending)
    (suffix : next + 1 < limit → Task.wake (next + 1) limit ∈ after.pending) :
    Healthy after := by
  intro i cursor stored
  by_cases scanned : i = next
  · subst i
    have same := Option.some.inj (stored.symm.trans changed)
    subst cursor
    have previous := healthy next old readAt
    rw [rows]
    refine ⟨previous.1, fun armed => ?_, fun unread => Or.inl (by simp [unread])⟩
    cases initial : old.queued with
    | false =>
      have unread : old.next < before.rows := by simpa [initial] using armed
      exact arm initial unread
    | true =>
      exact pendingFrame (previous.2.1 initial) (by intro h; cases h)
  · have previous := healthy i cursor ((readerFrame i scanned).symm.trans stored)
    rw [rows]
    refine ⟨previous.1, fun armed => pendingFrame (previous.2.1 armed) (by intro h; cases h), fun unread => ?_⟩
    rcases previous.2.2 unread with armed | ⟨first, stop, existsWake, afterFirst, beforeStop⟩
    · exact Or.inl armed
    · apply Or.inr
      by_cases popped : Task.wake first stop = .wake next limit
      · cases popped
        exact ⟨next + 1, limit, suffix (by omega), by omega, beforeStop⟩
      · exact ⟨first, stop, pendingFrame existsWake popped, afterFirst, beforeStop⟩

/-- A successful consume reads one immutable row and covers any remaining
suffix by requeueing that reader. Other reader debts survive the pop. -/
theorem consume_healthy {reader : Nat} {old : Cursor} (healthy : Healthy before)
    (rows : after.rows = before.rows)
    (ready : old.next < before.rows)
    (changed : after.readers reader = some ⟨old.next + 1, decide (old.next + 1 < before.rows)⟩)
    (readerFrame : ∀ i, i ≠ reader → after.readers i = before.readers i)
    (pendingFrame : ∀ {task}, task ∈ before.pending → task ≠ .consume reader → task ∈ after.pending)
    (suffix : old.next + 1 < before.rows → Task.consume reader ∈ after.pending) :
    Healthy after := by
  intro i cursor stored
  by_cases consumed : i = reader
  · subst i
    have same := Option.some.inj (stored.symm.trans changed)
    subst cursor
    rw [rows]
    exact ⟨ready, fun armed => suffix (of_decide_eq_true armed), fun unread => Or.inl (decide_eq_true unread)⟩
  · have previous := healthy i cursor ((readerFrame i consumed).symm.trans stored)
    rw [rows]
    refine ⟨previous.1, fun armed => pendingFrame (previous.2.1 armed) ?_, fun unread => ?_⟩
    · intro equal
      exact consumed (Task.consume.inj equal)
    · rcases previous.2.2 unread with queued | ⟨next, limit, pending, lo, hi⟩
      · exact Or.inl queued
      · exact Or.inr ⟨next, limit, pendingFrame pending (by intro h; cases h), lo, hi⟩

theorem quiet_fully_read (healthy : Healthy before) (quiet : before.pending = ∅)
    {i : Nat} {cursor : Cursor} (stored : before.readers i = some cursor) :
    cursor.next = before.rows := by
  obtain ⟨bound, queued, owed⟩ := healthy i cursor stored
  refine Nat.le_antisymm bound (Nat.le_of_not_gt fun unread => ?_)
  rcases owed unread with ready | ⟨_, _, wake, _, _⟩
  · have pending := queued ready
    rw [quiet] at pending
    exact pending
  · rw [quiet] at wake
    exact wake

private theorem pending_is_serviced {waiting : Nat → List Task} {observed : Nat → Option Task}
    (continues : RwLog.Runtime.SchedulerInvariant.Continues waiting observed) (clock : Nat)
    {task : Task} (member : task ∈ waiting clock) :
    ∃ later, clock ≤ later ∧ observed later = some task := by
  obtain ⟨offset, within, stored⟩ := List.getElem_of_mem member
  have atOffset : (waiting clock)[offset]? = some task := List.getElem?_eq_some_iff.mpr ⟨within, stored⟩
  exact ⟨clock + offset, Nat.le_add_right _ _,
    RwLog.Runtime.SchedulerInvariant.services_position continues clock offset atOffset⟩

/-- A wake uses its fixed range, and every successful resumption queues the
remaining suffix. Every reader in that range is therefore scanned. -/
theorem wake_scans_reader {waiting : Nat → List Task} {observed : Nat → Option Task}
    (continues : RwLog.Runtime.SchedulerInvariant.Continues waiting observed)
    (resumes : ∀ clock next limit, observed clock = some (.wake next limit) →
      next + 1 < limit → Task.wake (next + 1) limit ∈ waiting (clock + 1))
    (clock next limit reader : Nat) (lo : next ≤ reader) (hi : reader < limit)
    (queued : Task.wake next limit ∈ waiting clock) :
    ∃ later, clock ≤ later ∧ observed later = some (.wake reader limit) := by
  have work (remaining clock next : Nat) (range : reader = next + remaining)
      (pending : Task.wake next limit ∈ waiting clock) :
      ∃ later, clock ≤ later ∧ observed later = some (.wake reader limit) := by
    induction remaining generalizing clock next with
    | zero => simpa [range] using pending_is_serviced continues clock pending
    | succ remaining ih =>
      obtain ⟨served, after, read⟩ := pending_is_serviced continues clock pending
      have continuesWake := resumes served next limit read (by omega)
      obtain ⟨later, running, seen⟩ := ih (served + 1) (next + 1) (by omega) continuesWake
      exact ⟨later, Nat.le_trans after (by omega), seen⟩
  exact work (reader - next) clock next (by omega) queued

/-- Decoding a pending task's list position exhibits finite FIFO service
for every reader which has work. The next service is either a read or
one step of a wake which covers that reader. -/
theorem unread_has_service {waiting : Nat → List Task} {observed : Nat → Option Task}
    (continues : RwLog.Runtime.SchedulerInvariant.Continues waiting observed)
    (clock : Nat) (decoded : before.pending = {task | task ∈ waiting clock})
    (healthy : Healthy before) {i : Nat} {cursor : Cursor}
    (stored : before.readers i = some cursor) (unread : cursor.next < before.rows) :
    ∃ later, clock ≤ later ∧
      (observed later = some (.consume i) ∨
        ∃ next limit, next ≤ i ∧ i < limit ∧ observed later = some (.wake next limit)) := by
  obtain ⟨_, armed, owed⟩ := healthy i cursor stored
  have services {task : Task} (pending : task ∈ before.pending) :
      ∃ later, clock ≤ later ∧ observed later = some task := by
    rw [decoded] at pending
    exact pending_is_serviced continues clock pending
  rcases owed unread with directly | ⟨next, limit, pending, lo, hi⟩
  · obtain ⟨later, after, read⟩ := services (armed directly)
    exact ⟨later, after, Or.inl read⟩
  · obtain ⟨later, after, wake⟩ := services pending
    exact ⟨later, after, Or.inr ⟨next, limit, lo, hi, wake⟩⟩

end RwLog.Runtime.DeliveryInvariant
