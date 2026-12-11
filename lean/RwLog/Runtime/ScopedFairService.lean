import RwLog.Runtime.DeliveryInvariant
import Mathlib.Data.Nat.Find

/-! Fair service for one registered reader in the full native FIFO.
Work owned by other tables or by the solver stays in the FIFO projection. -/

namespace RwLog.Runtime.DeliveryInvariant

open SchedulerInvariant

abbrev GlobalJob := Option (Nat × Task)

private theorem dispatches_pending {pending : Nat → List GlobalJob} {offered : Nat → Option GlobalJob}
    (continues : Continues pending offered) {clock : Nat} {job : GlobalJob} (member : job ∈ pending clock) :
    ∃ served, clock ≤ served ∧ offered served = some job := by
  obtain ⟨offset, bounds, atOffset⟩ := List.getElem_of_mem member
  exact ⟨clock + offset, Nat.le_add_right _ _,
    services_position continues clock offset (List.getElem?_eq_some_iff.mpr ⟨bounds, atOffset⟩)⟩

/-- The per-reader facts needed from the actual Rust steps. Only successful
dispatches are counted. The separate status contract deals with failures. -/
structure ReaderTrace (producer reader : Nat) (snapshot : Nat → Snapshot)
    (pending : Nat → List GlobalJob) (offered : Nat → Option GlobalJob) : Prop where
  fifo : Continues pending offered
  healthy : ∀ clock, Healthy (snapshot clock)
  projects : ∀ clock, (snapshot clock).pending = {job | some (producer, job) ∈ pending clock}
  rowGrowth : ∀ clock, (snapshot clock).rows ≤ (snapshot (clock + 1)).rows
  cursorStep : ∀ clock old, (snapshot clock).readers reader = some old →
    ∃ new, (snapshot (clock + 1)).readers reader = some new ∧
      (offered clock = some (some (producer, .consume reader)) → new.next = old.next + 1) ∧
      (offered clock ≠ some (some (producer, .consume reader)) → new.next = old.next)
  wakeSuffix : ∀ clock next limit, offered clock = some (some (producer, .wake next limit)) →
    next + 1 < limit → some (producer, .wake (next + 1) limit) ∈ pending (clock + 1)
  wakeReader : ∀ clock limit old, offered clock = some (some (producer, .wake reader limit)) →
    (snapshot clock).readers reader = some old → old.next < (snapshot clock).rows →
    some (producer, .consume reader) ∈ pending (clock + 1)

variable {producer reader : Nat} {snapshot : Nat → Snapshot}
variable {pending : Nat → List GlobalJob} {offered : Nat → Option GlobalJob}
variable (trace : ReaderTrace producer reader snapshot pending offered)

include trace

theorem ReaderTrace.retains_registered {clock budget : Nat} {old : Cursor}
    (registered : (snapshot clock).readers reader = some old) :
    ∃ new, (snapshot (clock + budget)).readers reader = some new ∧ old.next ≤ new.next := by
  induction budget with
  | zero => exact ⟨old, registered, Nat.le_refl _⟩
  | succ budget ih =>
    obtain ⟨prior, oldAt, atLeast⟩ := ih
    obtain ⟨new, installed, advanced⟩ := trace.cursorStep (clock + budget) prior oldAt
    refine ⟨new, installed, atLeast.trans ?_⟩
    by_cases consumes : offered (clock + budget) = some (some (producer, .consume reader))
    · rw [advanced.1 consumes]
      exact Nat.le_succ _
    · rw [advanced.2 consumes]

theorem ReaderTrace.retains_rows (clock budget : Nat) :
    (snapshot clock).rows ≤ (snapshot (clock + budget)).rows := by
  induction budget with
  | zero => exact Nat.le_refl _
  | succ budget ih => exact ih.trans (trace.rowGrowth (clock + budget))

/-- A global FIFO, including arbitrary work for other tables, still
dispatches a covering wake's successive scanner indices. -/
theorem ReaderTrace.wake_reaches_registered (clock next limit : Nat)
    (start : next ≤ reader) (stop : reader < limit)
    (present : some (producer, .wake next limit) ∈ pending clock) :
    ∃ served, clock ≤ served ∧ offered served = some (some (producer, .wake reader limit)) := by
  have run (distance clock next : Nat) (scans : reader = next + distance)
      (queued : some (producer, .wake next limit) ∈ pending clock) :
      ∃ served, clock ≤ served ∧ offered served = some (some (producer, .wake reader limit)) := by
    induction distance generalizing clock next with
    | zero => simpa [scans] using dispatches_pending trace.fifo queued
    | succ distance ih =>
      obtain ⟨atHead, later, dispatched⟩ := dispatches_pending trace.fifo queued
      have suffix := trace.wakeSuffix atHead next limit dispatched (by omega)
      obtain ⟨served, further, observed⟩ := ih (atHead + 1) (next + 1) (by omega) suffix
      exact ⟨served, by omega, observed⟩
  exact run (reader - next) clock next (by omega) present

theorem ReaderTrace.unread_eventually_advances {clock : Nat} {old : Cursor}
    (registered : (snapshot clock).readers reader = some old) (unread : old.next < (snapshot clock).rows) :
    ∃ later new, clock < later ∧ (snapshot later).readers reader = some new ∧ old.next < new.next := by
  have afterConsume (now : Nat) (still : clock ≤ now)
      (consumes : offered now = some (some (producer, .consume reader))) :
      ∃ later new, clock < later ∧ (snapshot later).readers reader = some new ∧ old.next < new.next := by
    obtain ⟨before, installed, atLeast⟩ := trace.retains_registered
      (budget := now - clock) registered
    rw [Nat.add_sub_of_le still] at installed
    obtain ⟨after, present, next⟩ := trace.cursorStep now before installed
    have advanced := next.1 consumes
    exact ⟨now + 1, after, by omega, present, by omega⟩
  have afterQueued (now : Nat) (still : clock ≤ now)
      (queued : some (producer, .consume reader) ∈ pending now) :
      ∃ later new, clock < later ∧ (snapshot later).readers reader = some new ∧ old.next < new.next := by
    obtain ⟨event, future, observed⟩ := dispatches_pending trace.fifo queued
    exact afterConsume event (still.trans future) observed
  obtain ⟨_, ready, scheduled⟩ := trace.healthy clock reader old registered
  rcases scheduled unread with armed | ⟨next, limit, wake, first, last⟩
  · have queued := ready armed
    rw [trace.projects] at queued
    exact afterQueued clock (Nat.le_refl _) queued
  · rw [trace.projects] at wake
    obtain ⟨event, later, dispatched⟩ := trace.wake_reaches_registered clock next limit first last wake
    obtain ⟨current, read, atLeast⟩ := trace.retains_registered (budget := event - clock) registered
    rw [Nat.add_sub_of_le later] at read
    by_cases advanced : old.next < current.next
    · have strict : clock < event := by
        by_contra! early
        have same : clock = event := Nat.le_antisymm later early
        rw [← same, registered] at read
        exact Nat.lt_irrefl _ ((Option.some.inj read) ▸ advanced)
      exact ⟨event, current, strict, read, advanced⟩
    · have rows := trace.retains_rows clock (event - clock)
      rw [Nat.add_sub_of_le later] at rows
      have arm := trace.wakeReader event limit current dispatched read (by omega)
      exact afterQueued (event + 1) (by omega) arm

/-- Every row in one retained snapshot is consumed after a finite number
of successful global dispatches, even when the producer keeps growing. -/
theorem ReaderTrace.prefix_drains {clock limit : Nat} {old : Cursor}
    (registered : (snapshot clock).readers reader = some old) (retained : limit ≤ (snapshot clock).rows) :
    ∃ later new, clock ≤ later ∧ (snapshot later).readers reader = some new ∧ limit ≤ new.next := by
  have finish (budget clock : Nat) (old : Cursor)
      (toRead : limit - old.next ≤ budget) (present : (snapshot clock).readers reader = some old)
      (retained : limit ≤ (snapshot clock).rows) :
      ∃ later new, clock ≤ later ∧ (snapshot later).readers reader = some new ∧ limit ≤ new.next := by
    induction budget generalizing clock old with
    | zero => exact ⟨clock, old, Nat.le_refl _, present, by omega⟩
    | succ budget ih =>
      by_cases done : limit ≤ old.next
      · exact ⟨clock, old, Nat.le_refl _, present, done⟩
      · obtain ⟨later, more, advances, ready, strictly⟩ := trace.unread_eventually_advances present (by omega)
        have rows := trace.retains_rows clock (later - clock)
        rw [Nat.add_sub_of_le (Nat.le_of_lt advances)] at rows
        obtain ⟨after, new, seen, registered, all⟩ := ih later more (by omega) ready (retained.trans rows)
        exact ⟨after, new, (Nat.le_of_lt advances).trans seen, registered, all⟩
  exact finish (limit - old.next) clock old (Nat.le_refl _) registered retained


/-- The cursor crosses an immutable row index at its exact consume event. -/
theorem ReaderTrace.retained_row_serviced {clock row : Nat} {old : Cursor}
    (registered : (snapshot clock).readers reader = some old)
    (unconsumed : old.next ≤ row) (available : row < (snapshot clock).rows) :
    ∃ event cursor, clock ≤ event ∧ (snapshot event).readers reader = some cursor ∧
      cursor.next = row ∧ offered event = some (some (producer, .consume reader)) := by
  obtain ⟨later, found, after, stored, drained⟩ :=
    trace.prefix_drains (limit := row + 1) registered (by omega)
  let crossed (offset : Nat) :=
    ∃ cursor, (snapshot (clock + offset)).readers reader = some cursor ∧ row < cursor.next
  have finite : ∃ offset, crossed offset := by
    refine ⟨later - clock, found, ?_, by omega⟩
    simpa [Nat.add_sub_of_le after] using stored
  have firstCrossed := Nat.find_spec finite
  cases phase : Nat.find finite with
  | zero =>
    rw [phase] at firstCrossed
    obtain ⟨new, post, already⟩ := firstCrossed
    change (snapshot clock).readers reader = some new at post
    have equal := Option.some.inj (post.symm.trans registered)
    subst new
    omega
  | succ offset =>
    have priorNot : ¬ crossed offset := by
      intro occurred
      have earlier := Nat.find_min' finite occurred
      omega
    obtain ⟨prior, available, _⟩ := trace.retains_registered (budget := offset) registered
    have before : prior.next ≤ row := by
      by_contra! beyond
      exact priorNot ⟨prior, available, beyond⟩
    obtain ⟨next, updated, advanced, stable⟩ := trace.cursorStep (clock + offset) prior available
    rw [phase] at firstCrossed
    obtain ⟨new, post, passed⟩ := firstCrossed
    have equal : next = new := Option.some.inj (updated.symm.trans post)
    subst new
    have due : offered (clock + offset) = some (some (producer, .consume reader)) := by
      by_contra notConsumed
      have unchanged := stable notConsumed
      omega
    have increment := advanced due
    exact ⟨clock + offset, prior, Nat.le_add_right _ _, available, by omega, due⟩

/-- Stable readers never consume the same retained row index twice. -/
theorem ReaderTrace.unique_consumption {first second row : Nat} {a b : Cursor}
    (readA : (snapshot first).readers reader = some a) (aRow : a.next = row)
    (consumedA : offered first = some (some (producer, .consume reader)))
    (readB : (snapshot second).readers reader = some b) (bRow : b.next = row)
    (consumedB : offered second = some (some (producer, .consume reader))) : first = second := by
  have noEarlier {i j : Nat} {before after : Cursor}
      (early : i < j) (atFirst : (snapshot i).readers reader = some before)
      (consumed : offered i = some (some (producer, .consume reader)))
      (atLater : (snapshot j).readers reader = some after) (same : before.next = after.next) : False := by
    obtain ⟨next, updated, advanced, _⟩ := trace.cursorStep i before atFirst
    have plusOne := advanced consumed
    obtain ⟨last, present, monotone⟩ := trace.retains_registered (budget := j - (i + 1)) updated
    rw [Nat.add_sub_of_le early] at present
    have equal := Option.some.inj (present.symm.trans atLater)
    subst last
    omega
  rcases Nat.lt_trichotomy first second with early | same | late
  · exact (noEarlier early readA consumedA readB (aRow.trans bRow.symm)).elim
  · exact same
  · exact (noEarlier late readB consumedB readA (bRow.trans aRow.symm)).elim

end RwLog.Runtime.DeliveryInvariant
