import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-! Invariants for the observable FIFO and for reader and join frontiers.
These relations specify consumed work and its successors. -/

namespace RwLog.Runtime.SchedulerInvariant

/-- One successful pop offers the old head and adds all new work behind the
old suffix. A failure or suspension is outside this successful transition. -/
def FifoStep {Task : Type} (before : List Task) (offered : Task) (after : List Task) : Prop :=
  ∃ waiting added, before = offered :: waiting ∧ after = waiting ++ added

/-- While work exists, continued service reads the FIFO front. -/
def Continues {Task : Type} (waiting : Nat → List Task) (observed : Nat → Option Task) : Prop :=
  ∀ tick first rest, waiting tick = first :: rest →
    observed tick = some first ∧ FifoStep (waiting tick) first (waiting (tick + 1))

/-- New work does not postpone a queued obligation. The bound counts actual
successful dispatch opportunities and makes no claim across a resource stop. -/
theorem services_position {Task : Type} {waiting : Nat → List Task} {observed : Nat → Option Task}
    (continues : Continues waiting observed) (start offset : Nat) {task : Task}
    (pending : (waiting start)[offset]? = some task) : observed (start + offset) = some task := by
  induction offset generalizing start with
  | zero =>
    cases current : waiting start with
    | nil => simp [current] at pending
    | cons first rest =>
      have h := (continues start first rest current).1
      have same : first = task := by simpa [current] using pending
      simpa [same] using h
  | succ offset ih =>
    cases current : waiting start with
    | nil => simp [current] at pending
    | cons first rest =>
      obtain ⟨_, withoutHead, added, before, after⟩ := continues start first rest current
      have equal : withoutHead = rest := (List.cons.inj (before.symm.trans current)).2
      subst withoutHead
      have old : rest[offset]? = some task := by simpa [current] using pending
      have inRest : offset < rest.length := (List.getElem?_eq_some_iff.mp old).1
      have preserved : (waiting (start + 1))[offset]? = some task := by
        rw [after, List.getElem?_append_left inRest]
        exact old
      simpa [Nat.add_assoc, Nat.add_comm offset 1] using ih (start + 1) preserved

/-- An unread prefix is either scheduled directly or reachable by a pending
wake for this reader. -/
def ReaderOwed (read published : Nat) (wakeup : Prop) : Prop :=
  read ≤ published ∧ (read < published → wakeup)

/-- A late reader starts with the currently published prefix. -/
theorem register_owed (published : Nat) (wakeup : Prop) (catchUp : 0 < published → wakeup) :
    ReaderOwed 0 published wakeup :=
  ⟨Nat.zero_le _, catchUp⟩

/-- Publishing a new row arms every existing reader that has yet to see it. -/
theorem append_owed {read published : Nat} {oldWake newWake : Prop}
    (before : ReaderOwed read published oldWake) (wake : newWake) :
    ReaderOwed read (published + 1) newWake :=
  ⟨Nat.le_trans before.1 (Nat.le_succ _), fun _ => wake⟩

/-- Dispatch can hand an outstanding wake to another queue entry without
dropping the read obligation. -/
theorem transfer_owed {read published : Nat} {oldWake newWake : Prop}
    (before : ReaderOwed read published oldWake) (transfer : oldWake → newWake) :
    ReaderOwed read published newWake :=
  ⟨before.1, fun unread => transfer (before.2 unread)⟩

/-- One consume dispatch advances exactly one row and schedules the suffix. -/
theorem consume_owed {read published : Nat} {wakeup : Prop} (ready : read < published)
    (suffix : read + 1 < published → wakeup) : ReaderOwed (read + 1) published wakeup :=
  ⟨ready, suffix⟩

/-- A completion check must cover both directly queued reads and wakes that
can still schedule one. -/
theorem fully_read_of_no_wakeup {read published : Nat} {wakeup : Prop}
    (owed : ReaderOwed read published wakeup) (quiet : ¬ wakeup) : read = published :=
  Nat.le_antisymm owed.1 (Nat.le_of_not_gt (fun unread => quiet (owed.2 unread)))

abbrev Prefix := Nat × Nat

def Available (counts : Prefix) (left right : Nat) : Prop :=
  left < counts.1 ∧ right < counts.2

/-- A pair becomes visible when the later-arriving side is consumed. -/
def Enters (before after : Prefix) (left right : Nat) : Prop :=
  Available after left right ∧ ¬ Available before left right

theorem left_enters (lSeen rSeen left right : Nat) :
    Enters (lSeen, rSeen) (lSeen + 1, rSeen) left right ↔ left = lSeen ∧ right < rSeen := by
  unfold Enters Available
  simp only
  omega

theorem right_enters (lSeen rSeen left right : Nat) :
    Enters (lSeen, rSeen) (lSeen, rSeen + 1) left right ↔ left < lSeen ∧ right = rSeen := by
  unfold Enters Available
  simp only
  omega

theorem available_mono {before after : Prefix} {left right : Nat}
    (grows : before.1 ≤ after.1 ∧ before.2 ≤ after.2)
    (visible : Available before left right) : Available after left right :=
  ⟨Nat.lt_of_lt_of_le visible.1 grows.1, Nat.lt_of_lt_of_le visible.2 grows.2⟩

/-- Counting each cursor separately handles the case where both readers
subscribe to the same source table. A pair has exactly one owner event. -/
theorem unique_arrival (counts : Nat → Prefix) (fuel left right : Nat)
    (begins : counts 0 = (0, 0))
    (grows : ∀ i j, i ≤ j → (counts i).1 ≤ (counts j).1 ∧ (counts i).2 ≤ (counts j).2)
    (visible : Available (counts fuel) left right) :
    ∃ event, (event < fuel ∧ Enters (counts event) (counts (event + 1)) left right) ∧
      ∀ other < fuel, Enters (counts other) (counts (other + 1)) left right → other = event := by
  have existence : ∃ event < fuel, Enters (counts event) (counts (event + 1)) left right := by
    induction fuel with
    | zero => rw [begins, Available] at visible; omega
    | succ fuel ih =>
      classical
      by_cases already : Available (counts fuel) left right
      · obtain ⟨event, early, arrival⟩ := ih already
        exact ⟨event, Nat.lt_trans early (Nat.lt_succ_self _), arrival⟩
      · exact ⟨fuel, Nat.lt_succ_self _, visible, already⟩
  obtain ⟨event, inTime, arrival⟩ := existence
  refine ⟨event, ⟨inTime, arrival⟩, fun other _ alternative => ?_⟩
  rcases Nat.lt_trichotomy other event with earlier | same | later
  · exact False.elim (arrival.2 (available_mono (grows _ _ earlier) alternative.1))
  · exact same
  · exact False.elim (alternative.2 (available_mono (grows _ _ later) arrival.1))

/-- A join task stores the next unprocessed member of a frozen opposite
prefix. Advancing emits exactly the head and leaves the rest outstanding. -/
theorem resume_partition {next limit index : Nat} (openWindow : next < limit) :
    (next ≤ index ∧ index < limit) ↔ index = next ∨ (next + 1 ≤ index ∧ index < limit) := by
  omega

/-- Natural tickets are the executable queue's checked, contiguous IDs with
the machine-word representation erased. A successful pop advances the first
ticket, and any new tickets start at the previous allocation frontier. -/
theorem ticket_window {Task : Type} (waiting added : List Task) (offered : Task)
    (first next : Nat) (window : next = first + (offered :: waiting).length) :
    next + added.length = (first + 1) + (waiting ++ added).length := by
  simp only [List.length_cons, List.length_append] at window ⊢
  omega

theorem services_ticket {Task : Type} {waiting : Nat → List Task} {observed : Nat → Option Task}
    (continues : Continues waiting observed) (start first ticket : Nat) {task : Task}
    (present : (waiting start)[ticket - first]? = some task) :
    observed (start + (ticket - first)) = some task :=
  services_position continues start (ticket - first) present

/-- If each unread index eventually advances this reader's cursor, any fixed
published prefix is consumed after finitely many steps. This also applies
to resumed joins with a fixed opposite prefix. -/
theorem reaches_target (cursor : Nat → Nat) (start target : Nat)
    (advances : ∀ tick, cursor tick < target → ∃ later, tick ≤ later ∧ cursor tick < cursor later) :
    ∃ later, start ≤ later ∧ target ≤ cursor later := by
  have within (fuel tick : Nat) (bound : target ≤ cursor tick + fuel) :
      ∃ later, tick ≤ later ∧ target ≤ cursor later := by
    induction fuel generalizing tick with
    | zero => exact ⟨tick, Nat.le_refl _, by simpa using bound⟩
    | succ fuel ih =>
      by_cases arrived : target ≤ cursor tick
      · exact ⟨tick, Nat.le_refl _, arrived⟩
      · obtain ⟨next, waits, progressed⟩ := advances tick (Nat.lt_of_not_ge arrived)
        obtain ⟨later, after, reached⟩ := ih next (by omega)
        exact ⟨later, Nat.le_trans waits after, reached⟩
  exact within target start (by omega)

/-- One producer contributes one debt for every unpublished delivery to an
installed reader. The same subtraction counts a resumed join's suffix. -/
def debt (published : Nat) (readers : List Nat) : Nat :=
  (readers.map (fun read => published - read)).sum

theorem register_debt (published : Nat) (readers : List Nat) :
    debt published (readers ++ [0]) = debt published readers + published := by
  simp [debt, List.sum_append]

theorem publish_debt (published : Nat) (readers : List Nat)
    (valid : ∀ read ∈ readers, read ≤ published) :
    debt (published + 1) readers = debt published readers + readers.length := by
  induction readers with
  | nil => rfl
  | cons read readers ih =>
    have here := valid read List.mem_cons_self
    have tail := ih (fun later member => valid later (List.mem_cons_of_mem _ member))
    simp only [debt, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
    omega

theorem consume_debt (published read : Nat) (before after : List Nat) (ready : read < published) :
    debt published (before ++ read :: after) =
      1 + debt published (before ++ (read + 1) :: after) := by
  simp only [debt, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem all_read_of_debt_zero (published : Nat) (readers : List Nat)
    (valid : ∀ read ∈ readers, read ≤ published) (quiet : debt published readers = 0) :
    ∀ read ∈ readers, read = published := by
  induction readers with
  | nil => simp
  | cons first rest ih =>
    have firstBound := valid first List.mem_cons_self
    have tailBound : ∀ read ∈ rest, read ≤ published :=
      fun read member => valid read (List.mem_cons_of_mem _ member)
    have size : (published - first) + debt published rest = 0 := quiet
    have tailQuiet : debt published rest = 0 := by omega
    intro read member
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · exact ih tailBound tailQuiet read later

end RwLog.Runtime.SchedulerInvariant
