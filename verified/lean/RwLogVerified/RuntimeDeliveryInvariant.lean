import RwLogVerified.RuntimeDelivery
import RwLogVerified.RuntimeQueue
import RwLog.Runtime.DeliveryInvariant

/-! A view of the live delivery slots and relevant agenda tasks. The
projection discards non-delivery tasks and selects a stable producer ID. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda
open RwLog.Runtime.DeliveryInvariant

namespace RwLogVerified.RuntimeDeliveryInvariant

open RwLogVerified.RuntimeDelivery


abbrev QueueProjection := List (Option (Nat × Task))

def routed (source : Nat) (queue : QueueProjection) : Set Task :=
  {task | some (source, task) ∈ queue}

private def cursor {Route : Type} (reader : Reader Route) : Cursor :=
  ⟨reader.next.val, reader.queued⟩

def snapshot {Route : Type} (rows : Nat) (readers : List (Reader Route))
    (source : Nat) (queue : QueueProjection) : Snapshot where
  rows := rows
  count := readers.length
  readers i := readers[i]?.map cursor
  pending := routed source queue
  inBounds := by
    intro i _ stored
    by_contra beyond
    have missing : readers[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [missing] at stored

theorem routed_append_left (source : Nat) (before appended : QueueProjection) :
    routed source before ⊆ routed source (before ++ appended) :=
  fun _ membership => List.mem_append.mpr (Or.inl membership)

private theorem tail_contains {source : Nat} {task : Task} {work : QueueProjection}
    (present : some (source, task) ∈ work) (previous : QueueProjection) :
    task ∈ routed source (previous ++ work) :=
  List.mem_append.mpr (Or.inr present)

private theorem frame_after_pop (source : Nat) (popped : Task) (rest appended : QueueProjection) :
    ∀ {task}, task ∈ routed source (some (source, popped) :: rest) →
      task ≠ popped → task ∈ routed source (rest ++ appended) := by
  intro task present distinct
  rcases List.mem_cons.mp present with same | kept
  · exact (distinct (Prod.mk.inj (Option.some.inj same)).2).elim
  · exact routed_append_left source rest appended kept

/-- A successful extracted ticket insertion appends the projected task
once, preserving the relative order of all previously queued items. -/
theorem schedule_projection_spec {Storage Work : Type}
    (native : queue.Fifo Storage (queue.Ticketed Work))
    (view : Storage → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt native view)
    (project : Work → Option (Nat × Task))
    (storage : Storage) (allocated : U64) (work : Work) :
    queue.schedule native storage allocated work ⦃ out =>
      ((view out.2).map fun task => project task.work) =
        ((view storage).map fun task => project task.work) ++
          (if out.1.isSome then [project work] else []) ⦄ := by
  step with RuntimeQueue.schedule_spec native view law storage allocated work as ⟨out, exactQueue⟩
  obtain ⟨after, updated⟩ := out
  cases after with
  | none => simpa using congrArg (List.map fun task : queue.Ticketed Work => project task.work) exactQueue.2
  | some next =>
    simp only [Option.isSome_some, ite_true]
    rw [exactQueue.2, List.map_append]
    rfl

/-- Front dispatch exposes the exact routing tag and retains the suffix.
The work payload is the same queued Rust value. -/
theorem offer_projection_spec {Storage Work : Type}
    (native : queue.Fifo Storage (queue.Ticketed Work))
    (view : Storage → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt native view)
    (project : Work → Option (Nat × Task))
    (storage : Storage) (first allocated : U64) :
    queue.offer native storage first allocated ⦃ out =>
      ∀ work, out.1 = .Ready work →
        ((view storage).map fun task => project task.work) =
          project work :: ((view out.2.1).map fun task => project task.work) ⦄ := by
  step with RuntimeQueue.offer_spec native view law storage first allocated as ⟨out, record⟩
  obtain ⟨event, updated, next⟩ := out
  rename_i work ready
  change event = .Ready work at ready
  subst event
  obtain ⟨tailEq, ticket, wasFirst, sameWork, _, _, _⟩ := record
  cases before : view storage with
  | nil => simp [before] at wasFirst
  | cons head tail =>
    have same : head = ticket := by simpa [before] using wasFirst
    subst head
    have rest : view updated = tail := by simpa [before] using tailEq
    simp [rest, sameWork]

/-- Registering at the end preserves every older route and schedules the
entire old row prefix for the new cursor. -/
theorem registered_healthy {Route : Type} (source : Nat) (rows : Usize)
    (before after : Vec (Reader Route)) (queue : QueueProjection) (route : Route) (debt : Usize)
    (record : delivery.Registered)
    (native : RegisterAt before rows route debt (.Ok record, after))
    (healthy : Healthy (snapshot rows.val before.val source queue)) :
    Healthy (snapshot rows.val after.val source
      (queue ++ if record.queued then [some (source, .consume record.reader.val)] else [])) := by
  obtain ⟨newIndex, _, wakes, appended⟩ := native
  refine subscribe_healthy healthy ?_ ?_ ?_ ?_ ?_
  · rfl
  · change after.val[before.val.length]?.map cursor = some ⟨0, decide (0 < rows.val)⟩
    rw [appended, List.getElem?_append_right (Nat.le_refl _)]
    simp [cursor, wakes]
  · intro i other
    change after.val[i]?.map cursor = before.val[i]?.map cursor
    rw [appended]
    by_cases old : i < before.val.length
    · rw [List.getElem?_append_left old]
    · have past : before.val.length < i := by
        change i ≠ before.val.length at other
        omega
      rw [List.getElem?_append_right (by omega)]
      have absent : before.val[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have gone : ([⟨route, 0#usize, record.queued⟩] : List (Reader Route))[i - before.val.length]? = none :=
        List.getElem?_eq_none_iff.mpr (by simp; omega)
      simp [absent, gone]
  · exact routed_append_left _ _ _
  · intro unread
    change 0 < rows.val at unread
    have queued : record.queued = true := by simp [wakes, unread]
    apply tail_contains
    simp [queued, newIndex, snapshot]

/-- A new committed row expands the producer's retained prefix by one.
The wake retains the pre-publication reader count. -/
theorem published_healthy {Route Row : Type} (source : Nat) (readers : Vec (Reader Route))
    (before after : Vec Row) (leaf leafAfter : Option Usize) (row : Row) (debt : Outstanding)
    (queue : QueueProjection) (record : delivery.Committed) (index limit : Usize)
    (native : PublicationAt before leaf readers.len row debt (.Ok record, after, leafAfter))
    (published : record.publication = .Appended index limit)
    (healthy : Healthy (snapshot before.val.length readers.val source queue)) :
    Healthy (snapshot after.val.length readers.val source
      (queue ++ if 0 < limit.val then [some (source, .wake 0 limit.val)] else [])) := by
  obtain ⟨_, _, facts⟩ := native
  rw [published] at facts
  obtain ⟨_, _, exactLimit, _, appended, _⟩ := facts
  apply publish_healthy healthy
  · simp [snapshot, appended]
  · intro i
    rfl
  · exact routed_append_left _ _ _
  · intro nonempty
    change 0 < readers.val.length at nonempty
    apply tail_contains
    simpa [exactLimit, snapshot, Vec.len] using nonempty

private def followingWake (source : Nat) (limit : Usize) (successor : Option Usize) :
    QueueProjection :=
  successor.toList.map fun after => some (source, .wake after.val limit.val)

private def armedReader (source : Nat) (index : Usize) (armed : Bool) : QueueProjection :=
  if armed then [some (source, .consume index.val)] else []

/-- One wake services its first eligible reader and preserves every
other reader and every later wake in the agenda. -/
theorem woke_healthy {Route : Type} (source : Nat) (rows next limit : Usize)
    (before after : Vec (Reader Route)) (rest : QueueProjection)
    (record : delivery.Woken)
    (native : WakeAt before rows next limit (.Ok record, after))
    (healthy : Healthy (snapshot rows.val before.val source
      (some (source, .wake next.val limit.val) :: rest))) :
    Healthy (snapshot rows.val after.val source
      (rest ++ (armedReader source next record.armed ++ followingWake source limit record.successor))) := by
  obtain ⟨nextWithin, high, ⟨old, read, armed, changed⟩, continues⟩ := native
  have inBounds : next.val < before.val.length := by omega
  refine wake_healthy (next := next.val) (limit := limit.val) (old := cursor old)
    healthy ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · change before.val[next.val]?.map cursor = some (cursor old)
    simp [read]
  · change after.val[next.val]?.map cursor = _
    simp [changed, List.getElem?_set_self inBounds, cursor, snapshot]
    rfl
  · intro i different
    change after.val[i]?.map cursor = before.val[i]?.map cursor
    rw [changed, List.getElem?_set_ne different.symm]
  · exact frame_after_pop _ _ _ _
  · intro wasIdle unread
    change old.queued = false at wasIdle
    change old.next.val < rows.val at unread
    have fire : record.armed = true := by simpa [wasIdle, unread] using armed
    exact tail_contains (by simp [armedReader, fire]) rest
  · intro suffix
    cases planned : record.successor with
    | none =>
      rw [planned] at continues
      exact False.elim (Nat.not_le_of_gt suffix continues)
    | some later =>
      rw [planned] at continues
      exact tail_contains (by simp [followingWake, continues.1]) rest

/-- A successful consumer preserves the route, removes its next
delivery obligation, and keeps a pending task for an unread suffix. -/
theorem consumed_healthy {Route : Type} (source : Nat) (rows index debt : Usize)
    (before after : Vec (Reader Route)) (rest newWork : QueueProjection)
    (record : delivery.Consumed)
    (native : ConsumeAt before rows index debt (.Ok record, after))
    (healthy : Healthy (snapshot rows.val before.val source
      (some (source, .consume index.val) :: rest))) :
    Healthy (snapshot rows.val after.val source
      (rest ++ (newWork ++ armedReader source index record.position.more))) := by
  obtain ⟨_, old, read, _, remaining, _, advanced, more, changed⟩ := native
  have inBounds := (List.getElem?_eq_some_iff.mp read).1
  refine consume_healthy (reader := index.val) (old := cursor old)
    healthy ?_ remaining ?_ ?_ ?_ ?_
  · rfl
  · change after.val[index.val]?.map cursor = _
    have continuesExactly : record.position.more = decide (old.next.val + 1 < rows.val) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using more)
    simp [changed, List.getElem?_set_self inBounds, cursor, advanced, continuesExactly, snapshot]
    rfl
  · intro i other
    change after.val[i]?.map cursor = before.val[i]?.map cursor
    rw [changed, List.getElem?_set_ne other.symm]
  · exact frame_after_pop _ _ _ _
  · intro suffix
    exact tail_contains (by simp [armedReader, more.mpr suffix]) rest

/-- If a producer has no relevant agenda tasks, its stored prefix has
been read in full and none of its readers remain armed. -/
theorem drained_reader {Route : Type} (source rows index : Nat)
    (readers : List (Reader Route)) (queue : QueueProjection) (old : Reader Route)
    (healthy : Healthy (snapshot rows readers source queue))
    (quiet : routed source queue = ∅) (located : readers[index]? = some old) :
    old.next.val = rows ∧ old.queued = false := by
  have stored : (snapshot rows readers source queue).readers index = some (cursor old) := by
    change readers[index]?.map cursor = some (cursor old)
    simp [located]
  have final := quiet_fully_read healthy quiet stored
  refine ⟨final, Bool.eq_false_iff.mpr ?_⟩
  intro armed
  have pending := (healthy index (cursor old) stored).2.1 armed
  change Task.consume index ∈ routed source queue at pending
  rw [quiet] at pending
  exact pending

/-- On the native completion branch every installed reader has consumed
its whole retained prefix and has no pending consumer flag. -/
theorem completed_readers_spec {Route : Type} (source rows : Nat)
    (readers : List (Reader Route)) (pending : QueueProjection) (work : Outstanding) (failed : Bool)
    (first next : U64) (healthy : Healthy (snapshot rows readers source pending)) :
    checked_lifecycle (!pending.isEmpty) work failed first next ⦃ status =>
      status = .Complete → ∀ (index : Nat) (old : Reader Route), readers[index]? = some old →
        old.next.val = rows ∧ old.queued = false ⦄ := by
  apply WP.spec_mono (RuntimeAgenda.checked_lifecycle_spec (!pending.isEmpty) work failed first next)
  intro status classified completed index old located
  have emptyFlag := ((classified.1).mp completed).2.1
  have quiet : routed source pending = ∅ := by
    cases pending with
    | nil => simp [routed]
    | cons _ _ => simp at emptyFlag
  exact drained_reader source rows index readers pending old healthy quiet located

/-- The delivery component of the outstanding-work counter represents
the sum of unread prefix lengths across all of a producer's readers. -/
def owed {Route : Type} (rows : Nat) (readers : List (Reader Route)) : Nat :=
  RwLog.Runtime.SchedulerInvariant.debt rows (readers.map fun reader => reader.next.val)

@[simp] private theorem owed_nil {Route : Type} (rows : Nat) :
    owed rows ([] : List (Reader Route)) = 0 := rfl

@[simp] private theorem owed_cons {Route : Type} (rows : Nat) (reader : Reader Route)
    (readers : List (Reader Route)) :
    owed rows (reader :: readers) = rows - reader.next.val + owed rows readers := rfl

private theorem owed_at_publication {Route : Type} (rows : Nat) (readers : List (Reader Route))
    (bounds : ∀ reader ∈ readers, reader.next.val ≤ rows) :
    owed (rows + 1) readers = owed rows readers + readers.length := by
  have available (next : Nat) (present : next ∈ readers.map (fun reader => reader.next.val)) :
      next ≤ rows := by
    rcases List.mem_map.mp present with ⟨reader, member, rfl⟩
    exact bounds reader member
  simpa only [owed, List.length_map] using
    (RwLog.Runtime.SchedulerInvariant.publish_debt rows (readers.map fun reader => reader.next.val) available)

private theorem owed_at_update {Route : Type} (rows : Nat) (readers : List (Reader Route))
    (index : Nat) (old new : Reader Route) (read : readers[index]? = some old) :
    owed rows (readers.set index new) + (rows - old.next.val) =
      owed rows readers + (rows - new.next.val) := by
  induction readers generalizing index with
  | nil => simp at read
  | cons head tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst head
      simp only [List.set_cons_zero, owed_cons]
      omega
    | succ i =>
      have tailRead : tail[i]? = some old := by simpa using read
      have modeled := ih i tailRead
      simp only [List.set_cons_succ, owed_cons]
      omega

theorem registration_debt {Route : Type} (before after : Vec (Reader Route))
    (rows : Usize) (route : Route) (debt : Usize) (record : delivery.Registered) (other : Nat)
    (native : RegisterAt before rows route debt (.Ok record, after))
    (exactBefore : debt.val = owed rows.val before.val + other) :
    record.debt.val = owed rows.val after.val + other := by
  obtain ⟨_, count, _, appended⟩ := native
  change after.val = before.val ++ [⟨route, 0#usize, record.queued⟩] at appended
  rw [count, exactBefore, appended]
  simp only [owed, List.map_append, List.map_singleton]
  change RwLog.Runtime.SchedulerInvariant.debt rows.val _ + other + rows.val =
    RwLog.Runtime.SchedulerInvariant.debt rows.val ((before.val.map fun reader => reader.next.val) ++ [0]) + other
  rw [RwLog.Runtime.SchedulerInvariant.register_debt]
  omega

theorem publication_debt {Route Row : Type} (source : Nat) (readers : Vec (Reader Route))
    (before after : Vec Row) (leaf leafAfter : Option Usize) (row : Row) (debt : Outstanding)
    (queue : QueueProjection) (record : delivery.Committed) (index limit : Usize)
    (native : PublicationAt before leaf readers.len row debt (.Ok record, after, leafAfter))
    (published : record.publication = .Appended index limit)
    (healthy : Healthy (snapshot before.val.length readers.val source queue)) (other : Nat)
    (exactBefore : debt.deliveries.val = owed before.val.length readers.val + other) :
    record.updated.deliveries.val = owed after.val.length readers.val + other := by
  obtain ⟨_, _, facts⟩ := native
  rw [published] at facts
  obtain ⟨_, _, _, count, appended, _⟩ := facts
  have bounds : ∀ reader ∈ readers.val, reader.next.val ≤ before.val.length := by
    intro reader member
    obtain ⟨whereAt, within, read⟩ := List.getElem_of_mem member
    have stored : (snapshot before.val.length readers.val source queue).readers whereAt = some (cursor reader) := by
      change readers.val[whereAt]?.map cursor = some (cursor reader)
      rw [List.getElem?_eq_some_iff.mpr ⟨within, read⟩]
      rfl
    exact (healthy whereAt (cursor reader) stored).1
  change after.val = before.val ++ [row] at appended
  have length : after.val.length = before.val.length + 1 := by simp [appended]
  simp only [count, exactBefore, length, owed_at_publication _ _ bounds]
  change owed before.val.length readers.val + other + readers.val.length =
    owed before.val.length readers.val + readers.val.length + other
  omega

theorem wake_debt {Route : Type} (before after : Vec (Reader Route))
    (rows next limit : Usize) (record : delivery.Woken)
    (native : WakeAt before rows next limit (.Ok record, after)) :
    owed rows.val after.val = owed rows.val before.val := by
  obtain ⟨_, _, ⟨old, stored, _, changed⟩, _⟩ := native
  have debt := owed_at_update rows.val before.val next.val old
    { old with queued := old.queued || decide (old.next.val < rows.val) } stored
  change owed rows.val (before.val.set next.val _) + (rows.val - old.next.val) =
    owed rows.val before.val + (rows.val - old.next.val) at debt
  rw [changed]
  omega

theorem consume_debt {Route : Type} (before after : Vec (Reader Route))
    (rows index debt : Usize) (record : delivery.Consumed) (other : Nat)
    (native : ConsumeAt before rows index debt (.Ok record, after))
    (exactBefore : debt.val = owed rows.val before.val + other) :
    record.debt.val = owed rows.val after.val + other := by
  obtain ⟨paid, old, stored, _, unread, _, advanced, _, changed⟩ := native
  have fitted := owed_at_update rows.val before.val index.val old
    { old with
      next := record.position.next
      queued := record.position.more } stored
  change after.val = _ at changed
  rw [changed]
  change owed rows.val (before.val.set index.val _) + (rows.val - old.next.val) =
    owed rows.val before.val + (rows.val - record.position.next.val) at fitted
  omega

/-- A pop on a different producer removes no delivery coverage from
this producer. The rest and all appended tasks remain available. -/
theorem other_producer_healthy {Route : Type} (source actor rows : Nat)
    (readers : List (Reader Route)) (task : Task) (rest appended : QueueProjection)
    (different : source ≠ actor)
    (healthy : Healthy (snapshot rows readers source (some (actor, task) :: rest))) :
    Healthy (snapshot rows readers source (rest ++ appended)) := by
  have frame : routed source (some (actor, task) :: rest) ⊆ routed source (rest ++ appended) := by
    intro pending present
    rcases List.mem_cons.mp present with claim | kept
    · exact (different (Prod.mk.inj (Option.some.inj claim)).1).elim
    · exact routed_append_left source rest appended kept
  intro i reader stored
  obtain ⟨bounded, queued, wait⟩ := healthy i reader stored
  refine ⟨bounded, fun armed => frame (queued armed), fun owed => ?_⟩
  rcases wait owed with armed | ⟨next, limit, waking, first, beyond⟩
  · exact Or.inl armed
  · exact Or.inr ⟨next, limit, frame waking, first, beyond⟩

theorem duplicate_debt {Row : Type} (before after : Vec Row) (leaf leafAfter : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding) (record : delivery.Committed)
    (native : PublicationAt before leaf readers row debt (.Ok record, after, leafAfter))
    (reused : record.publication = .Duplicate) :
    record.updated.deliveries = debt.deliveries ∧ after.val = before.val ∧ leafAfter = leaf := by
  obtain ⟨_, _, facts⟩ := native
  rw [reused] at facts
  exact facts.2

/-- Recover the immutable input row and unchanged route selected by the
actual consume transition. The engine's payload access follows this index. -/
theorem consumed_payload {Route Row : Type} (before after : Vec (Reader Route))
    (rows : Vec Row) (index debt : Usize) (record : delivery.Consumed)
    (native : ConsumeAt before rows.len index debt (.Ok record, after)) :
    ∃ payload route,
      rows.val[record.position.row.val]? = some payload ∧
      before.val[index.val]?.map delivery.Reader.route = some route ∧
      after.val[index.val]?.map delivery.Reader.route = some route := by
  obtain ⟨_, old, stored, _, unread, exactRow, _, _, changed⟩ := native
  have rowInBounds : record.position.row.val < rows.val.length := by
    rw [exactRow]
    exact unread
  have readerInBounds := (List.getElem?_eq_some_iff.mp stored).1
  refine ⟨rows.val[record.position.row.val], old.route, ?_, ?_, ?_⟩
  · exact List.getElem?_eq_some_iff.mpr ⟨rowInBounds, rfl⟩
  · simp [stored]
  · simp [changed, List.getElem?_set_self readerInBounds]

/-- Extracted reader registration preserves coverage and accounts for
the entire prefix the new cursor must read. -/
theorem register_preserves_delivery_spec {Route : Type} (source : Nat) (rows debt : Usize)
    (before : Vec (Reader Route)) (queue : QueueProjection) (route : Route) (other : Nat)
    (healthy : Healthy (snapshot rows.val before.val source queue))
    (exactBefore : debt.val = owed rows.val before.val + other) :
    delivery.register before rows route debt ⦃ out =>
      match out.1 with
      | .Err _ => out.2.val = before.val
      | .Ok record =>
        record.debt.val = owed rows.val out.2.val + other ∧
        Healthy (snapshot rows.val out.2.val source
          (queue ++ if record.queued then [some (source, .consume record.reader.val)] else [])) ⦄ := by
  step with register_spec before rows route debt as ⟨out, checked⟩
  rcases out with ⟨outcome, updated⟩
  cases outcome with
  | Err error => exact checked.2.1
  | Ok record =>
    exact ⟨registration_debt before updated rows route debt record other checked exactBefore,
      registered_healthy source rows before updated queue route debt record checked healthy⟩

/-- Extracted wake advances coverage of the existing reader prefix.
It does not add or discharge delivery debt. -/
theorem wake_preserves_delivery_spec {Route : Type} (source : Nat) (rows next limit : Usize)
    (before : Vec (Reader Route)) (rest : QueueProjection)
    (healthy : Healthy (snapshot rows.val before.val source
      (some (source, .wake next.val limit.val) :: rest))) :
    delivery.wake_reader before rows next limit ⦃ out =>
      match out.1 with
      | .Err _ => out.2.val = before.val
      | .Ok record =>
        owed rows.val out.2.val = owed rows.val before.val ∧
        Healthy (snapshot rows.val out.2.val source
          (rest ++ (armedReader source next record.armed ++ followingWake source limit record.successor))) ⦄ := by
  step with wake_reader_spec before rows next limit as ⟨out, checked⟩
  rcases out with ⟨outcome, updated⟩
  cases outcome with
  | Err error => exact checked.2.1
  | Ok record =>
    exact ⟨wake_debt before updated rows next limit record checked,
      woke_healthy source rows next limit before updated rest record checked healthy⟩

/-- The extracted consume step supplies both the queue-coverage
invariant and the new value of the actual delivery counter. -/
theorem consume_preserves_delivery_spec {Route : Type} (source : Nat) (rows index debt : Usize)
    (before : Vec (Reader Route)) (rest newWork : QueueProjection) (other : Nat)
    (healthy : Healthy (snapshot rows.val before.val source
      (some (source, .consume index.val) :: rest)))
    (exactBefore : debt.val = owed rows.val before.val + other) :
    delivery.consume_reader before rows index debt ⦃ out =>
      match out.1 with
      | .Err _ => out.2.val = before.val
      | .Ok record =>
        record.debt.val = owed rows.val out.2.val + other ∧
        Healthy (snapshot rows.val out.2.val source
          (rest ++ (newWork ++ armedReader source index record.position.more))) ⦄ := by
  step with consume_reader_spec before rows index debt as ⟨out, checked⟩
  rcases out with ⟨outcome, updated⟩
  cases outcome with
  | Err error => exact checked.2
  | Ok record =>
    exact ⟨consume_debt before updated rows index debt record other checked exactBefore,
      consumed_healthy source rows index debt before updated rest newWork record checked healthy⟩

/-- The extracted commit supplies the producer's new unread-prefix sum
and the wake that preserves coverage. A duplicate has no delivery effect. -/
theorem publication_preserves_delivery_spec {Route Row : Type} (source : Nat)
    (readers : Vec (Reader Route)) (before : Vec Row) (leaf : Option Usize) (row : Row)
    (debt : Outstanding) (queue : QueueProjection) (other : Nat)
    (healthy : Healthy (snapshot before.val.length readers.val source queue))
    (exactBefore : debt.deliveries.val = owed before.val.length readers.val + other) :
    delivery.commit_publication before leaf readers.len row debt ⦃ out =>
      match out.1 with
      | .Err _ => out.2.1.val = before.val ∧ out.2.2 = leaf
      | .Ok record =>
        record.updated.deliveries.val = owed out.2.1.val.length readers.val + other ∧
        Healthy (snapshot out.2.1.val.length readers.val source
          (queue ++ (match record.publication with
                    | .Duplicate => []
                    | .Appended _ limit => if 0 < limit.val then [some (source, .wake 0 limit.val)] else []))) ⦄ := by
  step with commit_publication_spec before leaf readers.len row debt as ⟨out, checked⟩
  rcases out with ⟨outcome, updated, selected⟩
  cases outcome with
  | Err error => exact ⟨checked.1, checked.2.1⟩
  | Ok record =>
    cases published : record.publication with
    | Duplicate =>
      obtain ⟨sameDebt, sameRows, _⟩ :=
        duplicate_debt before updated leaf selected readers.len row debt record checked published
      refine ⟨by rw [sameDebt, sameRows]; exact exactBefore, ?_⟩
      simpa only [published, List.append_nil, sameRows] using healthy
    | Appended index limit =>
      refine ⟨publication_debt source readers before updated leaf selected row debt queue record
        index limit checked published healthy other exactBefore, ?_⟩
      simpa only [published] using
        (published_healthy source readers before updated leaf selected row debt queue record
          index limit checked published healthy)

structure WakeWorkAt {Work : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → Option (Nat × Task)) : Prop where
  consume : ∀ source reader, construct.consume source reader ⦃ work =>
    project work = some (source.val, .consume reader.val) ⦄
  wake : ∀ source next limit, construct.wake source next limit ⦃ work =>
    project work = some (source.val, .wake next.val limit.val) ⦄

def RegistrationServiceAt {Route Work Queue : Type} (before : Vec (Reader Route)) (retained source : Usize)
    (route : Route) (debt : Usize) (view : Queue → List (queue.Ticketed Work))
    (project : Work → Option (Nat × Task)) (pending : Queue) (ticket : U64)
    (out : Fallible delivery.Registered delivery.DeliveryError × Vec (Reader Route) × Usize × Queue × U64) : Prop :=
  match out.1 with
  | .Err _ => out.2.1.val = before.val ∧ out.2.2.1 = debt ∧
      view out.2.2.2.1 = view pending ∧ out.2.2.2.2 = ticket
  | .Ok record =>
    RegisterAt before retained route debt (.Ok record, out.2.1) ∧ out.2.2.1 = record.debt ∧
    (view out.2.2.2.1).map (fun entry => project entry.work) =
      (view pending).map (fun entry => project entry.work) ++
        if record.queued then [some (source.val, .consume record.reader.val)] else []

/-- The complete physical queue footprint of a registration. A refusal
and an idle reader leave the agenda and allocation frontier unchanged. -/
def RegistrationAgendaAt {Work Queue : Type} (view : Queue → List (queue.Ticketed Work))
    (project : Work → Option (Nat × Task)) (source : Usize) (pending : Queue) (ticket : U64)
    (result : Fallible delivery.Registered delivery.DeliveryError) (after : Queue) (next : U64) : Prop :=
  match result with
  | .Err _ => view after = view pending ∧ next = ticket
  | .Ok record =>
    if record.queued then
      ∃ work, project work = some (source.val, .consume record.reader.val) ∧
        view after = view pending ++ [⟨ticket, work⟩] ∧ next.val = ticket.val + 1
    else view after = view pending ∧ next = ticket

/-- Native registration retains the source prefix and schedules exactly
one catch-up task whenever that prefix contains any rows. -/
theorem register_active_with_agenda_spec {Route Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → Option (Nat × Task)) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (readers : Vec (Reader Route)) (retained source : Usize) (route : Route) (debt : Usize)
    (pending : Queue) (ticket : U64) :
    delivery.register_active construct queueLaw readers retained source route debt pending ticket ⦃ out =>
      RegistrationServiceAt readers retained source route debt view project pending ticket out ∧
      RegistrationAgendaAt view project source pending ticket out.1 out.2.2.2.1 out.2.2.2.2 ⦄ := by
  have test : delivery.blocks_registration retained ticket ⦃ blocked =>
      blocked = true ↔ ticket = core.num.U64.MAX ∧ 0 < retained.val ⦄ := by
    unfold delivery.blocks_registration
    split
    · rename_i exhausted
      by_cases hasRows : 0#usize < retained
      · have positive : 0 < retained.val := by scalar_tac
        simp [WP.spec_ok, exhausted, hasRows, positive]
      · have empty : retained.val = 0 := by scalar_tac
        simp [WP.spec_ok, exhausted, hasRows, empty]
    · rename_i room
      simp [WP.spec_ok, room]
  unfold delivery.register_active
  step with test as ⟨blocked, decision⟩
  cases blocked
  case true => simp [RegistrationServiceAt, RegistrationAgendaAt, WP.spec_ok]
  simp only [Bool.false_eq_true, ite_false]
  step with register_spec readers retained route debt as ⟨outcome, installed, native⟩
  cases outcome with
  | Err _ =>
    have same : installed.val = readers.val := native.2.1
    simp [core.result.Result.Insts.CoreOpsTry.branch, same,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, RegistrationServiceAt, RegistrationAgendaAt, WP.spec_ok]
  | Ok record =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    · rename_i armed
      step with constructs.consume source record.reader as ⟨consume, tag⟩
      step with RuntimeQueue.schedule_spec queueLaw view law pending ticket consume as ⟨issued, queued, scheduled⟩
      cases issued with
      | none =>
        have exhausted : U64.max < ticket.val + 1 := scheduled.1
        have maxValue : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; decide
        have atMax : ticket.val = U64.max := by
          have bound := U64.max_eq ▸ U64.le_max ticket
          omega
        have exactTicket := UScalar.val_eq_imp _ _ (atMax.trans maxValue.symm)
        have hasRows : 0 < retained.val := by simpa [native.2.2.1] using armed
        exact False.elim (Bool.noConfusion (decision.mpr ⟨exactTicket, hasRows⟩))
      | some after =>
        have appended : view queued = view pending ++ [⟨ticket, consume⟩] := scheduled.2
        simp only [core.option.Option.ok_or, Std.bind_ok, WP.spec_ok]
        exact ⟨⟨native, rfl, by simp [armed, tag, appended]⟩, by
          simp only [RegistrationAgendaAt, armed, ite_true]
          exact ⟨consume, tag, appended, scheduled.1⟩⟩
    · rename_i idle
      simp [RegistrationServiceAt, RegistrationAgendaAt, WP.spec_ok, idle, native]

/-- Native registration retains the source prefix and schedules exactly
one catch-up task whenever that prefix contains any rows. -/
theorem register_active_spec {Route Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → Option (Nat × Task)) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (readers : Vec (Reader Route)) (retained source : Usize) (route : Route) (debt : Usize)
    (pending : Queue) (ticket : U64) :
    delivery.register_active construct queueLaw readers retained source route debt pending ticket ⦃ out =>
      RegistrationServiceAt readers retained source route debt view project pending ticket out ⦄ :=
  WP.spec_mono
    (register_active_with_agenda_spec construct project constructs queueLaw view law readers retained source route debt pending ticket)
    (fun _ receipt => receipt.1)

end RwLogVerified.RuntimeDeliveryInvariant
