import RwLogVerified.RuntimeJoinIndex
import RwLogVerified.RuntimeProducer
import RwLog.Runtime.SchedulerInvariant

/-! An admitted conjunction cursor submits its frozen pairs through the
same FIFO that services the answer kernels. -/

namespace RwLogVerified.RuntimeJoinService

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog.Runtime.SchedulerInvariant
open RuntimeJoinCursor (Cursor StepAt remaining)
open RuntimeJoinIndex (AdmissionAt Eligible PairAt)

abbrev RowAddress := Usize × Usize

structure JoinOrigin where
  target : Usize
  arrivalSource : Usize
  oppositeSource : Usize
  arrival : Usize
  arrivedLeft : Bool
  oppositeLimit : Usize

def JoinOrigin.rows (origin : JoinOrigin) (opposite : Usize) : RowAddress × RowAddress :=
  let incoming := (origin.arrivalSource, origin.arrival)
  let previous := (origin.oppositeSource, opposite)
  if origin.arrivedLeft then (incoming, previous) else (previous, incoming)

/-- Both operands come from the retained rows at the moment the join
handler submits the matching answer job. -/
def SubmittedAt {Row Work : Type} (origin : JoinOrigin) (pending : Nat → List Work)
    (readRow : Nat → RowAddress → Option Row) (kernel : Work → Usize → Row → Row → Prop)
    (tick : Nat) (opposite : Usize) : Prop :=
  ∃ lhs rhs work,
    readRow tick (origin.rows opposite).1 = some lhs ∧ readRow tick (origin.rows opposite).2 = some rhs ∧
      kernel work origin.target lhs rhs ∧ work ∈ pending (tick + 1)

/-- The offered native cursor submits the selected pair and retains any
unpaid portion of the same captured prefix. -/
def CursorServiceAt {Row Work : Type} (origin : JoinOrigin) (sameRows openRows : Slice Usize)
    (pending : Nat → List Work) (ticket : Work → Option (JoinOrigin × Cursor × Usize))
    (readRow : Nat → RowAddress → Option Row) (kernel : Work → Usize → Row → Row → Prop)
    (tick : Nat) (cursor : Cursor) (amount : Usize) : Prop :=
  ∃ opposite next left,
      candidates.step cursor sameRows openRows = .ok (.Row opposite next) ∧
      opposite.val < origin.oppositeLimit.val ∧ left.val + 1 = amount.val ∧
      SubmittedAt origin pending readRow kernel tick opposite ∧
      (0 < left.val → ∃ successor ∈ pending (tick + 1), ticket successor = some (origin, next, left))

/-- The decoder retains the native target, the corresponding sources and
arrival, the opposite bound, and the unpaid cursor. Successful service
submits the selected pair and requeues that origin if debt remains. -/
structure JoinRun {Row Work : Type} (origin : JoinOrigin)
    (initialSame initialOpen : List Usize) (capturedAt : Nat) (sameAt openAt : Nat → Slice Usize)
    (pending : Nat → List Work) (offered : Nat → Option Work)
    (ticket : Work → Option (JoinOrigin × Cursor × Usize))
    (readRow : Nat → RowAddress → Option Row) (kernel : Work → Usize → Row → Row → Prop) : Prop where
  fifo : Continues pending offered
  buckets : ∀ tick, capturedAt ≤ tick → initialSame <+: (sameAt tick).val ∧ initialOpen <+: (openAt tick).val
  service : ∀ tick work cursor amount, capturedAt ≤ tick → offered tick = some work →
    ticket work = some (origin, cursor, amount) → 0 < amount.val →
    CursorServiceAt origin (sameAt tick) (openAt tick) pending ticket readRow kernel tick cursor amount

variable {Row Work : Type} {origin : JoinOrigin} {initialSame initialOpen : List Usize}
variable {capturedAt : Nat}
variable {sameAt openAt : Nat → Slice Usize} {pending : Nat → List Work} {offered : Nat → Option Work}
variable {ticket : Work → Option (JoinOrigin × Cursor × Usize)}
variable {readRow : Nat → RowAddress → Option Row} {kernel : Work → Usize → Row → Row → Prop}

private theorem candidate_is_submitted_with
    {startsBefore servesBefore : Nat → Prop}
    (keepsBound : ∀ tick, servesBefore tick → startsBefore (tick + 1))
    (seeks : ∀ start work cursor amount, startsBefore start → work ∈ pending start →
      ticket work = some (origin, cursor, amount) →
      ∃ tick, start ≤ tick ∧ servesBefore tick ∧ offered tick = some work)
    (buckets : ∀ tick, capturedAt ≤ tick → servesBefore tick →
      initialSame <+: (sameAt tick).val ∧ initialOpen <+: (openAt tick).val)
    (service : ∀ tick work cursor amount, capturedAt ≤ tick → servesBefore tick → offered tick = some work →
      ticket work = some (origin, cursor, amount) → 0 < amount.val →
      CursorServiceAt origin (sameAt tick) (openAt tick) pending ticket readRow kernel tick cursor amount)
    {start wanted : Nat} {work : Work} {cursor : Cursor} {amount : Usize}
    (inBounds : startsBefore start) (captured : capturedAt ≤ start) (queued : work ∈ pending start)
    (decoded : ticket work = some (origin, cursor, amount))
    (valid : RuntimeJoinCursor.valid initialSame initialOpen cursor)
    (counted : amount.val = (remaining initialSame initialOpen cursor).length)
    (included : wanted ∈ remaining initialSame initialOpen cursor) :
    ∃ tick served before after leftover opposite,
      start ≤ tick ∧ servesBefore tick ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
      candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
      opposite.val = wanted ∧ opposite.val < origin.oppositeLimit.val ∧
      SubmittedAt origin pending readRow kernel tick opposite := by
  have delivers (fuel : Nat) : ∀ (start : Nat) (work : Work) (cursor : Cursor) (amount : Usize),
      (remaining initialSame initialOpen cursor).length = fuel → startsBefore start → capturedAt ≤ start →
      work ∈ pending start → ticket work = some (origin, cursor, amount) →
      RuntimeJoinCursor.valid initialSame initialOpen cursor →
      amount.val = fuel → wanted ∈ remaining initialSame initialOpen cursor →
      ∃ tick served before after leftover opposite,
        start ≤ tick ∧ servesBefore tick ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
        candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
        opposite.val = wanted ∧ opposite.val < origin.oppositeLimit.val ∧
        SubmittedAt origin pending readRow kernel tick opposite := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start work cursor amount exactLength inBounds sinceCapture queued decoded safe exactAmount included
      obtain ⟨tick, later, beforeSeal, served⟩ := seeks start work cursor amount inBounds queued decoded
      have active : 0 < amount.val := by
        have positive := List.length_pos_of_mem included
        omega
      have afterCapture : capturedAt ≤ tick := by omega
      obtain ⟨opposite, next, left, ran, within, paid, submitted, requeue⟩ :=
        service tick work cursor amount afterCapture beforeSeal served decoded active
      obtain ⟨⟨extraSame, sameGrows⟩, ⟨extraOpen, openGrows⟩⟩ := buckets tick afterCapture beforeSeal
      have physical := RuntimeJoinCursor.step_after_append_spec cursor (sameAt tick) (openAt tick)
        initialSame initialOpen extraSame extraOpen sameGrows.symm openGrows.symm safe
      rw [ran] at physical
      have step : StepAt initialSame initialOpen cursor (.Row opposite next) := (WP.spec_ok _).mp physical
      obtain ⟨nextSafe, _, partition⟩ := step
      rcases List.mem_cons.mp (partition.mem_iff.mp included) with picked | still
      · exact ⟨tick, work, cursor, next, amount, opposite, later, beforeSeal, served, decoded, ran, picked.symm, within, submitted⟩
      · have tally := partition.length_eq
        simp only [List.length_cons] at tally
        have less : (remaining initialSame initialOpen next).length < fuel := by omega
        have positive := List.length_pos_of_mem still
        obtain ⟨nextWork, waiting, decodedNext⟩ := requeue (by omega)
        obtain ⟨when, dispatched, before, after, debt, selected, since, inRun, offer, receipt, executed, exactRow, bound, submitted⟩ :=
          smaller _ less (tick + 1) nextWork next left rfl (keepsBound tick beforeSeal) (by omega) waiting decodedNext nextSafe (by omega) still
        exact ⟨when, dispatched, before, after, debt, selected, by omega, inRun, offer, receipt, executed, exactRow, bound, submitted⟩
  exact delivers _ start work cursor amount rfl inBounds captured queued decoded valid counted included

/-- Each dispatched cursor consumes one row from its original frozen
prefix, even if other tickets grow the index between offers. -/
theorem JoinRun.candidate_is_submitted
    (run : JoinRun origin initialSame initialOpen capturedAt sameAt openAt pending offered ticket readRow kernel)
    {start wanted : Nat} {work : Work} {cursor : Cursor} {amount : Usize}
    (captured : capturedAt ≤ start) (queued : work ∈ pending start)
    (decoded : ticket work = some (origin, cursor, amount))
    (valid : RuntimeJoinCursor.valid initialSame initialOpen cursor)
    (counted : amount.val = (remaining initialSame initialOpen cursor).length)
    (included : wanted ∈ remaining initialSame initialOpen cursor) :
    ∃ tick served before after leftover opposite,
      start ≤ tick ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
      candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
      opposite.val = wanted ∧ opposite.val < origin.oppositeLimit.val ∧
      SubmittedAt origin pending readRow kernel tick opposite := by
  have seeks : ∀ start work cursor amount, True → work ∈ pending start →
      ticket work = some (origin, cursor, amount) →
      ∃ tick, start ≤ tick ∧ True ∧ offered tick = some work := by
    intro start work _ _ _ waiting _
    obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem waiting
    exact ⟨start + offset, by omega, trivial, services_position run.fifo start offset atPosition⟩
  obtain ⟨tick, served, before, after, debt, opposite, later, _, receipt⟩ :=
    candidate_is_submitted_with (startsBefore := fun _ => True) (servesBefore := fun _ => True)
      (fun _ _ => trivial) seeks (fun tick since _ => run.buckets tick since)
      (fun tick work cursor amount since _ => run.service tick work cursor amount since)
      trivial captured queued decoded valid counted included
  exact ⟨tick, served, before, after, debt, opposite, later, receipt⟩

private theorem admitted_row_addresses
    {i j : Nat} {opposite lSeen rSeen : Usize} {keys : List RwLog.Runtime.HeadKey}
    {key : RwLog.Runtime.HeadKey} {admitted : candidates.Admission}
    (admission : AdmissionAt origin.arrivedLeft origin.arrival lSeen rSeen keys key initialSame initialOpen admitted)
    (arrival : Enters (lSeen.val, rSeen.val) (admitted.update.left_seen.val, admitted.update.right_seen.val) i j)
    (compatible : Eligible keys key (if origin.arrivedLeft then j else i))
    (exactRow : opposite.val = if origin.arrivedLeft then j else i) :
    (origin.rows opposite).1.2.val = i ∧ (origin.rows opposite).2.2.val = j := by
  have owns := (admission.owns i j).mpr ⟨arrival, compatible⟩
  constructor
  · cases side : origin.arrivedLeft
    · simpa [JoinOrigin.rows, side] using exactRow
    · have atArrival : i = origin.arrival.val := (show i = origin.arrival.val ∧ _ by
        simpa [PairAt, side] using owns).1
      simpa [JoinOrigin.rows, side] using atArrival.symm
  · cases side : origin.arrivedLeft
    · have atArrival : j = origin.arrival.val := (show _ ∧ j = origin.arrival.val by
        simpa [PairAt, side] using owns).2
      simpa [JoinOrigin.rows, side] using atArrival.symm
    · simpa [JoinOrigin.rows, side] using exactRow

/-- The pair owned by the admitted reader event reaches the native match
kernel with both original row addresses under the fixed target table. -/
theorem JoinRun.admitted_pair_is_submitted
    (run : JoinRun origin initialSame initialOpen capturedAt sameAt openAt pending offered ticket readRow kernel)
    {start i j : Nat} {work : Work} {lSeen rSeen : Usize} {keys : List RwLog.Runtime.HeadKey}
    {key : RwLog.Runtime.HeadKey} {admitted : candidates.Admission}
    (admission : AdmissionAt origin.arrivedLeft origin.arrival lSeen rSeen keys key initialSame initialOpen admitted)
    (limit : origin.oppositeLimit = admitted.update.opposite_limit)
    (captured : capturedAt ≤ start) (queued : work ∈ pending start)
    (decoded : ticket work = some (origin, admitted.frozen.cursor, admitted.frozen.count))
    (arrival : Enters (lSeen.val, rSeen.val) (admitted.update.left_seen.val, admitted.update.right_seen.val) i j)
    (compatible : Eligible keys key (if origin.arrivedLeft then j else i)) :
    ∃ tick served before after leftover opposite,
      start ≤ tick ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
      candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
      opposite.val < admitted.update.opposite_limit.val ∧
      (origin.rows opposite).1.2.val = i ∧ (origin.rows opposite).2.2.val = j ∧
      SubmittedAt origin pending readRow kernel tick opposite := by
  have included := (admission.frozen.exact _).mpr compatible
  obtain ⟨tick, served, before, after, debt, opposite, later, offeredAt, receipt, ran, exactRow, bound, submitted⟩ :=
    run.candidate_is_submitted captured queued decoded admission.frozen.valid admission.frozen.count included
  obtain ⟨left, right⟩ := admitted_row_addresses admission arrival compatible exactRow
  exact ⟨tick, served, before, after, debt, opposite, later, offeredAt, receipt, ran, limit ▸ bound, left, right, submitted⟩

/-- The same cursor and service law restricted to a finite public prefix.
A sealed destination can leave tickets for other tables queued. -/
structure JoinRunBefore {Row Work : Type} (origin : JoinOrigin)
    (initialSame initialOpen : List Usize) (capturedAt final : Nat) (sameAt openAt : Nat → Slice Usize)
    (waiting : Nat → List (queue.Ticketed Work)) (offered : Nat → Option Work)
    (ticket : Work → Option (JoinOrigin × Cursor × Usize))
    (readRow : Nat → RowAddress → Option Row) (kernel : Work → Usize → Row → Row → Prop) : Prop where
  fifo : ∀ tick, tick < final → ∀ head rest, (waiting tick).map (·.work) = head :: rest →
    offered tick = some head ∧ FifoStep ((waiting tick).map (·.work)) head ((waiting (tick + 1)).map (·.work))
  buckets : ∀ tick, capturedAt ≤ tick → tick < final →
    initialSame <+: (sameAt tick).val ∧ initialOpen <+: (openAt tick).val
  service : ∀ tick work cursor amount, capturedAt ≤ tick → tick < final → offered tick = some work →
    ticket work = some (origin, cursor, amount) → 0 < amount.val →
    CursorServiceAt origin (sameAt tick) (openAt tick) (fun tick => (waiting tick).map (·.work))
      ticket readRow kernel tick cursor amount

private theorem offered_before_absent {waiting : Nat → List Work} {work : Work} {start final : Nat}
    (fifo : ∀ tick, tick < final → ∀ head rest, waiting tick = head :: rest →
      offered tick = some head ∧ FifoStep (waiting tick) head (waiting (tick + 1)))
    (within : start ≤ final) (queued : work ∈ waiting start) (absent : work ∉ waiting final) :
    ∃ tick, start ≤ tick ∧ tick < final ∧ offered tick = some work := by
  have follows (elapsed : Nat) (bounded : start + elapsed ≤ final) :
      (∃ tick, start ≤ tick ∧ tick < start + elapsed ∧ offered tick = some work) ∨
        work ∈ waiting (start + elapsed) := by
    induction elapsed with
    | zero => exact Or.inr queued
    | succ elapsed ih =>
      let tick := start + elapsed
      have beforeFinal : tick < final := by omega
      change (∃ event, start ≤ event ∧ event < tick + 1 ∧ offered event = some work) ∨
        work ∈ waiting (tick + 1)
      rcases ih (by omega) with ⟨event, since, before, atHead⟩ | present
      · exact Or.inl ⟨event, since, by omega, atHead⟩
      · change work ∈ waiting tick at present
        cases queueAt : waiting tick with
        | nil => simp [queueAt] at present
        | cons head rest =>
          obtain ⟨served, old, appended, before, after⟩ := fifo tick beforeFinal head rest queueAt
          rw [queueAt, List.mem_cons] at present
          rcases present with rfl | inRest
          · exact Or.inl ⟨tick, by omega, Nat.lt_succ_self _, served⟩
          · have sameRest := (List.cons.inj (before.symm.trans queueAt)).2
            exact Or.inr (after.symm ▸ List.mem_append_left appended (sameRest.symm ▸ inRest))
  have result := follows (final - start) (by omega)
  rw [Nat.add_sub_of_le within] at result
  exact result.resolve_right absent

variable {waiting : Nat → List (queue.Ticketed Work)} {final : Nat}

theorem JoinRunBefore.candidate_is_submitted_at_idle
    (run : JoinRunBefore origin initialSame initialOpen capturedAt final sameAt openAt waiting offered ticket readRow kernel)
    (owner : Work → Option Usize)
    (owns : ∀ work cursor amount, ticket work = some (origin, cursor, amount) → owner work = some origin.target)
    (idle : RuntimeProducer.Owed owner origin.target (waiting final) none = 0)
    {start wanted : Nat} {work : Work} {cursor : Cursor} {amount : Usize}
    (within : start ≤ final) (captured : capturedAt ≤ start) (queued : work ∈ (waiting start).map (·.work))
    (decoded : ticket work = some (origin, cursor, amount))
    (valid : RuntimeJoinCursor.valid initialSame initialOpen cursor)
    (counted : amount.val = (remaining initialSame initialOpen cursor).length)
    (included : wanted ∈ remaining initialSame initialOpen cursor) :
    ∃ tick served before after leftover opposite,
      start ≤ tick ∧ tick < final ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
      candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
      opposite.val = wanted ∧ opposite.val < origin.oppositeLimit.val ∧
      SubmittedAt origin (fun t => (waiting t).map (·.work)) readRow kernel tick opposite := by
  have seeks : ∀ start work cursor amount, start ≤ final → work ∈ (waiting start).map (·.work) →
      ticket work = some (origin, cursor, amount) → ∃ tick, start ≤ tick ∧ tick < final ∧ offered tick = some work := by
    intro start work cursor amount within present decoded
    apply offered_before_absent run.fifo within present
    intro atEnd
    obtain ⟨queued, member, exactWork⟩ := List.mem_map.mp atEnd
    exact (RuntimeProducer.zero_owed owner origin.target (waiting final)).mp idle queued member
      (exactWork ▸ owns work cursor amount decoded)
  exact candidate_is_submitted_with (pending := fun t => (waiting t).map (·.work))
    (startsBefore := fun t => t ≤ final) (servesBefore := fun t => t < final)
    (fun _ => Nat.succ_le_of_lt) seeks run.buckets run.service
    within captured queued decoded valid counted included

/-- An admitted compatible pair is submitted to the target's kernel before
its finite idle boundary. The operands keep their installed row addresses
through all intervening index appends and unrelated service. -/
theorem JoinRunBefore.admitted_pair_is_submitted_at_idle
    (run : JoinRunBefore origin initialSame initialOpen capturedAt final sameAt openAt waiting offered ticket readRow kernel)
    (owner : Work → Option Usize)
    (owns : ∀ work cursor amount, ticket work = some (origin, cursor, amount) → owner work = some origin.target)
    (idle : RuntimeProducer.Owed owner origin.target (waiting final) none = 0)
    {start i j : Nat} {work : Work} {lSeen rSeen : Usize} {keys : List RwLog.Runtime.HeadKey}
    {key : RwLog.Runtime.HeadKey} {admitted : candidates.Admission}
    (admission : AdmissionAt origin.arrivedLeft origin.arrival lSeen rSeen keys key initialSame initialOpen admitted)
    (limit : origin.oppositeLimit = admitted.update.opposite_limit)
    (within : start ≤ final) (captured : capturedAt ≤ start) (queued : work ∈ (waiting start).map (·.work))
    (decoded : ticket work = some (origin, admitted.frozen.cursor, admitted.frozen.count))
    (arrival : Enters (lSeen.val, rSeen.val) (admitted.update.left_seen.val, admitted.update.right_seen.val) i j)
    (compatible : Eligible keys key (if origin.arrivedLeft then j else i)) :
    ∃ tick served before after leftover opposite,
      start ≤ tick ∧ tick < final ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
      candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
      opposite.val < admitted.update.opposite_limit.val ∧
      (origin.rows opposite).1.2.val = i ∧ (origin.rows opposite).2.2.val = j ∧
      SubmittedAt origin (fun t => (waiting t).map (·.work)) readRow kernel tick opposite := by
  have included := (admission.frozen.exact _).mpr compatible
  obtain ⟨tick, served, before, after, debt, opposite, later, bounded, offeredAt, receipt, ran, exactRow, bound, submitted⟩ :=
    run.candidate_is_submitted_at_idle owner owns idle within captured queued decoded
      admission.frozen.valid admission.frozen.count included
  obtain ⟨left, right⟩ := admitted_row_addresses admission arrival compatible exactRow
  exact ⟨tick, served, before, after, debt, opposite, later, bounded, offeredAt, receipt, ran, limit ▸ bound,
    left, right, submitted⟩

end RwLogVerified.RuntimeJoinService
