import RwLogVerified.RuntimeJoinIndex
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
    ∃ opposite next left,
      candidates.step cursor (sameAt tick) (openAt tick) = .ok (.Row opposite next) ∧
      opposite.val < origin.oppositeLimit.val ∧ left.val + 1 = amount.val ∧
      SubmittedAt origin pending readRow kernel tick opposite ∧
      (0 < left.val → ∃ successor ∈ pending (tick + 1), ticket successor = some (origin, next, left))

variable {Row Work : Type} {origin : JoinOrigin} {initialSame initialOpen : List Usize}
variable {capturedAt : Nat}
variable {sameAt openAt : Nat → Slice Usize} {pending : Nat → List Work} {offered : Nat → Option Work}
variable {ticket : Work → Option (JoinOrigin × Cursor × Usize)}
variable {readRow : Nat → RowAddress → Option Row} {kernel : Work → Usize → Row → Row → Prop}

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
  have delivers (fuel : Nat) : ∀ (start : Nat) (work : Work) (cursor : Cursor) (amount : Usize),
      (remaining initialSame initialOpen cursor).length = fuel → capturedAt ≤ start →
      work ∈ pending start → ticket work = some (origin, cursor, amount) →
      RuntimeJoinCursor.valid initialSame initialOpen cursor →
      amount.val = fuel → wanted ∈ remaining initialSame initialOpen cursor →
      ∃ tick served before after leftover opposite,
        start ≤ tick ∧ offered tick = some served ∧ ticket served = some (origin, before, leftover) ∧
        candidates.step before (sameAt tick) (openAt tick) = .ok (.Row opposite after) ∧
        opposite.val = wanted ∧ opposite.val < origin.oppositeLimit.val ∧
        SubmittedAt origin pending readRow kernel tick opposite := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start work cursor amount exactLength sinceCapture queued decoded safe exactAmount included
      obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      have served : offered tick = some work := services_position run.fifo start offset atPosition
      have active : 0 < amount.val := by
        have positive := List.length_pos_of_mem included
        omega
      have afterCapture : capturedAt ≤ tick := by omega
      obtain ⟨opposite, next, left, ran, within, paid, submitted, requeue⟩ :=
        run.service tick work cursor amount afterCapture served decoded active
      obtain ⟨⟨extraSame, sameGrows⟩, ⟨extraOpen, openGrows⟩⟩ := run.buckets tick afterCapture
      have physical := RuntimeJoinCursor.step_after_append_spec cursor (sameAt tick) (openAt tick)
        initialSame initialOpen extraSame extraOpen sameGrows.symm openGrows.symm safe
      rw [ran] at physical
      have step : StepAt initialSame initialOpen cursor (.Row opposite next) := (WP.spec_ok _).mp physical
      obtain ⟨nextSafe, _, partition⟩ := step
      rcases List.mem_cons.mp (partition.mem_iff.mp included) with picked | still
      · exact ⟨tick, work, cursor, next, amount, opposite, by omega, served, decoded, ran, picked.symm, within, submitted⟩
      · have tally := partition.length_eq
        simp only [List.length_cons] at tally
        have less : (remaining initialSame initialOpen next).length < fuel := by omega
        have positive := List.length_pos_of_mem still
        obtain ⟨nextWork, waiting, decodedNext⟩ := requeue (by omega)
        obtain ⟨when, dispatched, before, after, debt, selected, later, offer, receipt, executed, exactRow, bound, submitted⟩ :=
          smaller _ less (tick + 1) nextWork next left rfl (by omega) waiting decodedNext nextSafe (by omega) still
        exact ⟨when, dispatched, before, after, debt, selected, by omega, offer, receipt, executed, exactRow, bound, submitted⟩
  exact delivers _ start work cursor amount rfl captured queued decoded valid counted included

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
  have owns := (admission.owns i j).mpr ⟨arrival, compatible⟩
  refine ⟨tick, served, before, after, debt, opposite, later, offeredAt, receipt, ran, limit ▸ bound, ?_, ?_, submitted⟩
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

end RwLogVerified.RuntimeJoinService
