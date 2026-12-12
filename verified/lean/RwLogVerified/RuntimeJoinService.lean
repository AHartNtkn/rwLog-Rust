import RwLogVerified.RuntimeAdvance
import RwLogVerified.RuntimeJoinIndex
import RwLogVerified.RuntimeProducer
import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimeRelay
import RwLog.Runtime.SchedulerInvariant

/-! An admitted conjunction cursor submits its frozen pairs through the
same FIFO that services the answer kernels. -/

namespace RwLogVerified.RuntimeJoinService

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog.Runtime.SchedulerInvariant
open RuntimeJoinCursor (Cursor StepAt remaining)
open RuntimeJoinIndex (AdmissionAt ArrivalHostAt ArrivalView Eligible PairAt)
open RuntimeRelay (OnSuccess)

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

structure PairView (Host Key Row : Type) where
  buckets : Host → candidates.JoinArrival → Key → Slice Usize × Slice Usize
  row : Host → candidates.RowId → Option Row
  recorded : Host → Usize → Host → Prop
  submitted : Host → Usize → Row → Row → Host → Prop

structure PairHostAt {Host Key Row Error : Type} (native : candidates.PairSink Host Key Row Error)
    (view : PairView Host Key Row) (queue : ArrivalView Host Key) : Prop where
  buckets : ∀ state arrival key, native.opposite_buckets state arrival key ⦃ out =>
    out = view.buckets state arrival key ⦄
  row : ∀ state address, native.read_row state address ⦃ out => out = view.row state address ⦄
  record : ∀ state due, native.record_pairs state due ⦃ after =>
    view.recorded state due after ∧ queue.pairs after = due ⦄
  submit : ∀ state target lhs rhs, native.submit_match state target lhs rhs ⦃ (result, after) =>
    OnSuccess result fun _ => view.submitted state target lhs rhs after ∧ queue.pairs after = queue.pairs state ⦄

def JoinOrigin.of_native {Key : Type} (work : candidates.JoinWork Key) : JoinOrigin :=
  ⟨work.arrival.target, work.arrival.source, work.arrival.opposite, work.arrival.row, work.arrival.left,
    work.opposite_limit⟩

def nativeRows {Key : Type} (work : candidates.JoinWork Key) (opposite : Usize) :
    candidates.RowId × candidates.RowId :=
  let (left, right) := (JoinOrigin.of_native work).rows opposite
  (⟨left.1, left.2⟩, ⟨right.1, right.2⟩)

def liveBuckets {Host Key Row : Type} (view : PairView Host Key Row) (state : Host)
    (work : candidates.JoinWork Key) : Slice Usize × Slice Usize :=
  match work.key with
  | some key => view.buckets state work.arrival key
  | none =>
    let empty := (Std.Array.empty Usize).to_slice
    (empty, empty)

def PairServiced {Host Key Row : Type} (view : PairView Host Key Row) (queue : ArrivalView Host Key)
    (state : Host) (work : candidates.JoinWork Key) (joined : candidates.Joined) (after : Host) : Prop :=
  let buckets := liveBuckets view state work
  ∃ opposite next count due lhs rhs recorded submitted,
    candidates.step work.frozen.cursor buckets.1 buckets.2 = .ok (.Row opposite next) ∧
    opposite.val < work.opposite_limit.val ∧ count.val + 1 = work.frozen.count.val ∧
    due.val + 1 = (queue.pairs state).val ∧
    view.row state (nativeRows work opposite).1 = some lhs ∧
    view.row state (nativeRows work opposite).2 = some rhs ∧
    view.recorded state due recorded ∧ view.submitted recorded work.arrival.target lhs rhs submitted ∧
    queue.pairs after = due ∧
    joined = ⟨work.arrival.target, (nativeRows work opposite).1, (nativeRows work opposite).2⟩ ∧
    if count = 0#usize then after = submitted else
      queue.enqueued submitted { work with frozen := ⟨next, count⟩ } after

private theorem checked_decrement (count : Usize) :
    (lift (count.checked_sub 1#usize)) ⦃ out => ∀ next, out = some next → next.val + 1 = count.val ⦄ := by
  have bounded := Usize.checked_sub_bv_spec count 1#usize
  cases removed : count.checked_sub 1#usize with
  | none => simp [lift, WP.spec_ok]
  | some next =>
    rw [removed] at bounded
    simp only [lift, WP.spec_ok]
    rintro _ ⟨rfl⟩
    have positive : 1 ≤ count.val := by simpa using bounded.1
    have difference : next.val = count.val - 1 := by simpa using bounded.2.1
    rw [difference, Nat.sub_add_cancel positive]

set_option linter.unusedSimpArgs false in
/-- The live pair offer reads both retained operands, pays exactly one
pair, submits the matcher and keeps the exact remaining frozen cursor. -/
theorem service_pair_spec {Host Key Row Error : Type}
    (copyKey : core.marker.Copy Key) (copyError : core.marker.Copy Error)
    (arrival : candidates.ArrivalSink Host Key Error) (native : candidates.PairSink Host Key Row Error)
    (queue : ArrivalView Host Key) (view : PairView Host Key Row)
    (queueLaw : ArrivalHostAt arrival queue) (law : PairHostAt native view queue)
    (state : Host) (work : candidates.JoinWork Key) (invalid : Error)
    (safe : RuntimeJoinCursor.valid (liveBuckets view state work).1.val
      (liveBuckets view state work).2.val work.frozen.cursor) :
    candidates.service_pair copyKey copyError arrival native state work invalid ⦃ (result, after) =>
      OnSuccess result fun joined => PairServiced view queue state work joined after ⦄ := by
  unfold candidates.service_pair
  have captured : (match work.key with
      | none => do
        let empty ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice Usize))
          (Std.Array.empty Usize) ()
        ok (none, empty, empty)
      | some key => do
        let (same, opened) ← native.opposite_buckets state work.arrival key
        ok (work.key, same, opened)) ⦃ out =>
        out = (work.key, (liveBuckets view state work).1, (liveBuckets view state work).2) ⦄ := by
    cases selected : work.key with
    | none =>
      simp [selected, liveBuckets, core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeFullSlice, core.slice.index.Slice.index, WP.spec_ok]
    | some key =>
      refine WP.spec_bind (law.buckets state work.arrival key) ?_
      rintro ⟨same, opened⟩ exactBuckets
      change (ok (some key, same, opened)) ⦃ out =>
        out = (some key, (liveBuckets view state work).1, (liveBuckets view state work).2) ⦄
      rw [WP.spec_ok]
      simpa only [liveBuckets, selected] using
        congrArg (fun slices => (some key, slices.1, slices.2)) exactBuckets
  refine WP.spec_bind captured ?_
  rintro ⟨key, same, opened⟩ exactBuckets
  have chosen : key = work.key := congrArg Prod.fst exactBuckets
  have sameAt : same = (liveBuckets view state work).1 := congrArg (fun out => out.2.1) exactBuckets
  have openAt : opened = (liveBuckets view state work).2 := congrArg (fun out => out.2.2) exactBuckets
  subst key same opened
  let buckets := liveBuckets view state work
  have stepped := RuntimeJoinCursor.step_spec work.frozen.cursor buckets.1 buckets.2 safe
  have executed : candidates.step work.frozen.cursor buckets.1 buckets.2 ⦃ next =>
      candidates.step work.frozen.cursor buckets.1 buckets.2 = .ok next ⦄ := by
    cases run : candidates.step work.frozen.cursor buckets.1 buckets.2 using Result.cases with
    | ret next => exact (WP.spec_ok _).mpr rfl
    | vis effect next => exact ((WP.spec_vis _ _).mp (run ▸ stepped)).elim
    | div => exact (WP.spec_div.mp (run ▸ stepped)).elim
  step with WP.spec_and stepped executed as ⟨result, cursorAt, actual⟩
  cases result with
  | Invalid | Finished => exact (WP.spec_ok _).mpr trivial
  | Row opposite next =>
    change (if opposite ≥ work.opposite_limit then _ else _) ⦃ (result, after) =>
      OnSuccess result fun joined => PairServiced view queue state work joined after ⦄
    split
    · exact (WP.spec_ok _).mpr trivial
    · rename_i within
      have indexFits : opposite.val < work.opposite_limit.val := by scalar_tac
      have addresses :
          (if work.arrival.left then ok (work.arrival.source, work.arrival.row, work.arrival.opposite, opposite)
            else ok (work.arrival.opposite, opposite, work.arrival.source, work.arrival.row)) ⦃ out =>
          out = ((nativeRows work opposite).1.node, (nativeRows work opposite).1.index,
            (nativeRows work opposite).2.node, (nativeRows work opposite).2.index) ⦄ := by
        cases side : work.arrival.left <;> simp [side, nativeRows, JoinOrigin.rows, JoinOrigin.of_native, WP.spec_ok]
      refine WP.spec_bind addresses ?_
      rintro ⟨leftNode, leftIndex, rightNode, rightIndex⟩ exactAddresses
      have leftNodeAt := congrArg Prod.fst exactAddresses
      have leftIndexAt := congrArg (fun out => out.2.1) exactAddresses
      have rightNodeAt := congrArg (fun out => out.2.2.1) exactAddresses
      have rightIndexAt := congrArg (fun out => out.2.2.2) exactAddresses
      simp only at leftNodeAt leftIndexAt rightNodeAt rightIndexAt
      subst leftNode leftIndex rightNode rightIndex
      step with law.row state (nativeRows work opposite).1 as ⟨first, leftRow⟩
      cases first with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
      | some lhs =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with law.row state (nativeRows work opposite).2 as ⟨second, rightRow⟩
        cases second with
        | none =>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        | some rhs =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          step with checked_decrement work.frozen.count as ⟨reduced, paid⟩
          cases reduced with
          | none =>
            simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
          | some count =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            step with RuntimeJoinCursor.empty_spec next buckets.1.val buckets.2.val cursorAt.1 as ⟨empty, checked⟩
            split
            · exact (WP.spec_ok _).mpr trivial
            · step with queueLaw.pairs state as ⟨debt, exactDebt⟩
              subst debt
              step with checked_decrement (queue.pairs state) as ⟨debited, accounted⟩
              cases debited with
              | none =>
                simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
              | some due =>
                simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                step with law.record state due as ⟨recorded, wrote, paidDebt⟩
                step with law.submit recorded work.arrival.target lhs rhs as ⟨submittedResult, submitted, launched⟩
                cases submittedResult with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
                | Ok done =>
                  simp only [Std.bind_ok]
                  by_cases finished : count = 0#usize
                  · have noMore : (count != 0#usize) = false := by simp [finished]
                    simp only [noMore, Bool.false_eq_true, ite_false, WP.spec_ok, OnSuccess]
                    exact ⟨opposite, next, count, due, lhs, rhs, recorded, submitted, actual, indexFits,
                      paid count rfl, accounted due rfl, leftRow.symm, rightRow.symm, wrote, launched.1,
                      launched.2.trans paidDebt, rfl, by simp [finished]⟩
                  · have more : (count != 0#usize) = true := bne_iff_ne.mpr finished
                    simp only [more, ite_true]
                    step with queueLaw.enqueue submitted { work with frozen := ⟨next, count⟩ }
                      as ⟨result, after, waiting⟩
                    cases result with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
                    | Ok done =>
                      simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
                      exact ⟨opposite, next, count, due, lhs, rhs, recorded, submitted, actual, indexFits,
                        paid count rfl, accounted due rfl, leftRow.symm, rightRow.symm, wrote, launched.1,
                        waiting.2.2.trans (launched.2.trans paidDebt), rfl,
                        by simpa only [ite_eq_right finished] using waiting.1⟩

/-- Decode the native pair service into the finite cursor trace. The
outer scheduler may append tickets after this service's own pushes. -/
theorem PairServiced.cursor_service_at {Host Key Row Work : Type} {view : PairView Host Key Row}
    {queue : ArrivalView Host Key} {state after : Host} {work : candidates.JoinWork Key} {joined : candidates.Joined}
    (serviced : PairServiced view queue state work joined after)
    (waiting : Host → List Work) (pending : Nat → List Work) (tick : Nat)
    (ticket : Work → Option (JoinOrigin × Cursor × Usize))
    (readRow : Nat → RowAddress → Option Row) (kernel : Work → Usize → Row → Row → Prop)
    (rows : ∀ address : RowAddress, view.row state ⟨address.1, address.2⟩ = readRow tick address)
    (launch : ∀ recorded submitted target lhs rhs, view.submitted recorded target lhs rhs submitted →
      ∃ job ∈ waiting submitted, kernel job target lhs rhs)
    (requeue : ∀ submitted after next, queue.enqueued submitted next after →
      waiting submitted <+: waiting after ∧
        ∃ job ∈ waiting after, ticket job = some (JoinOrigin.of_native next, next.frozen.cursor, next.frozen.count))
    (boundary : waiting after <+: pending (tick + 1)) :
    CursorServiceAt (JoinOrigin.of_native work) (liveBuckets view state work).1 (liveBuckets view state work).2
      pending ticket readRow kernel tick work.frozen.cursor work.frozen.count := by
  obtain ⟨opposite, next, count, _, lhs, rhs, recorded, submitted, actual, bound, paid,
    _, left, right, _, launched, _, _, resumed⟩ := serviced
  obtain ⟨matchJob, queued, semantic⟩ := launch recorded submitted work.arrival.target lhs rhs launched
  have readLeft : readRow tick ((JoinOrigin.of_native work).rows opposite).1 = some lhs := by
    rw [← rows]
    exact left
  have readRight : readRow tick ((JoinOrigin.of_native work).rows opposite).2 = some rhs := by
    rw [← rows]
    exact right
  by_cases done : count = 0#usize
  · have same : after = submitted := by simpa only [ite_eq_left done] using resumed
    refine ⟨opposite, next, count, actual, bound, paid, ?_, ?_⟩
    · exact ⟨lhs, rhs, matchJob, readLeft, readRight, semantic, boundary.subset (same.symm ▸ queued)⟩
    · simp [done]
  · have enqueued : queue.enqueued submitted { work with frozen := ⟨next, count⟩ } after := by
      simpa only [ite_eq_right done] using resumed
    obtain ⟨retained, nextJob, queuedNext, decoded⟩ := requeue _ _ _ enqueued
    exact ⟨opposite, next, count, actual, bound, paid,
      ⟨lhs, rhs, matchJob, readLeft, readRight, semantic, boundary.subset (retained.subset queued)⟩,
      fun _ => ⟨nextJob, boundary.subset queuedNext, decoded⟩⟩

section PairAccounting

variable {Host Key Row Job Publish Reduce Storage : Type}
local notation "NativeWork" => producer.Work Job Publish Reduce Key

/-- One successful native pair service pays one pair debt and queues the
matcher first. A second ticket carries precisely the remaining cursor.
Both admissions keep the offered join's row-work charge until retirement. -/
theorem PairServiced.accounts_admissions
    {view : PairView Host Key Row} {queue : ArrivalView Host Key}
    {state after : Host} {work : candidates.JoinWork Key} {joined : candidates.Joined}
    (serviced : PairServiced view queue state work joined after)
    (native : rwlog_agenda.queue.Fifo Storage (rwlog_agenda.queue.Ticketed NativeWork))
    (entries : Storage → List (rwlog_agenda.queue.Ticketed NativeWork)) (fifo : RuntimeQueue.FifoAt native entries)
    (storage : Host → Storage) (probe : Host → Option completion.ComponentProbe) (first allocated : Host → U64)
    (cells : Host → Usize → Option producer.Producer) (rowWork : Host → Usize → Nat)
    (cellAt : ∀ before table count, cells before table = some count → count.outstanding.val = rowWork before table)
    (joinJob : Row → Row → Job) (pushed : Host → NativeWork → Host → Prop)
    (record : ∀ before due after, view.recorded before due after →
      storage after = storage before ∧ first after = first before ∧ allocated after = allocated before ∧
        rowWork after = rowWork before)
    (matcher : ∀ before after target lhs rhs, view.submitted before target lhs rhs after →
      pushed before (.Kernel target (allocated before) (joinJob lhs rhs) false) after)
    (requeue : ∀ before after next, queue.enqueued before next after → pushed before (.Join next) after)
    (admit : ∀ before task after, pushed before task after → ∃ ownerAfter,
      ((RuntimeProducer.workOwner task).bind (cells before)).isSome = (RuntimeProducer.workOwner task).isSome ∧
      producer.admit native (storage before) (probe before) (allocated before) task
        ((RuntimeProducer.workOwner task).bind (cells before)) =
        .ok (.Ok (), storage after, probe after, allocated after, ownerAfter) ∧
      first after = first before ∧
      ∀ table, rowWork after table = if RuntimeProducer.workOwner task = some table then
        (ownerAfter.map fun cell => cell.outstanding.val).getD (rowWork before table)
      else rowWork before table)
    (aligned : RuntimeQueue.Contiguous (first state).val (allocated state).val (entries (storage state)))
    (charged : ∀ table, rowWork state table = RuntimeProducer.Owed RuntimeProducer.workOwner table
      (entries (storage state)) (some work.arrival.target)) :
    ∃ next count lhs rhs submitted,
      view.row state joined.left = some lhs ∧ view.row state joined.right = some rhs ∧
      count.val + 1 = work.frozen.count.val ∧ (queue.pairs after).val + 1 = (queue.pairs state).val ∧
      (allocated submitted).val = (allocated state).val + 1 ∧
      entries (storage after) = entries (storage state) ++
        (⟨allocated state, .Kernel work.arrival.target (allocated state) (joinJob lhs rhs) false⟩ ::
          if count = 0#usize then []
          else [⟨allocated submitted, .Join { work with frozen := ⟨next, count⟩ }⟩]) ∧
      (allocated after).val = (allocated state).val + (if count = 0#usize then 1 else 2) ∧
      first after = first state ∧
      RuntimeQueue.Contiguous (first after).val (allocated after).val (entries (storage after)) ∧
      ∀ table, rowWork after table = RuntimeProducer.Owed RuntimeProducer.workOwner table
        (entries (storage after)) (some work.arrival.target) := by
  obtain ⟨opposite, next, count, due, lhs, rhs, recorded, submitted, _, _, paid, spent,
    left, right, recordedAt, submittedAt, pairCount, addressed, continuation⟩ := serviced
  obtain ⟨sameStorage, sameFirst, sameAllocated, sameCount⟩ := record state due recorded recordedAt
  let matchWork : NativeWork := .Kernel work.arrival.target (allocated state) (joinJob lhs rhs) false
  let nextWork : NativeWork := .Join { work with frozen := ⟨next, count⟩ }
  have launch : pushed recorded matchWork submitted := by
    simpa only [sameAllocated] using matcher recorded submitted work.arrival.target lhs rhs submittedAt
  have enqueue_at {before after : Host} {task : NativeWork} (queued : pushed before task after) :
      entries (storage after) = entries (storage before) ++ [⟨allocated before, task⟩] ∧
      (allocated after).val = (allocated before).val + 1 ∧ first after = first before := by
    obtain ⟨_, _, ran, serviceFrontier, _⟩ := admit before task after queued
    have receipt := RuntimeProducer.admit_spec native entries fifo (storage before) (probe before)
      (allocated before) task ((RuntimeProducer.workOwner task).bind (cells before))
    rw [ran, WP.spec_ok] at receipt
    exact ⟨receipt.2.1, receipt.1, serviceFrontier⟩
  obtain ⟨matchQueued, matchAllocated, matchFirst⟩ := enqueue_at launch
  let step : Host → Host → Prop := fun before after => ∃ task, pushed before task after
  have firstPush : RuntimeAdvance.Runs step 1 recorded submitted := .snoc (.zero _) ⟨matchWork, launch⟩
  have sequenced : RuntimeAdvance.Runs step (if count = 0#usize then 1 else 2) recorded after ∧
      entries (storage after) = entries (storage state) ++
        (⟨allocated state, matchWork⟩ :: if count = 0#usize then [] else [⟨allocated submitted, nextWork⟩]) ∧
      first after = first state := by
    by_cases finished : count = 0#usize
    · have sameAfter : after = submitted := by simpa only [ite_eq_left finished] using continuation
      subst after
      simp only [ite_eq_left finished]
      exact ⟨firstPush, by simpa only [sameStorage, sameAllocated] using matchQueued, matchFirst.trans sameFirst⟩
    · have requeued : pushed submitted nextWork after := by
        apply requeue submitted after
        simpa only [ite_eq_right finished] using continuation
      obtain ⟨joinQueued, _, joinFirst⟩ := enqueue_at requeued
      refine ⟨by simpa [finished] using firstPush.snoc (show step submitted after from ⟨nextWork, requeued⟩),
        ?_, joinFirst.trans (matchFirst.trans sameFirst)⟩
      simp only [joinQueued, matchQueued, sameStorage, sameAllocated, ite_eq_right finished, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨_, _, _, frontier, afterAligned, afterCharged⟩ := sequenced.1.native_admissions native entries fifo
    RuntimeProducer.workOwner storage probe allocated cells rowWork cellAt
    (by
      rintro before after ⟨task, queued⟩
      obtain ⟨ownerAfter, hasOwner, ran, _, installed⟩ := admit before task after queued
      exact ⟨task, ownerAfter, hasOwner, ran, installed⟩)
    (first state)
    (some work.arrival.target) (by simpa only [sameStorage, sameAllocated] using aligned)
    (by simpa only [sameStorage, sameCount] using charged)
  refine ⟨next, count, lhs, rhs, submitted, ?_, ?_, paid, ?_, ?_, sequenced.2.1, ?_, sequenced.2.2,
    ?_, afterCharged⟩
  · simpa only [addressed] using left
  · simpa only [addressed] using right
  · rw [pairCount]
    exact spent
  · simpa only [sameAllocated] using matchAllocated
  · simpa only [sameAllocated] using frontier
  · simpa only [sequenced.2.2] using afterAligned

end PairAccounting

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

open RwLog.Runtime (HeadKey)
open alloc.vec (Vec)
open RuntimeDelivery (PayloadAt Reader)

structure JoinReaders where
  target : Usize
  source : Bool → Usize
  reader : Bool → Usize

def JoinReaders.route (inputs : JoinReaders) (left : Bool) : delivery.Consumer :=
  if left then .JoinLeft inputs.target else .JoinRight inputs.target

def JoinReaders.cursorOrigin (inputs : JoinReaders) (left : Bool) (row limit : Usize) : JoinOrigin :=
  ⟨inputs.target, inputs.source left, inputs.source (!left), row, left, limit⟩

/-- A successful join callback installs the native prefix update and,
when there are candidates, enqueues that exact frozen cursor. -/
structure ArrivalAdmitted {Work : Type} (inputs : JoinReaders) (left : Bool) (row : Usize)
    (before after : Bool → Usize) (heads : Bool → Nat → HeadKey) (report : delivery.Arrival)
    (queued : List Work) (ticket : Work → Option (JoinOrigin × Cursor × Usize))
    (keys : List HeadKey) (key : HeadKey) (sameRows openRows : List Usize)
    (admitted : candidates.Admission) : Prop where
  capture : AdmissionAt left row (before true) (before false) keys key sameRows openRows admitted
  incoming : key = heads left row.val
  opposite : ∀ index < (before (!left)).val, keys[index]? = some (heads (!left) index)
  update : after true = admitted.update.left_seen ∧ after false = admitted.update.right_seen
  reported : report.opposite_limit = admitted.update.opposite_limit ∧ report.scheduled_pairs = admitted.frozen.count
  enqueued : 0 < admitted.frozen.count.val → ∃ work ∈ queued,
    ticket work = some (inputs.cursorOrigin left row admitted.update.opposite_limit,
      admitted.frozen.cursor, admitted.frozen.count)

/-- The extracted arrival result supplies the captured counters and cursor.
The host projects the installed row heads and frames the new queue entry
through the rest of the relay. -/
theorem ArrivalAdmitted.of_native {State Key : Type}
    {view : RuntimeJoinIndex.ArrivalView State Key} {beforeNative afterNative : State}
    {inputs : JoinReaders} {left : Bool} {row : Usize} {before after : Bool → Usize}
    {heads : Bool → Nat → HeadKey} {keys : List HeadKey} {head : HeadKey} {sameRows openRows : List Usize}
    {key selected : Option Key} {admitted : candidates.Admission} {report : delivery.Arrival}
    {queued : List Work}
    (captured : AdmissionAt left row (view.seen beforeNative inputs.target).1
      (view.seen beforeNative inputs.target).2 keys head sameRows openRows admitted)
    (native : RuntimeJoinIndex.ArrivalQueued view beforeNative
      ⟨inputs.target, inputs.source left, inputs.source (!left), row, left⟩ key selected admitted report afterNative)
    (atBefore : view.seen beforeNative inputs.target = (before true, before false))
    (atAfter : view.seen afterNative inputs.target = (after true, after false))
    (incoming : head = heads left row.val)
    (opposite : ∀ index < (before (!left)).val, keys[index]? = some (heads (!left) index))
    (wrap : candidates.JoinWork Key → Work)
    (readsJoin : ∀ work, ticket (wrap work) =
      some (⟨work.arrival.target, work.arrival.source, work.arrival.opposite, work.arrival.row,
          work.arrival.left, work.opposite_limit⟩, work.frozen.cursor, work.frozen.count))
    (retained : ∀ recorded work, view.enqueued recorded work afterNative → wrap work ∈ queued) :
    ArrivalAdmitted inputs left row before after heads report queued ticket keys head sameRows openRows admitted := by
  obtain ⟨_, recorded, _, _, _, _, _, seenAfter, limit, scheduled, committed⟩ := native
  refine ⟨?_, incoming, opposite, Prod.mk.inj (atAfter.symm.trans seenAfter), ⟨limit, scheduled⟩, ?_⟩
  · simpa only [atBefore] using captured
  · intro positive
    have nonzero : admitted.frozen.count ≠ 0#usize := by
      intro zero
      simp [zero] at positive
    simp only [ite_eq_right nonzero] at committed
    exact ⟨_, retained recorded _ committed, readsJoin _⟩

private def afterPayload {State Row : Type} (read : RuntimeRelay.ReadView State Row)
    (before : State) (source : Usize) (delivered : delivery.Delivered delivery.Consumer Row)
    (updated : Vec (Reader delivery.Consumer)) : State :=
  read.recordDebt (read.install before source updated) delivered.consumed.debt

/-- The finite ordinary conjunction history uses its two installed
readers independently, including when both subscribe to the same source. -/
structure JoinHistory {State Row Work : Type} (inputs : JoinReaders)
    (read : RuntimeRelay.ReadView State Row) (relay : RuntimeRelay.Effects State Row)
    (state : Nat → State) (cursor seen : Nat → Bool → Usize) (heads : Bool → Nat → HeadKey)
    (queued : Nat → List Work) (offered : Nat → Option Work) (consume : Work → Option RowAddress)
    (ticket : Work → Option (JoinOrigin × Cursor × Usize)) (start final : Nat) : Prop where
  installed : ∀ tick, start ≤ tick → tick ≤ final → ∀ left,
    ((read.readers (state tick) (inputs.source left)).val[(inputs.reader left).val]?).map
      (fun old => (old.route, old.next)) = some (inputs.route left, cursor tick left)
  delivers : ∀ tick left, start ≤ tick → tick < final →
    (offered tick).bind consume = some (inputs.source left, inputs.reader left) →
    ∃ delivered updated report,
      PayloadAt (read.readers (state tick) (inputs.source left)) (read.rows (state tick) (inputs.source left))
        (inputs.reader left) (read.debt (state tick)) (.Ok delivered, updated) ∧
      RuntimeRelay.RelayedAt relay (afterPayload read (state tick) (inputs.source left) delivered updated)
        (inputs.source left) (inputs.reader left) delivered (some report) (state (tick + 1)) ∧
      cursor (tick + 1) left = delivered.consumed.position.next ∧
      cursor (tick + 1) (!left) = cursor tick (!left)
  admits : ∀ tick left delivered updated report submitted, start ≤ tick → tick < final →
    relay.join (afterPayload read (state tick) (inputs.source left) delivered updated) inputs.target
      (inputs.source left) delivered.consumed.position.row left delivered.row report submitted →
    (if delivered.consumed.position.more then relay.resume submitted (inputs.source left) (inputs.reader left) (state (tick + 1))
     else relay.check submitted inputs.target (state (tick + 1))) →
    ∃ keys key sameRows openRows admitted,
      ArrivalAdmitted inputs left delivered.consumed.position.row (seen tick) (seen (tick + 1)) heads report
        (queued (tick + 1)) ticket keys key sameRows openRows admitted
  frame : ∀ tick, start ≤ tick → tick < final →
    (∀ left, (offered tick).bind consume ≠ some (inputs.source left, inputs.reader left)) →
    ∀ left, cursor (tick + 1) left = cursor tick left ∧ seen (tick + 1) left = seen tick left

section History

variable {State : Type} {inputs : JoinReaders} {read : RuntimeRelay.ReadView State Row}
variable {relay : RuntimeRelay.Effects State Row} {state : Nat → State}
variable {cursor seen : Nat → Bool → Usize} {heads : Bool → Nat → HeadKey}
variable {consume : Work → Option RowAddress} {start : Nat}

private theorem JoinHistory.arrival_admitted
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    {tick : Nat} {left : Bool} (since : start ≤ tick) (before : tick < final)
    (offeredRead : (offered tick).bind consume = some (inputs.source left, inputs.reader left)) :
    ∃ row keys key sameRows openRows report admitted,
      row = cursor tick left ∧ (cursor (tick + 1) left).val = row.val + 1 ∧
      cursor (tick + 1) (!left) = cursor tick (!left) ∧
      ArrivalAdmitted inputs left row (seen tick) (seen (tick + 1)) heads report (pending (tick + 1)) ticket
        keys key sameRows openRows admitted := by
  obtain ⟨delivered, updated, report, consumed, relayed, advanced, kept⟩ :=
    trace.delivers tick left since before offeredRead
  obtain ⟨_, old, stored, _, _, sameRow, next, _, _⟩ := consumed.1
  have registration := trace.installed tick since (by omega) left
  rw [stored] at registration
  have oldFields : old.route = inputs.route left ∧ old.next = cursor tick left := by
    simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using registration
  have installedRoute := consumed.2.2.1
  rw [stored] at installedRoute
  have route : delivered.route = inputs.route left :=
    (Option.some.inj installedRoute).symm.trans oldFields.1
  obtain ⟨submitted, sent, resumed⟩ := relayed
  rw [route] at sent resumed
  have targetRoute : RuntimeRelay.target (inputs.route left) = inputs.target := by
    cases left <;> rfl
  rw [targetRoute] at resumed
  have joined : relay.join (afterPayload read (state tick) (inputs.source left) delivered updated) inputs.target
      (inputs.source left) delivered.consumed.position.row left delivered.row report submitted := by
    unfold RuntimeRelay.SubmittedAt at sent
    rw [targetRoute] at sent
    split at sent
    · simp at sent
    · cases left <;> simp only [JoinReaders.route, Bool.false_eq_true, ite_false, ite_true] at sent <;>
        obtain ⟨actual, equality, joined⟩ := sent <;> exact (Option.some.inj equality) ▸ joined
  obtain ⟨keys, key, sameRows, openRows, admitted, receipt⟩ :=
    trace.admits tick left delivered updated report submitted since before joined resumed
  exact ⟨_, keys, key, sameRows, openRows, report, admitted, sameRow.trans oldFields.2,
    by rw [advanced, next, sameRow], kept, receipt⟩

def readerCounts (cursors : Bool → Usize) : Prefix :=
  ((cursors true).val, (cursors false).val)

private def advancePrefix (counts : Prefix) (left : Bool) : Prefix :=
  if left then (counts.1 + 1, counts.2) else (counts.1, counts.2 + 1)

private theorem ArrivalAdmitted.seen_step
    {left : Bool} {row : Usize} {before after : Bool → Usize} {report : delivery.Arrival}
    {queued : List Work} {keys : List HeadKey} {key : HeadKey} {sameRows openRows : List Usize}
    {admitted : candidates.Admission}
    (receipt : ArrivalAdmitted inputs left row before after heads report queued ticket keys key sameRows openRows admitted) :
    readerCounts after = advancePrefix (readerCounts before) left := by
  have ⟨atRow, counters⟩ := receipt.capture.counters
  have ⟨afterLeft, afterRight⟩ := receipt.update
  cases left
  · obtain ⟨leftKept, rightMoved, _⟩ := counters
    refine Prod.ext (congrArg UScalar.val (afterLeft.trans leftKept)) ?_
    change (after false).val = (before false).val + 1
    rw [afterRight, rightMoved, show row.val = (before false).val from atRow]
  · obtain ⟨leftMoved, rightKept, _⟩ := counters
    refine Prod.ext ?_ (congrArg UScalar.val (afterRight.trans rightKept))
    change (after true).val = (before true).val + 1
    rw [afterLeft, leftMoved, show row.val = (before true).val from atRow]

private theorem JoinHistory.prefix_step
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    {tick : Nat} (since : start ≤ tick) (before : tick < final) :
    (readerCounts (seen tick) = readerCounts (cursor tick) →
      readerCounts (seen (tick + 1)) = readerCounts (cursor (tick + 1))) ∧
    ((readerCounts (seen tick)).1 ≤ (readerCounts (seen (tick + 1))).1 ∧
      (readerCounts (seen tick)).2 ≤ (readerCounts (seen (tick + 1))).2) := by
  by_cases offeredRead : ∃ left, (offered tick).bind consume = some (inputs.source left, inputs.reader left)
  · obtain ⟨left, atHead⟩ := offeredRead
    obtain ⟨row, _, _, _, _, _, _, rowAt, advanced, kept, admitted⟩ := trace.arrival_admitted since before atHead
    have nativeStep := admitted.seen_step
    have nextCursor : (cursor (tick + 1) left).val = (cursor tick left).val + 1 := by
      rw [advanced, rowAt]
    have cursorStep : readerCounts (cursor (tick + 1)) = advancePrefix (readerCounts (cursor tick)) left := by
      cases left
      · exact Prod.ext (congrArg UScalar.val kept) nextCursor
      · exact Prod.ext nextCursor (congrArg UScalar.val kept)
    refine ⟨fun agrees => by rw [nativeStep, cursorStep, agrees], ?_⟩
    rw [nativeStep]
    cases left <;> simp [advancePrefix]
  · have unchanged := trace.frame tick since before (fun _ h => offeredRead ⟨_, h⟩)
    obtain ⟨cursorL, seenL⟩ := unchanged true
    obtain ⟨cursorR, seenR⟩ := unchanged false
    simp [readerCounts, cursorL, cursorR, seenL, seenR]

/-- An installed reader and its native join counter advance together
throughout the finite ordinary delivery prefix. -/
theorem JoinHistory.cursors_agree
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    (initial : readerCounts (seen start) = readerCounts (cursor start))
    {tick : Nat} (since : start ≤ tick) (before : tick ≤ final) :
    readerCounts (seen tick) = readerCounts (cursor tick) := by
  have agrees (elapsed : Nat) (bounded : start + elapsed ≤ final) :
      readerCounts (seen (start + elapsed)) = readerCounts (cursor (start + elapsed)) := by
    induction elapsed with
    | zero => exact initial
    | succ elapsed prior =>
      exact (trace.prefix_step (tick := start + elapsed) (by omega) (by omega)).1 (prior (by omega))
  simpa only [Nat.add_sub_of_le since] using agrees (tick - start) (by omega)

private theorem JoinHistory.counts_grow
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    {first last : Nat} (since : start ≤ first) (inOrder : first ≤ last) (before : last ≤ final) :
    (readerCounts (seen first)).1 ≤ (readerCounts (seen last)).1 ∧
      (readerCounts (seen first)).2 ≤ (readerCounts (seen last)).2 := by
  have grows (elapsed : Nat) (bounded : first + elapsed ≤ final) :
      (readerCounts (seen first)).1 ≤ (readerCounts (seen (first + elapsed))).1 ∧
        (readerCounts (seen first)).2 ≤ (readerCounts (seen (first + elapsed))).2 := by
    induction elapsed with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ elapsed prior =>
      obtain ⟨oldLeft, oldRight⟩ := prior (by omega)
      obtain ⟨nextLeft, nextRight⟩ := (trace.prefix_step (tick := first + elapsed) (by omega) (by omega)).2
      exact ⟨oldLeft.trans nextLeft, oldRight.trans nextRight⟩
  simpa only [Nat.add_sub_of_le inOrder] using grows (last - first) (by omega)

private theorem JoinHistory.unique_crossing
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    (within : start ≤ final)
    (initial : readerCounts (seen start) = readerCounts (cursor start))
    (zeros : readerCounts (cursor start) = (0, 0)) {i j : Nat}
    (available : Available (readerCounts (cursor final)) i j) :
    ∃ event, start ≤ event ∧ event < final ∧
      Enters (readerCounts (seen event)) (readerCounts (seen (event + 1))) i j ∧
      ∀ other, start ≤ other → other < final →
        Enters (readerCounts (seen other)) (readerCounts (seen (other + 1))) i j → other = event := by
  let clipped (elapsed : Nat) := readerCounts (seen (min (start + elapsed) final))
  have begins : clipped 0 = (0, 0) := by
    simpa [clipped, Nat.min_eq_left within] using initial.trans zeros
  have grows : ∀ a b, a ≤ b → (clipped a).1 ≤ (clipped b).1 ∧ (clipped a).2 ≤ (clipped b).2 := by
    intro a b ordered
    exact trace.counts_grow (le_min (by omega) within) (min_le_min_right final (by omega)) (min_le_right ..)
  have current : Available (clipped (final - start)) i j := by
    rw [show clipped (final - start) = readerCounts (seen final) by simp [clipped, Nat.add_sub_of_le within],
      trace.cursors_agree initial within le_rfl]
    exact available
  obtain ⟨elapsed, ⟨bounded, event⟩, unique⟩ := unique_arrival clipped (final - start) i j begins grows current
  have clip_eq (offset : Nat) (bound : start + offset ≤ final) :
      clipped offset = readerCounts (seen (start + offset)) := by simp [clipped, Nat.min_eq_left bound]
  rw [clip_eq _ (by omega), clip_eq _ (by omega), Nat.add_succ] at event
  refine ⟨start + elapsed, by omega, by omega, event, ?_⟩
  intro other since before crossing
  have elapsedOther : other - start < final - start := by omega
  have otherStart : start + (other - start) = other := Nat.add_sub_of_le since
  have actual : Enters (clipped (other - start)) (clipped (other - start + 1)) i j := by
    rwa [clip_eq _ (by omega), clip_eq _ (by omega), Nat.add_succ, otherStart]
  have same := unique (other - start) elapsedOther actual
  omega

/-- A compatible pair visible to both installed readers has one earlier
arrival. That arrival carries the original native selection and its enqueued
cursor for this pair. -/
theorem JoinHistory.admitted_pair_before_boundary
    (trace : JoinHistory inputs read relay state cursor seen heads pending offered consume ticket start final)
    (within : start ≤ final)
    (initial : readerCounts (seen start) = readerCounts (cursor start))
    (zeros : readerCounts (cursor start) = (0, 0)) {i j : Nat}
    (available : Available (readerCounts (cursor final)) i j)
    (compatible : (heads true i).Compatible (heads false j)) :
    ∃ event left row keys key sameRows openRows report admitted work,
      start ≤ event ∧ event < final ∧
      (offered event).bind consume = some (inputs.source left, inputs.reader left) ∧
      row = cursor event left ∧
      ArrivalAdmitted inputs left row (seen event) (seen (event + 1)) heads report (pending (event + 1)) ticket
        keys key sameRows openRows admitted ∧
      Enters (readerCounts (seen event)) (admitted.update.left_seen.val, admitted.update.right_seen.val) i j ∧
      Eligible keys key (if left then j else i) ∧ work ∈ pending (event + 1) ∧
      ticket work = some (inputs.cursorOrigin left row admitted.update.opposite_limit,
        admitted.frozen.cursor, admitted.frozen.count) ∧
      ∀ other, start ≤ other → other < final →
        Enters (readerCounts (seen other)) (readerCounts (seen (other + 1))) i j → other = event := by
  obtain ⟨event, since, before, crossing, unique⟩ := trace.unique_crossing within initial zeros available
  have offeredRead : ∃ left, (offered event).bind consume = some (inputs.source left, inputs.reader left) := by
    by_contra noRead
    have unchanged := trace.frame event since before (fun left h => noRead ⟨left, h⟩)
    have noTransition : readerCounts (seen (event + 1)) = readerCounts (seen event) := by
      simp [readerCounts, (unchanged true).2, (unchanged false).2]
    rw [noTransition] at crossing
    exact crossing.2 crossing.1
  obtain ⟨left, offeredRead⟩ := offeredRead
  obtain ⟨row, keys, key, sameRows, openRows, report, admitted, rowAt, _, _, receipt⟩ :=
    trace.arrival_admitted since before offeredRead
  have advanced := crossing
  rw [receipt.seen_step] at advanced
  have arrived : (if left then i else j) = row.val ∧ (if left then j else i) < (seen event (!left)).val := by
    have atRow := receipt.capture.counters.1
    cases left
    · obtain ⟨earlier, current⟩ := (right_enters _ _ i j).mp advanced
      exact ⟨current.trans atRow.symm, earlier⟩
    · obtain ⟨current, earlier⟩ := (left_enters _ _ i j).mp advanced
      exact ⟨current.trans atRow.symm, earlier⟩
  have pairCompatible : key.Compatible (heads (!left) (if left then j else i)) := by
    rw [receipt.incoming, ← arrived.1]
    cases left
    · rcases compatible with lhsOpen | rhsOpen | same
      · exact Or.inr (Or.inl lhsOpen)
      · exact Or.inl rhsOpen
      · exact Or.inr (Or.inr same.symm)
    · exact compatible
  have eligible : Eligible keys key (if left then j else i) :=
    ⟨_, receipt.opposite _ arrived.2, pairCompatible⟩
  have included := (receipt.capture.frozen.exact _).mpr eligible
  have positive := List.length_pos_of_mem included
  obtain ⟨work, enqueued, decoded⟩ := receipt.enqueued (receipt.capture.frozen.count.symm ▸ positive)
  have actualCrossing : Enters (readerCounts (seen event))
      (admitted.update.left_seen.val, admitted.update.right_seen.val) i j := by
    simpa only [readerCounts, receipt.update.1, receipt.update.2] using crossing
  exact ⟨event, left, row, keys, key, sameRows, openRows, report, admitted, work, since, before,
    offeredRead, rowAt, receipt, actualCrossing, eligible, enqueued, decoded, unique⟩

/-- The historical owning delivery and the finite cursor service submit the
two original rows to the destination's answer kernel before it is idle. -/
theorem JoinHistory.compatible_pair_is_submitted_at_idle
    (trace : JoinHistory inputs read relay state cursor seen heads
      (fun tick => (waiting tick).map (·.work)) offered consume ticket start final)
    (sameBuckets : Bool → HeadKey → Nat → Slice Usize) (openBuckets : Bool → Nat → Slice Usize)
    (runs : ∀ event left row keys key sameRows openRows report admitted, start ≤ event → event < final →
      ArrivalAdmitted inputs left row (seen event) (seen (event + 1)) heads report
        ((waiting (event + 1)).map (·.work)) ticket keys key sameRows openRows admitted →
      JoinRunBefore (inputs.cursorOrigin left row admitted.update.opposite_limit) sameRows openRows
        event final (sameBuckets left key) (openBuckets left) waiting offered ticket readRow kernel)
    (owner : Work → Option Usize)
    (owns : ∀ work captured cursor amount, ticket work = some (captured, cursor, amount) →
      owner work = some captured.target)
    (idle : RuntimeProducer.Owed owner inputs.target (waiting final) none = 0)
    (within : start ≤ final)
    (initial : readerCounts (seen start) = readerCounts (cursor start))
    (zeros : readerCounts (cursor start) = (0, 0)) {i j : Nat}
    (available : Available (readerCounts (cursor final)) i j)
    (compatible : (heads true i).Compatible (heads false j)) :
    ∃ tick, ∃ leftIndex rightIndex : Usize, ∃ lhs rhs work,
      start < tick ∧ tick < final ∧ leftIndex.val = i ∧ rightIndex.val = j ∧
      readRow tick (inputs.source true, leftIndex) = some lhs ∧
      readRow tick (inputs.source false, rightIndex) = some rhs ∧
      kernel work inputs.target lhs rhs ∧ work ∈ (waiting (tick + 1)).map (·.work) := by
  obtain ⟨event, left, row, keys, key, sameRows, openRows, report, admitted, work, since, before,
    _, _, receipt, crossing, eligible, queued, decoded, _⟩ :=
    trace.admitted_pair_before_boundary within initial zeros available compatible
  let captured := inputs.cursorOrigin left row admitted.update.opposite_limit
  have run := runs event left row keys key sameRows openRows report admitted since before receipt
  obtain ⟨tick, _, _, _, _, opposite, afterEvent, inTime, _, _, _, _, indexL, indexR, submitted⟩ :=
    run.admitted_pair_is_submitted_at_idle owner (owns · captured) idle receipt.capture rfl
      (show event + 1 ≤ final by omega) (Nat.le_succ _) queued decoded crossing eligible
  obtain ⟨lhs, rhs, kernelWork, readL, readR, job, enqueued⟩ := submitted
  have addressL : (captured.rows opposite).1 = (inputs.source true, (captured.rows opposite).1.2) := by
    cases left <;> rfl
  have addressR : (captured.rows opposite).2 = (inputs.source false, (captured.rows opposite).2.2) := by
    cases left <;> rfl
  exact ⟨tick, _, _, lhs, rhs, kernelWork, by omega, inTime, indexL, indexR, addressL ▸ readL,
    addressR ▸ readR, job, enqueued⟩

end History


section Progress

open RwLog RwLog.Runtime RwLog.Runtime.ScopedEngineCorrect
open RwLog.Optimized (Assignment)
open rwlog_answers (Answer)
open RwLogAnswers.ScopeAssembly (inputRow)
open RuntimeDemand (Key decodeBindings)
open RuntimeRowArena (Captured decode decode_eq meaning)
open RuntimeJoinIndex (NativeHead decodeHead Fits)
open RuntimePublication (FifoBefore ObservesRows ScopedPublicationRun ScopedPublicationQueued)

private theorem checked_row_head_fits {nodes : Slice rwlog_term.view.Node} {names : Nat → Sym}
    {M : Interp} {row : Answer} {slot : Usize} {candidate : Option Usize} {head : NativeHead}
    (captured : Captured nodes names row) (σ : Assignment) (holds : σ ∈ meaning M nodes names row)
    (checked : rwlog_term.view.checked_join_head nodes row.columns.deref slot candidate = .ok head) :
    Fits names head (σ slot.val) := by
  obtain ⟨witness, columns, _⟩ := holds
  have read (index handle : Usize) (stored : row.columns.deref.val[index.val]? = some (slot, handle)) :
      ∃ pat, Runtime.Term.TermAt nodes names row.width.val ⟨handle, 0#usize⟩ pat ∧
        pat.bind witness = σ slot.val := by
    have member : (slot, handle) ∈ row.columns.val := by
      simpa only [Vec.deref, Slice.from_val] using List.mem_of_getElem? stored
    obtain ⟨pat, term⟩ := captured handle (.inl ⟨slot, member⟩)
    refine ⟨pat, term, ?_⟩
    have atColumn := columns (slot.val, decode nodes names row.width.val (RwLogAnswers.ScopeAssembly.localView handle))
      (List.mem_map.mpr ⟨(slot, handle), member, rfl⟩)
    simpa only [decode_eq (view := RwLogAnswers.ScopeAssembly.localView handle) term] using atColumn
  have result := RuntimeJoinIndex.checked_head_fits_spec nodes row.columns.deref names row.width.val slot
    candidate witness (σ slot.val) read
  rw [checked, WP.spec_ok] at result
  exact result

/-- Every common assignment in the two consumed prefixes reaches the
conjunction's retained rows by a finite target-owned drain. The seed
contract is the join kernel's native assembly, solve and reduction handoff. -/
theorem joined_prefixes_at_drain {State Work : Type}
    {inputs : JoinReaders} {read : RuntimeRelay.ReadView State Answer}
    {relay : RuntimeRelay.Effects State Answer} {state : Nat → State}
    {cursor seen : Nat → Bool → Usize} {heads : Bool → Nat → HeadKey}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {consume : Work → Option RowAddress}
    {ticket : Work → Option (JoinOrigin × RuntimeJoinCursor.Cursor × Usize)}
    {start final : Nat} {readRow : Nat → RowAddress → Option Answer}
    {kernel : Work → Usize → Answer → Answer → Prop}
    (trace : JoinHistory inputs read relay state cursor seen heads
      (fun tick => (waiting tick).map (·.work)) offered consume ticket start final)
    (sameBuckets : Bool → HeadKey → Nat → Slice Usize) (openBuckets : Bool → Nat → Slice Usize)
    (runs : ∀ event left row keys key sameRows openRows report admitted, start ≤ event → event < final →
      ArrivalAdmitted inputs left row (seen event) (seen (event + 1)) heads report
        ((waiting (event + 1)).map (·.work)) ticket keys key sameRows openRows admitted →
      JoinRunBefore (inputs.cursorOrigin left row admitted.update.opposite_limit) sameRows openRows
        event final (sameBuckets left key) (openBuckets left) waiting offered ticket readRow kernel)
    (owner : Work → Option Usize)
    (owns : ∀ work captured cursor amount, ticket work = some (captured, cursor, amount) →
      owner work = some captured.target)
    (idle : RuntimeProducer.Owed owner inputs.target (waiting final) none = 0)
    (within : start ≤ final)
    (initial : readerCounts (seen start) = readerCounts (cursor start))
    (zeros : readerCounts (cursor start) = (0, 0))
    (retained : Usize → List Answer) (nodes : Slice rwlog_term.view.Node) (names : Nat → Sym) (M : Interp)
    (capture : ∀ side row, row ∈ retained (inputs.source side) → Captured nodes names row)
    (kept : ∀ tick side index row, start ≤ tick → tick < final →
      readRow tick (inputs.source side, index) = some row →
      (retained (inputs.source side))[index.val]? = some row)
    (slot : Option Usize)
    (headsAt : ∀ side index row, (retained (inputs.source side))[index]? = some row →
      match slot with
      | none => heads side index = .openSlot
      | some slot => ∃ candidate head, heads side index = decodeHead names head ∧
        rwlog_term.view.checked_join_head nodes row.columns.deref slot candidate = .ok head)
    (observed : Nat → Set Assignment)
    (seed : ∀ tick lhs rhs job σ, start < tick → tick < final → kernel job inputs.target lhs rhs →
      job ∈ (waiting (tick + 1)).map (·.work) →
      σ ∈ meaning M nodes names lhs → σ ∈ meaning M nodes names rhs →
      ∃ run : ScopedPublicationRun waiting offered owner inputs.target final σ observed, ∃ atTick,
        tick < atTick ∧ atTick ≤ final ∧
        (ScopedPublicationQueued run.ticket ((waiting atTick).map (·.work)) run.decode σ ∨
          ∃ next ∈ (waiting atTick).map (·.work), run.tracked next))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (σ : Assignment)
    (left : ObservesRows (meaning M nodes names) ((retained (inputs.source true)).take (cursor final true).val) σ)
    (right : ObservesRows (meaning M nodes names) ((retained (inputs.source false)).take (cursor final false).val) σ) :
    σ ∈ observed final := by
  have position side (holds : ObservesRows (meaning M nodes names)
      ((retained (inputs.source side)).take (cursor final side).val) σ) :
      ∃ index row, index < (cursor final side).val ∧
        (retained (inputs.source side))[index]? = some row ∧ σ ∈ meaning M nodes names row := by
    obtain ⟨row, member, valid⟩ := holds
    obtain ⟨index, inside, atRow⟩ := List.getElem_of_mem member
    have indexed : ((retained (inputs.source side)).take (cursor final side).val)[index]? = some row :=
      List.getElem?_eq_some_iff.mpr ⟨inside, atRow⟩
    have bounded : index < (cursor final side).val := by
      simp only [List.length_take] at inside
      omega
    refine ⟨index, row, bounded, ?_, valid⟩
    simpa only [List.getElem?_take, ite_eq_left bounded] using indexed
  obtain ⟨i, lhs, beforeL, storedL, validL⟩ := position true left
  obtain ⟨j, rhs, beforeR, storedR, validR⟩ := position false right
  have compatible : (heads true i).Compatible (heads false j) := by
    have leftHead := headsAt true i lhs storedL
    have rightHead := headsAt false j rhs storedR
    cases slot with
    | none => exact Or.inl leftHead
    | some slot =>
      obtain ⟨_, _, headL, checkedL⟩ := leftHead
      obtain ⟨_, _, headR, checkedR⟩ := rightHead
      rw [headL, headR]
      exact RuntimeJoinIndex.fits_common_compatible
        (checked_row_head_fits (capture true lhs (List.mem_of_getElem? storedL)) σ validL checkedL)
        (checked_row_head_fits (capture false rhs (List.mem_of_getElem? storedR)) σ validR checkedR)
  obtain ⟨tick, indexL, indexR, sentL, sentR, job, since, before, leftIndex, rightIndex,
    readL, readR, matched, queued⟩ :=
    trace.compatible_pair_is_submitted_at_idle sameBuckets openBuckets runs owner owns idle within initial zeros
      ⟨beforeL, beforeR⟩ compatible
  have sameL := kept tick true indexL sentL (by omega) before readL
  have sameR := kept tick false indexR sentR (by omega) before readR
  rw [leftIndex, storedL] at sameL
  rw [rightIndex, storedR] at sameR
  obtain rfl := Option.some.inj sameL
  obtain rfl := Option.some.inj sameR
  obtain ⟨run, atTick, _, byFinal, started⟩ := seed tick lhs rhs job σ since before matched queued validL validR
  exact run.covers_at_drain byFinal started fifo grows idle

open RuntimeComponent (ComponentSeal TableSnapshot registered)
open RuntimeActivation (ActivationAt InstalledAt)
open DemandSemantics (Bindings Narrowed Holds)

private def componentAvailable (tables : TableSnapshot) (checked : Set Usize)
    (demandOf : Usize → Demand) (demand : Demand) : Prop :=
  ∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demandOf id = demand

/-- A checked component supplies exactly the two inputs installed by the
native keyed join. The finite join coverage on those read prefixes yields
the conjunction field of the constant-observation component progress. -/
theorem both_progress_at_component {State Reader : Type}
    {effects : RuntimeActivation.Effects State Reader} {before after : State}
    {tables : TableSnapshot} {marked : Usize → U64} {root target : Usize}
    {stamp : U64} {checked : Set Usize} (sealed : ComponentSeal tables marked root stamp checked)
    (member : target ∈ checked) (openTarget : tables.closed target = false)
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {ground : Usize → Prop} {pc : Usize} {incoming : Key}
    {event : rwlog_graph.activation.Activation} {issued : rwlog_graph.activation.Installed Reader}
    (activated : ActivationAt plan M pattern identify ground pc incoming (.Ok event))
    (installed : InstalledAt effects before target incoming event issued after)
    {lhs rhs : Nat} (instruction : plan.nodes[pc.val]? = some (.both lhs rhs))
    (readerInput : Reader → completion.Input) (demandOf : Usize → Demand)
    (rows : Demand → Assignment → Prop) (retained : Usize → List Answer)
    (nodes : Slice rwlog_term.view.Node) (names : Nat → Sym)
    (lengths : ∀ source, (tables.rows source).val = (retained source).length)
    (denotes : ∀ source σ, rows (demandOf source) σ ↔ ObservesRows (meaning M nodes names) (retained source) σ)
    (project : ∀ left right leftReader rightReader between,
      effects.joinInput before target left true leftReader between →
      effects.joinInput between target right false rightReader after →
      tables.inputs target = (some (readerInput leftReader), some (readerInput rightReader)) ∧
      demandOf (readerInput leftReader).source = ⟨left.instruction.val, decodeBindings identify left.key⟩ ∧
      demandOf (readerInput rightReader).source = ⟨right.instruction.val, decodeBindings identify right.key⟩ ∧
      (tables.rowWork target = 0#usize → ∀ σ,
        ObservesRows (meaning M nodes names) ((retained (readerInput leftReader).source).take
          (tables.cursor (readerInput leftReader)).val) σ →
        ObservesRows (meaning M nodes names) ((retained (readerInput rightReader).source).take
          (tables.cursor (readerInput rightReader)).val) σ →
        rows ⟨pc.val, decodeBindings identify incoming⟩ σ)) :
    EmptyDemand plan M ⟨pc.val, decodeBindings identify incoming⟩ ∨
      ∃ leftFacts rightFacts leftKey rightKey : Bindings,
        Narrowed (decodeBindings identify incoming) rightFacts leftKey ∧
        Narrowed (decodeBindings identify incoming) leftFacts rightKey ∧
        (∀ depth σ, plan.DerivesWithin M depth lhs σ → Holds leftFacts σ) ∧
        (∀ depth σ, plan.DerivesWithin M depth rhs σ → Holds rightFacts σ) ∧
        componentAvailable tables checked demandOf ⟨lhs, leftKey⟩ ∧
        componentAvailable tables checked demandOf ⟨rhs, rightKey⟩ ∧
        ∀ _earlier : Nat, ∃ _later : Nat, ∀ σ, rows ⟨lhs, leftKey⟩ σ →
          rows ⟨rhs, rightKey⟩ σ → rows ⟨pc.val, decodeBindings identify incoming⟩ σ := by
  cases event with
  | Empty => exact Or.inl activated
  | Unit | Equation _ _ | Domain _ => simp [ActivationAt, instruction] at activated
  | Subscribe first second =>
    cases second with
    | none => cases route : first.route <;> simp [ActivationAt, instruction, route] at activated
    | some second => simp [ActivationAt, instruction] at activated
  | Join left right =>
    have same := Option.some.inj (activated.1.symm.trans instruction)
    injection same with leftPc rightPc
    subst lhs
    subst rhs
    cases issued with
    | Independent | Forward _ _ => exact installed.elim
    | Join leftReader rightReader =>
      obtain ⟨between, installedL, installedR⟩ := installed
      obtain ⟨layout, keyL, keyR, covered⟩ := project left right leftReader rightReader between installedL installedR
      obtain ⟨finishedL, borderL⟩ := (sealed.readers target member openTarget).2 (readerInput leftReader)
        (by simp [registered, layout])
      obtain ⟨finishedR, borderR⟩ := (sealed.readers target member openTarget).2 (readerInput rightReader)
        (by simp [registered, layout])
      refine RuntimeRoutes.pair_progress_of_service plan M identify ground (componentAvailable tables checked demandOf)
        (fun _ => rows) pc.val left.instruction.val right.instruction.val incoming
        (some (left.key, right.key)) activated.2 ?_
      intro l r equal
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal).symm
      refine ⟨⟨_, borderL.symm, keyL⟩, ⟨_, borderR.symm, keyR⟩, fun _ => ⟨0, ?_⟩⟩
      intro σ holdsL holdsR
      have receivedL := (denotes (readerInput leftReader).source σ).mp (keyL.symm ▸ holdsL)
      have receivedR := (denotes (readerInput rightReader).source σ).mp (keyR.symm ▸ holdsR)
      exact covered (sealed.idle target member) σ
        (by simpa only [finishedL.1, lengths, List.take_length] using receivedL)
        (by simpa only [finishedR.1, lengths, List.take_length] using receivedR)

/-- A local early seal with an empty exact input makes the keyed
conjunction empty, without using a frontier for the other operand. -/
theorem joined_empty_input {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {valid : Usize → Prop} {pc left right : Nat} {incoming leftKey rightKey : Key}
    (routed : RuntimeRoutes.PairAt plan M identify valid pc left right incoming (some (leftKey, rightKey)))
    (rows : Demand → Assignment → Prop)
    (empty :
      (∃ delivered, RuntimeCompletion.InputAt (rows ⟨left, decodeBindings identify leftKey⟩) delivered
          .Empty ∧ Saved (plan := plan) (M := M) ⟨left, decodeBindings identify leftKey⟩ (fun _ => rows)) ∨
      (∃ delivered, RuntimeCompletion.InputAt (rows ⟨right, decodeBindings identify rightKey⟩) delivered
          .Empty ∧ Saved (plan := plan) (M := M) ⟨right, decodeBindings identify rightKey⟩ (fun _ => rows))) :
    EmptyDemand plan M ⟨pc, decodeBindings identify incoming⟩ := by
  intro depth σ allowed
  obtain ⟨lhs, rhs⟩ := (routed.2.2.2.2.2 depth σ).mp allowed
  rcases empty with ⟨_, input, _, exactRows⟩ | ⟨_, input, _, exactRows⟩
  · have impossible := exactRows depth σ lhs
    exact (input.empty rfl ▸ impossible : σ ∈ (∅ : Set Assignment))
  · have impossible := exactRows depth σ rhs
    exact (input.empty rfl ▸ impossible : σ ∈ (∅ : Set Assignment))

end Progress

end RwLogVerified.RuntimeJoinService
