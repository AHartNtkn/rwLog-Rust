import RwLogVerified.RuntimeConsume

/-! The live join cursor reads its frozen pair, submits the matcher,
and resumes only when another pair remains. -/

namespace RwLogVerified.RuntimeJoinService

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeJoinIndex (ArrivalHostAt ArrivalView)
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

/-- The bound check precedes the only slice access. A present head
therefore gives room for the subsequent one-position increment. -/
private theorem checked_head (rows : Slice Usize) (range : candidates.Interval) (fits : range.end.val ≤ rows.val.length) :
    candidates.head rows range ⦃ out => out.isSome → range.next.val < range.end.val ⦄ := by
  unfold candidates.head
  split
  · have unread : range.next.val < range.end.val := by scalar_tac
    step with Slice.index_usize_spec rows range.next (unread.trans_le fits) as ⟨_, _⟩
    exact fun _ => unread
  · exact (WP.spec_ok _).mpr (by simp)

/-- Native bounds and head checks make stepping total even on a
malformed cursor. The Invalid result is handled by the service. -/
private theorem cursor_step_total (cursor : candidates.Cursor) (sameRows openRows : Slice Usize) :
    candidates.step cursor sameRows openRows ⦃ out => candidates.step cursor sameRows openRows = .ok out ⦄ := by
  have total : candidates.step cursor sameRows openRows ⦃ _ => True ⦄ := by
    cases cursor with
    | All range =>
      simp only [candidates.step]
      split
      · exact (WP.spec_ok _).mpr trivial
      · split
        · exact (WP.spec_ok _).mpr trivial
        · have unread : range.next.val < range.end.val := by scalar_tac
          step with Usize.add_spec (x := range.next) (y := 1#usize) (by scalar_tac)
    | Matching same opened =>
      by_cases sOrder : same.next > same.end
      · simp [candidates.step, sOrder, WP.spec_ok]
      by_cases sBound : same.end > Slice.len sameRows
      · simp [candidates.step, sOrder, sBound, WP.spec_ok]
      by_cases oOrder : opened.next > opened.end
      · simp [candidates.step, sOrder, sBound, oOrder, WP.spec_ok]
      by_cases oBound : opened.end > Slice.len openRows
      · simp [candidates.step, sOrder, sBound, oOrder, oBound, WP.spec_ok]
      simp only [candidates.step, ite_eq_right sOrder, ite_eq_right sBound, ite_eq_right oOrder, ite_eq_right oBound]
      have sameFits : same.end.val ≤ sameRows.val.length := by scalar_tac
      have openFits : opened.end.val ≤ openRows.val.length := by scalar_tac
      step with checked_head sameRows same sameFits as ⟨a, left⟩
      step with checked_head openRows opened openFits as ⟨b, right⟩
      cases a with
      | none =>
        cases b with
        | none => exact (WP.spec_ok _).mpr trivial
        | some _ =>
          have unread := right rfl
          step with Usize.add_spec (x := opened.next) (y := 1#usize) (by scalar_tac)
      | some a =>
        have unreadLeft := left rfl
        cases b with
        | none => step with Usize.add_spec (x := same.next) (y := 1#usize) (by scalar_tac)
        | some b =>
          have unreadRight := right rfl
          change (if a = b then _ else _) ⦃ _ => True ⦄
          split
          · exact (WP.spec_ok _).mpr trivial
          · split
            · step with Usize.add_spec (x := same.next) (y := 1#usize) (by scalar_tac)
            · step with Usize.add_spec (x := opened.next) (y := 1#usize) (by scalar_tac)
  cases run : candidates.step cursor sameRows openRows using Result.cases with
  | ret out => exact (WP.spec_ok _).mpr rfl
  | vis effect next => exact ((WP.spec_vis _ _).mp (run ▸ total)).elim
  | div => exact (WP.spec_div.mp (run ▸ total)).elim

private theorem cursor_empty_total (cursor : candidates.Cursor) : candidates.is_empty cursor ⦃ _ => True ⦄ := by
  cases cursor with
  | All => exact (WP.spec_ok _).mpr trivial
  | Matching =>
    simp only [candidates.is_empty]
    split <;> exact (WP.spec_ok _).mpr trivial

/-- Every mutating callback contributes a host-state transition even if
it returns a native error to the pair service. -/
structure PairFrames {Host Key Row Error : Type} (arrival : candidates.ArrivalSink Host Key Error)
    (native : candidates.PairSink Host Key Row Error) (frame : Host → Host → Prop) : Prop where
  record : ∀ state due, native.record_pairs state due ⦃ after => frame state after ⦄
  submit : ∀ state target lhs rhs, native.submit_match state target lhs rhs ⦃ out => frame state out.2 ⦄
  enqueue : ∀ state work, arrival.enqueue_pairs state work ⦃ out => frame state out.2 ⦄

private theorem trivial_pair_frames {Host Key Row Error : Type}
    {arrival : candidates.ArrivalSink Host Key Error} {native : candidates.PairSink Host Key Row Error}
    {queue : ArrivalView Host Key} {view : PairView Host Key Row}
    (queueLaw : ArrivalHostAt arrival queue) (law : PairHostAt native view queue) :
    PairFrames arrival native (fun _ _ => True) where
  record := fun state due => WP.spec_mono (law.record state due) (fun _ _ => trivial)
  submit := fun state target lhs rhs => WP.spec_mono (law.submit state target lhs rhs) (fun _ _ => trivial)
  enqueue := fun state work => WP.spec_mono (queueLaw.enqueue state work) (fun _ _ => trivial)

/-- The precise candidate and operand payloads at the native matcher call.
The cursor count and outstanding pair debt passed their checked decrements. -/
def PairMatchAt {Host Key Row : Type} (view : PairView Host Key Row) (queue : ArrivalView Host Key)
    (state : Host) (work : candidates.JoinWork Key) (lhs rhs : Row) : Prop :=
  let buckets := liveBuckets view state work
  ∃ opposite next, ∃ count due : Usize,
    candidates.step work.frozen.cursor buckets.1 buckets.2 = .ok (.Row opposite next) ∧
    opposite.val < work.opposite_limit.val ∧ count.val + 1 = work.frozen.count.val ∧
    due.val + 1 = (queue.pairs state).val ∧
    view.row state (nativeRows work opposite).1 = some lhs ∧ view.row state (nativeRows work opposite).2 = some rhs

/-- Bind the matcher frame to native cursor selection and the original
operands, even if rescheduling the cursor later refuses. -/
structure PairFramesFor {Host Key Row Error : Type} (arrival : candidates.ArrivalSink Host Key Error)
    (native : candidates.PairSink Host Key Row Error) (queue : ArrivalView Host Key) (view : PairView Host Key Row)
    (frame recordFrame : Host → Host → Prop) (state : Host) (work : candidates.JoinWork Key) : Prop where
  record : ∀ due, native.record_pairs state due ⦃ after => frame state after ∧ recordFrame state after ⦄
  submit : ∀ recorded lhs rhs, PairMatchAt view queue state work lhs rhs → recordFrame state recorded →
    native.submit_match recorded work.arrival.target lhs rhs ⦃ out => frame recorded out.2 ⦄
  enqueue : ∀ state work, arrival.enqueue_pairs state work ⦃ out => frame state out.2 ⦄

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
/-- A pair service composes all callback effects, even when its matcher
or the optional requeue fails after the pair debt was written. -/
theorem service_pair_with_candidate_frame_spec {Host Key Row Error : Type}
    (copyKey : core.marker.Copy Key) (copyError : core.marker.Copy Error)
    (arrival : candidates.ArrivalSink Host Key Error) (native : candidates.PairSink Host Key Row Error)
    (queue : ArrivalView Host Key) (view : PairView Host Key Row)
    (queueLaw : ArrivalHostAt arrival queue) (law : PairHostAt native view queue)
    (frame : Host → Host → Prop) (frameRefl : ∀ state, frame state state)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (state : Host) (work : candidates.JoinWork Key) (invalid : Error) (recordFrame : Host → Host → Prop)
    (frames : PairFramesFor arrival native queue view frame recordFrame state work) :
    candidates.service_pair copyKey copyError arrival native state work invalid ⦃ (result, after) =>
      frame state after ∧ OnSuccess result (fun joined => PairServiced view queue state work joined after) ⦄ := by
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
  step with cursor_step_total work.frozen.cursor buckets.1 buckets.2 as ⟨result, actual⟩
  cases result with
  | Invalid | Finished => exact (WP.spec_ok _).mpr ⟨frameRefl state, trivial⟩
  | Row opposite next =>
    change (if opposite ≥ work.opposite_limit then _ else _) ⦃ (result, after) =>
      frame state after ∧ OnSuccess result (fun joined => PairServiced view queue state work joined after) ⦄
    split
    · exact (WP.spec_ok _).mpr ⟨frameRefl state, trivial⟩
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
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, frameRefl]
      | some lhs =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with law.row state (nativeRows work opposite).2 as ⟨second, rightRow⟩
        cases second with
        | none =>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, frameRefl]
        | some rhs =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          step with checked_decrement work.frozen.count as ⟨reduced, paid⟩
          cases reduced with
          | none =>
            simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, frameRefl]
          | some count =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            step with cursor_empty_total next as ⟨empty⟩
            split
            · exact (WP.spec_ok _).mpr ⟨frameRefl state, trivial⟩
            · step with queueLaw.pairs state as ⟨debt, exactDebt⟩
              subst debt
              step with checked_decrement (queue.pairs state) as ⟨debited, accounted⟩
              cases debited with
              | none =>
                simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, frameRefl]
              | some due =>
                simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                have exactPair : PairMatchAt view queue state work lhs rhs :=
                  ⟨opposite, next, count, due, actual, indexFits, paid count rfl, accounted due rfl,
                    leftRow.symm, rightRow.symm⟩
                step with WP.spec_and (frames.record due) (law.record state due) as
                  ⟨recorded, recordedFrame, recordPhase, wrote, paidDebt⟩
                step with WP.spec_and (frames.submit recorded lhs rhs exactPair recordPhase)
                  (law.submit recorded work.arrival.target lhs rhs) as
                  ⟨submittedResult, submitted, submittedFrame, launched⟩
                have paidAndSubmitted := frameTrans recordedFrame submittedFrame
                cases submittedResult with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, paidAndSubmitted]
                | Ok done =>
                  simp only [Std.bind_ok]
                  by_cases finished : count = 0#usize
                  · have noMore : (count != 0#usize) = false := by simp [finished]
                    simp only [noMore, Bool.false_eq_true, ite_false, WP.spec_ok, OnSuccess]
                    exact ⟨paidAndSubmitted, opposite, next, count, due, lhs, rhs, recorded, submitted, actual, indexFits,
                      paid count rfl, accounted due rfl, leftRow.symm, rightRow.symm, wrote, launched.1,
                      launched.2.trans paidDebt, rfl, by simp [finished]⟩
                  · have more : (count != 0#usize) = true := bne_iff_ne.mpr finished
                    simp only [more, ite_true]
                    step with WP.spec_and (frames.enqueue submitted { work with frozen := ⟨next, count⟩ })
                      (queueLaw.enqueue submitted { work with frozen := ⟨next, count⟩ }) as
                      ⟨result, after, queuedFrame, waiting⟩
                    have composed := frameTrans paidAndSubmitted queuedFrame
                    cases result with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
                    | Ok done =>
                      simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
                      exact ⟨composed, opposite, next, count, due, lhs, rhs, recorded, submitted, actual, indexFits,
                        paid count rfl, accounted due rfl, leftRow.symm, rightRow.symm, wrote, launched.1,
                        waiting.2.2.trans (launched.2.trans paidDebt), rfl,
                        by simpa only [ite_eq_right finished] using waiting.1⟩

/-- All pair callback effects compose, including errors after admission. -/
theorem service_pair_with_frame_spec {Host Key Row Error : Type}
    (copyKey : core.marker.Copy Key) (copyError : core.marker.Copy Error)
    (arrival : candidates.ArrivalSink Host Key Error) (native : candidates.PairSink Host Key Row Error)
    (queue : ArrivalView Host Key) (view : PairView Host Key Row)
    (queueLaw : ArrivalHostAt arrival queue) (law : PairHostAt native view queue)
    (frame : Host → Host → Prop) (frameRefl : ∀ state, frame state state)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (frames : PairFrames arrival native frame) (state : Host) (work : candidates.JoinWork Key) (invalid : Error) :
    candidates.service_pair copyKey copyError arrival native state work invalid ⦃ (result, after) =>
      frame state after ∧ OnSuccess result (fun joined => PairServiced view queue state work joined after) ⦄ :=
  service_pair_with_candidate_frame_spec copyKey copyError arrival native queue view queueLaw law frame frameRefl
    frameTrans state work invalid (fun _ _ => True)
    ⟨fun due => WP.spec_mono (frames.record state due) (fun _ checked => ⟨checked, trivial⟩),
      fun recorded lhs rhs _ _ => frames.submit recorded work.arrival.target lhs rhs, frames.enqueue⟩

/-- The live pair offer reads both retained operands, pays exactly one
pair, submits the matcher and keeps the exact remaining frozen cursor. -/
theorem service_pair_spec {Host Key Row Error : Type}
    (copyKey : core.marker.Copy Key) (copyError : core.marker.Copy Error)
    (arrival : candidates.ArrivalSink Host Key Error) (native : candidates.PairSink Host Key Row Error)
    (queue : ArrivalView Host Key) (view : PairView Host Key Row)
    (queueLaw : ArrivalHostAt arrival queue) (law : PairHostAt native view queue)
    (state : Host) (work : candidates.JoinWork Key) (invalid : Error)
    (_safe : RuntimeJoinCursor.valid (liveBuckets view state work).1.val
      (liveBuckets view state work).2.val work.frozen.cursor) :
    candidates.service_pair copyKey copyError arrival native state work invalid ⦃ (result, after) =>
      OnSuccess result fun joined => PairServiced view queue state work joined after ⦄ :=
  WP.spec_mono
    (service_pair_with_frame_spec copyKey copyError arrival native queue view queueLaw law (fun _ _ => True)
      (fun _ => trivial) (by intros; trivial) (trivial_pair_frames queueLaw law) state work invalid)
    (fun _ receipt => receipt.2)

end RwLogVerified.RuntimeJoinService

namespace RwLogVerified.RuntimePair

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeConsume (Frame KernelDelta NoReduction OwnedFields PublishDelta StableFields StorageAt Work)
open RuntimeJoinIndex (ArrivalHostAt ArrivalView)
open RuntimeJoinService (PairHostAt PairFrames PairMatchAt PairServiced PairView
  service_pair_with_candidate_frame_spec service_pair_with_frame_spec)
open RuntimeProducer (ServiceView)
open RuntimeRelay (OnSuccess)
open queue (Ticketed)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row}

/-- The stored pair names the target's two installed inputs in the
orientation from which this delivery arrived. An absent or non-join
table has no such pair of inputs. -/
def SourcesAt (inputs : Option (Usize × Usize)) (arrival : candidates.JoinArrival) : Prop :=
  match inputs with
  | none => False
  | some (left, right) =>
    let (source, opposite) := if arrival.left then (left, right) else (right, left)
    arrival.source = source ∧ arrival.opposite = opposite

/-- The pair-service ports read the existing inputs and row payloads.
Recording pair debt keeps producer charges fixed. Both queued successors
use the shared producer admission and leave retained rows unchanged. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) (rows : S → List Row)
    (storage : StorageAt service pending) where
  copyKey : core.marker.Copy Key
  copyError : core.marker.Copy Error
  arrival : candidates.ArrivalSink S Key Error
  native : candidates.PairSink S Key Row Error
  queue : ArrivalView S Key
  view : PairView S Key Row
  queueLaw : ArrivalHostAt arrival queue
  pairLaw : PairHostAt native view queue
  inputs : S → Usize → Option (Usize × Usize)
  joinJob : Row → Row → Job
  invalid : Error
  effect : candidates.Joined → Effect
  record : ∀ before due, native.record_pairs before due ⦃ after =>
    StableFields service pending first allocated rows before after ⦄
  submit : ∀ before target lhs rhs, native.submit_match before target lhs rhs ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_kernel storage.fifo target (joinJob lhs rhs) false
      (storage.cell before target) (storage.debt before) (storage.storage before)
      (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after,
          storage.probe after, allocated after) ⦄
  enqueue : ∀ before work, arrival.enqueue_pairs before work ⦃ (_, after) =>
    storage.ResumeAt first allocated rows before after work.arrival.target (.Join work) ⦄
  dispatched : ∀ before work result after, service.dispatched before (.Join work) result after →
    (SourcesAt (inputs before work.arrival.target) work.arrival →
      ∃ reply, candidates.service_pair copyKey copyError arrival native before work invalid = .ok (reply, after) ∧
        result = match reply with | .Ok joined => .Ok (effect joined) | .Err error => .Err error) ∧
    (¬ SourcesAt (inputs before work.arrival.target) work.arrival → result = .Err invalid ∧ after = before)

private theorem Readout.frames {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage) :
    PairFrames readout.arrival readout.native (fun before after =>
      Frame service pending first allocated rows before after ∧
        PublishDelta (pending before) (pending after) (fun _ _ => False) ∧
        NoReduction (pending before) (pending after) ∧ RuntimeConsume.QuietQueue (pending before) (pending after)) where
  record := fun before due => WP.spec_mono (readout.record before due) fun _ fields =>
    ⟨fields.frame, .stable fields.pending, .stable fields.pending, .same fields.pending⟩
  submit := fun before target lhs rhs => by
    apply WP.spec_mono (readout.submit before target lhs rhs)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact ⟨storage.started_kernel fields called, storage.kernel_publish_delta called,
      NoReduction.of_exact (storage.kernel_tickets called) (by nofun), storage.kernel_quiet called⟩
  enqueue := fun before work => WP.spec_mono (readout.enqueue before work) fun _ call =>
    ⟨storage.resumed rfl call, storage.resumed_publish_delta call (by nofun), call.newTickets (by nofun), call.quiet (by nofun)⟩

private theorem Readout.service_frame {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage) (before : S) (work : candidates.JoinWork Key) :
    candidates.service_pair readout.copyKey readout.copyError readout.arrival readout.native before work
      readout.invalid ⦃ (reply, after) =>
        (Frame service pending first allocated rows before after ∧
          PublishDelta (pending before) (pending after) (fun _ _ => False) ∧ NoReduction (pending before) (pending after) ∧ RuntimeConsume.QuietQueue (pending before) (pending after)) ∧
          OnSuccess reply (fun joined => PairServiced readout.view readout.queue before work joined after) ⦄ :=
  service_pair_with_frame_spec readout.copyKey readout.copyError readout.arrival readout.native readout.queue
    readout.view readout.queueLaw readout.pairLaw _
    (fun _ => ⟨⟨.refl, rfl⟩, .stable rfl, .stable rfl, .same rfl⟩) (by
      intro _ _ _ a b
      exact ⟨⟨a.1.1.trans b.1.1, b.1.2.trans a.1.2⟩, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.trans b.2.2.2⟩)
    readout.frames before work readout.invalid

/-- The actual pair handler returns the complete agenda trace on every
native result, with the retained-pair receipt on success. -/
theorem Readout.service_spec {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage) (before : S) (work : candidates.JoinWork Key) :
    candidates.service_pair readout.copyKey readout.copyError readout.arrival readout.native before work
      readout.invalid ⦃ (reply, after) =>
        Frame service pending first allocated rows before after ∧
          OnSuccess reply (fun joined => PairServiced readout.view readout.queue before work joined after) ⦄ :=
  WP.spec_mono (readout.service_frame before work) (fun _ framed => ⟨framed.1.1, framed.2⟩)

private theorem Readout.join_frame {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    Frame service pending first allocated rows before after ∧
      PublishDelta (pending before) (pending after) (fun _ _ => False) ∧ NoReduction (pending before) (pending after) ∧ RuntimeConsume.QuietQueue (pending before) (pending after) := by
  have routes := readout.dispatched before work result after dispatched
  by_cases valid : SourcesAt (readout.inputs before work.arrival.target) work.arrival
  · obtain ⟨_, called, _⟩ := routes.1 valid
    have executed := readout.service_frame before work
    rw [called, WP.spec_ok] at executed
    exact executed.1
  · obtain ⟨_, rfl⟩ := routes.2 valid
    exact ⟨⟨.refl, rfl⟩, .stable rfl, .stable rfl, .same rfl⟩

/-- A rejected source guard writes nothing. Admitted source addresses run
the same native pair handler and retain its exact agenda transitions. -/
theorem Readout.join_steps {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    Frame service pending first allocated rows before after :=
  (readout.join_frame dispatched).1

/-- The cursor can submit a matcher and requeue a join. Neither admission
introduces a publication ticket, even on a late refusal. -/
theorem Readout.join_no_publications {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) :=
  (readout.join_frame dispatched).2.1

/-- A pair dispatch admits only its matcher and optional join continuation.
Failures preserve the same reduction-ticket frame. -/
theorem Readout.join_no_reductions {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    NoReduction (pending before) (pending after) :=
  (readout.join_frame dispatched).2.2.1

theorem Readout.join_quiet_queue {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    RuntimeConsume.QuietQueue (pending before) (pending after) :=
  (readout.join_frame dispatched).2.2.2

/-- A newly queued matcher names the original join and its actual two
retained operands, in installed left/right orientation. -/
def Readout.JoinKernelOrigin {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    (before : S) (work : candidates.JoinWork Key) (ticket : Ticketed (Work Job Row Reduce Key)) : Prop :=
  SourcesAt (readout.inputs before work.arrival.target) work.arrival ∧
    ∃ lhs rhs, PairMatchAt readout.view readout.queue before work lhs rhs ∧
      ticket = ⟨allocated before, .Kernel work.arrival.target (allocated before) (readout.joinJob lhs rhs) false⟩

/-- The native matcher admission uses precisely the cursor-selected pair.
An invalid source guard admits nothing. A later enqueue error retains the
matcher provenance already established by the submit callback. -/
theorem Readout.join_kernel_tickets {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {work : candidates.JoinWork Key} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Join work) result after) :
    KernelDelta (pending before) (pending after) (readout.JoinKernelOrigin before work) := by
  have routes := readout.dispatched before work result after dispatched
  by_cases valid : SourcesAt (readout.inputs before work.arrival.target) work.arrival
  · obtain ⟨_, called, _⟩ := routes.1 valid
    have executed := service_pair_with_candidate_frame_spec readout.copyKey readout.copyError readout.arrival
      readout.native readout.queue readout.view readout.queueLaw readout.pairLaw
      (fun prior after => KernelDelta (pending prior) (pending after) (readout.JoinKernelOrigin before work))
      (fun _ => RuntimeQueue.NewTickets.stable rfl) (fun _ _ _ early late => RuntimeQueue.NewTickets.trans early late)
      before work readout.invalid
      (fun prior after => allocated after = allocated prior) (by
        refine ⟨?_, ?_, ?_⟩
        · intro due
          exact WP.spec_mono (readout.record before due) fun _ fields =>
            ⟨RuntimeQueue.NewTickets.stable fields.pending, fields.allocated⟩
        · intro recorded lhs rhs matched frontier
          apply WP.spec_mono (readout.submit recorded work.arrival.target lhs rhs)
          rintro ⟨_, submitted⟩ ⟨_, _, started⟩
          exact (storage.kernel_tickets started).mono (fun ticket admitted _ =>
            ⟨valid, lhs, rhs, matched, by simpa only [frontier] using admitted⟩)
        · intro prior next
          apply WP.spec_mono (readout.enqueue prior next)
          intro _ call
          exact (storage.resumed_no_kernels call (by nofun)).mono (fun _ forbidden kernel => (forbidden kernel).elim))
    rw [called, WP.spec_ok] at executed
    exact executed.1
  · obtain ⟨_, rfl⟩ := routes.2 valid
    exact .stable rfl

end RwLogVerified.RuntimePair
