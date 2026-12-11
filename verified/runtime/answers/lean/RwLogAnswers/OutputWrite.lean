import RwLogAnswers.RowReadback
import RwLogAnswers.JoinAssembly

/-! Concrete output writes used by the readback sink. The hash set is
modeled by exact set insertion and the buffers by their retained cells. -/

namespace RwLogAnswers.OutputWrite

open Aeneas Aeneas.Std Result rwlog_answers alloc.vec
open JoinAssembly (NativeAnswer Reserves push_spec)
open RowReadback (nativeRecorded WriteAt SinkAt)
open ReadbackFlow (IfOk)

def IndexAt {Index : Type} (native : assemble.ConstraintIndex Index) (entries : Index → Set Usize) : Prop :=
  ∀ before value, native.insert_constraint before value ⦃ (inserted, after) =>
    IfOk inserted fun fresh =>
      (fresh = true ↔ value ∉ entries before) ∧ entries after = insert value (entries before) ⦄

theorem write_column_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (row : NativeAnswer) (slot value visible : Usize) :
    assemble.write_column native row slot value visible ⦃ (result, after) =>
      IfOk result fun _ =>
        WriteAt (.Column slot) value visible.val (nativeRecorded row) (nativeRecorded after) ∧ after.width = row.width ⦄ := by
  unfold assemble.write_column
  step with push_spec native law row.columns (slot, value) as ⟨result, columns, written⟩
  cases result with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk, WP.spec_ok]
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok, IfOk]
    exact ⟨⟨written, rfl, rfl⟩, rfl⟩

theorem write_constraint_spec {Space Index : Type}
    (native : assemble.Reserve Space) (law : Reserves native)
    (indexed : assemble.ConstraintIndex Index) (entries : Index → Set Usize)
    (indexLaw : IndexAt indexed entries) (row : NativeAnswer) (seen : Index) (value : Usize)
    (covers : ∀ term, term ∈ entries seen ↔ term ∈ row.constraints.val) :
    assemble.write_constraint native indexed row seen value ⦃ (result, after, next) =>
      IfOk result fun _ =>
        WriteAt .Constraint value row.visible_width.val (nativeRecorded row) (nativeRecorded after) ∧
        after.width = row.width ∧ ∀ term, term ∈ entries next ↔ term ∈ after.constraints.val ⦄ := by
  unfold assemble.write_constraint
  step with indexLaw seen value as ⟨result, updated, stored⟩
  cases result with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk, WP.spec_ok]
  | Ok fresh =>
    obtain ⟨first, inserted⟩ := stored
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases fresh with
    | false =>
      have already : value ∈ row.constraints.val := by
        by_contra absent
        exact Bool.noConfusion (first.mpr fun checked => absent ((covers value).mp checked))
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok, IfOk]
      refine ⟨⟨rfl, rfl, ?_⟩, rfl, ?_⟩
      · simp [nativeRecorded, already]
      · intro term
        rw [inserted, Set.mem_insert_iff, covers]
        exact ⟨fun found => found.elim (fun equal => equal.symm ▸ already) id, Or.inr⟩
    | true =>
      have absent : value ∉ row.constraints.val := fun kept => first.mp rfl ((covers value).mpr kept)
      simp only [ite_true]
      step with push_spec native law row.constraints value as ⟨result, constraints, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk, WP.spec_ok]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok, IfOk]
        refine ⟨⟨rfl, rfl, ?_⟩, rfl, ?_⟩
        · change constraints.val = row.constraints.val ++ if value ∈ row.constraints.val then [] else [value]
          simpa [absent] using written
        · intro term
          change term ∈ entries updated ↔ term ∈ constraints.val
          rw [inserted, Set.mem_insert_iff, covers, show constraints.val = _ from written,
            List.mem_append, List.mem_singleton]
          exact or_comm

theorem finish_row_spec (row : NativeAnswer) (width : Usize) :
    assemble.finish_row row width ⦃ (answer, reset) =>
      (nativeRecorded answer, answer.width.val) = (nativeRecorded row, width.val) ∧
        reset.width = 0#usize ∧ reset.visible_width = 0#usize ∧
        reset.columns.val = [] ∧ reset.constraints.val = [] ⦄ := by
  simp [assemble.finish_row, Answer.unit, nativeRecorded, Vec.new, WP.spec_ok]

structure OutputFields (State Index : Type) where
  answer : State → NativeAnswer
  seen : State → Index
  allocated : State → Usize
  install : State → NativeAnswer → Index → State
  installedAnswer : ∀ state row index, answer (install state row index) = row
  installedIndex : ∀ state row index, seen (install state row index) = index
  installedAllocation : ∀ state row index, allocated (install state row index) = allocated state

def Indexed {State Index : Type} (fields : OutputFields State Index) (entries : Index → Set Usize)
    (state : State) : Prop :=
  ∀ handle, handle ∈ entries (fields.seen state) ↔ handle ∈ (fields.answer state).constraints.val

structure Writes {State Index Space K : Type} (fields : OutputFields State Index)
    (reserve : assemble.Reserve Space) (index : assemble.ConstraintIndex Index)
    (native : readback.RowSink State K NativeAnswer) : Prop where
  column : ∀ state slot handle, native.column state slot handle = do
    let (result, answer) ← assemble.write_column reserve (fields.answer state) slot handle (fields.allocated state)
    ok (result, fields.install state answer (fields.seen state))
  constraint : ∀ state handle, native.constraint state handle = do
    let (result, answer, seen) ← assemble.write_constraint reserve index (fields.answer state) (fields.seen state) handle
    ok (result, fields.install state answer seen)
  finish : ∀ state, native.finish state = do
    let (result, reset) ← assemble.finish_row (fields.answer state) (fields.allocated state)
    ok (result, fields.install state reset (fields.seen state))

/-- The live answer and its duplicate index satisfy the sink contract
until the finished row is taken out of the job. -/
theorem sink_at {State Index Space K : Type} (fields : OutputFields State Index)
    (reserve : assemble.Reserve Space) (reserves : Reserves reserve)
    (index : assemble.ConstraintIndex Index) (entries : Index → Set Usize)
    (indexLaw : IndexAt index entries) (native : readback.RowSink State K NativeAnswer)
    (uses : Writes fields reserve index native)
    (reified : State → K → Usize → Prop)
    (reify : ∀ state root, native.reify state root ⦃ (result, next) =>
      IfOk result fun value => fields.answer next = fields.answer state ∧ fields.seen next = fields.seen state ∧
        (fields.allocated state).val ≤ (fields.allocated next).val ∧
        ∀ handle, value = some handle → reified next root handle ⦄) :
    SinkAt native (nativeRecorded ∘ fields.answer) (fun state => (fields.allocated state).val)
      reified (fun row => (nativeRecorded row, row.width.val)) (Indexed fields entries) := by
  constructor
  · intro state root live
    refine WP.spec_mono (reify state root) ?_
    rintro ⟨out, next⟩ checked
    cases out with
    | Err => trivial
    | Ok result =>
      obtain ⟨sameRow, sameIndex, grows, returned⟩ := checked
      refine ⟨?_, congrArg nativeRecorded sameRow, grows, returned⟩
      simpa only [Indexed, sameRow, sameIndex] using live
  · intro state slot handle live
    rw [uses.column]
    step with write_column_spec reserve reserves (fields.answer state) slot handle (fields.allocated state)
      as ⟨out, answer, checked⟩
    cases out with
    | Err => trivial
    | Ok result =>
      obtain ⟨wrote, _⟩ := checked
      refine ⟨?_, congrArg UScalar.val (fields.installedAllocation ..), ?_⟩
      · have same : answer.constraints.val = (fields.answer state).constraints.val := wrote.2.1
        intro term
        simpa only [fields.installedAnswer, fields.installedIndex, same] using live term
      · simpa only [Function.comp_apply, fields.installedAnswer] using wrote
  · intro state handle live
    rw [uses.constraint]
    step with write_constraint_spec reserve reserves index entries indexLaw
      (fields.answer state) (fields.seen state) handle live as ⟨out, answer, seen, checked⟩
    cases out with
    | Err => trivial
    | Ok result =>
      obtain ⟨wrote, _, lives⟩ := checked
      refine ⟨?_, congrArg UScalar.val (fields.installedAllocation ..), ?_⟩
      · simpa only [Indexed, fields.installedAnswer, fields.installedIndex] using lives
      · simpa only [Function.comp_apply, fields.installedAnswer, WriteAt] using wrote
  · intro state _
    rw [uses.finish]
    refine WP.spec_bind (finish_row_spec (fields.answer state) (fields.allocated state)) ?_
    rintro ⟨answer, reset⟩ checked
    exact (WP.spec_ok _).mpr checked.1

end RwLogAnswers.OutputWrite
