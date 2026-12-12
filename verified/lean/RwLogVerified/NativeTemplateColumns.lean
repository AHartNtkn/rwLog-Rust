import RwLogVerified.NativeTemplateSlots

/-! The native template drains exactly its recorded source-local columns. -/

namespace RwLogVerified.NativeTemplateColumns

open Aeneas Aeneas.Std Result rwlog_native_answers
open RwLog (Pat Sym)
open NativeTemplateSlots (slots)

abbrev Slot := Usize × Usize

def column (slot : Slot) : Usize × rwlog_native_answers.rwlog_term.view.View := (slot.1, ⟨slot.2, 0#usize⟩)

private noncomputable abbrev locals := TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals

private theorem next_local (state : TemplateSlots) :
    TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals.next_local state = .ok (state.ordered.head?, { state with ordered := state.ordered.tail }) := by
  cases state with
  | mk seen ordered =>
    cases ordered <;> simp [TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals.next_local,
      alloc.collections.binary_heap.BinaryHeap.pop, StdStorage.removeFirst, core.option.Option.map,
      OrderedLocalsTemplateSlots.next_local.closure.Insts.CoreOpsFunctionFnOnceTupleReversePairUsizeUsizePairUsizeUsize.call_once]

private theorem reserve_keeps {T : Type} (stack : alloc.vec.Vec T) :
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve stack ⦃ outcome => outcome.2 = stack ⦄ := by
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .vector T stack stack.val.length 1#usize
  cases status <;> simp [CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve,
    reserved, core.result.Result.is_ok, WP.spec_ok]

private theorem push_exact {T : Type} (stack : alloc.vec.Vec T) (entry : T) :
    assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve stack entry ⦃ outcome =>
      match outcome.1 with
      | .Err err => err = .Capacity
      | .Ok _ => outcome.2.val = stack.val ++ [entry] ⦄ := by
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr rfl
  · rename_i notMax
    step with reserve_keeps stack as ⟨paid, buffer, unchanged⟩
    subst buffer
    split
    · have fits : stack.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec stack entry fits as ⟨updated, append⟩
      exact append
    · exact (WP.spec_ok _).mpr rfl

structure DrainedOne (before after : Template) (slot : Slot) : Prop where
  queued : before.slots.ordered = slot :: after.slots.ordered
  nextStage : after.stage = before.stage
  primitive : after.primitive = before.primitive
  pending : after.pending = before.pending
  seen : after.slots.seen = before.slots.seen
  width : after.draft.width = before.draft.width
  equations : after.draft.equations = before.draft.equations
  constraints : after.draft.terms.constraints = before.draft.terms.constraints
  columns : after.draft.terms.columns.val = before.draft.terms.columns.val ++ [column slot]

/-- A live Columns pulse pops one recorded slot and appends that exact
zero-offset source variable, with unrelated template fields retained. -/
theorem step_columns_one (arena : rwlog_native_graph.arena.Arena) (before : Template) (slot : Slot) (tail : List Slot)
    (current : before.stage = .Columns) (queued : before.slots.ordered = slot :: tail) :
    Template.step before arena ⦃ result =>
      match result with
      | .Err reason => reason = .Capacity
      | .Ok (.Template after) => DrainedOne before after slot
      | .Ok _ => False ⦄ := by
  simp only [Template.step, current, assemble.emit_local, next_local, queued, List.head?_cons, List.tail_cons, bind_ok]
  obtain ⟨varSlot, id⟩ := slot
  simp only [rwlog_native_answers.«at», bind_ok]
  change (Aeneas.Std.bind (Aeneas.Std.bind (assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve
    before.draft.terms.columns (column (varSlot, id))) _) _) ⦃ _ ⦄
  rw [Aeneas.Std.bind_assoc]
  refine WP.spec_bind (push_exact before.draft.terms.columns (column (varSlot, id))) ?_
  rintro ⟨result, columns⟩ receipt
  cases result with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact receipt
  | Ok _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨queued, current.symm, rfl, rfl, rfl, rfl, rfl, rfl, receipt⟩

/-- The drained columns and still-queued heap form one fixed ordered
sequence following the end of the variable scan. -/
def DrainAt (captured : List Slot) (before : Template) : Prop :=
  ∃ emitted, captured = emitted ++ before.slots.ordered ∧ before.draft.terms.columns.val = emitted.map column

theorem drain_start (state : Template) (empty : state.draft.terms.columns.val = []) :
    DrainAt state.slots.ordered state := ⟨[], rfl, empty⟩

theorem drain_next {captured : List Slot} {before after : Template} {slot : Slot}
    (drain : DrainAt captured before) (step : DrainedOne before after slot) : DrainAt captured after := by
  obtain ⟨emitted, queue, columns⟩ := drain
  refine ⟨emitted ++ [slot], ?_, ?_⟩
  · rw [queue, step.queued, List.append_assoc]
    rfl
  · rw [step.columns, columns, List.map_append]
    rfl

theorem drained_columns {captured : List Slot} {after : Template} (state : DrainAt captured after)
    (done : after.slots.ordered = []) : after.draft.terms.columns.val = captured.map column := by
  obtain ⟨emitted, queue, columns⟩ := state
  rw [done, List.append_nil] at queue
  rw [queue]
  exact columns

/-- Successful native column-building pulses consume the actual ordered heap. -/
inductive Trace : Template → Template → Prop where
  | start (initial : Template) : Trace initial initial
  | column {initial before after : Template} (arena : rwlog_native_graph.arena.Arena) (slot : Slot) (tail : List Slot) :
      Trace initial before → before.stage = .Columns → before.slots.ordered = slot :: tail →
      Template.step before arena = .ok (.Ok (.Template after)) → Trace initial after

structure ColumnHistory (initial after : Template) : Prop where
  order : DrainAt initial.slots.ordered after
  stage : after.stage = initial.stage
  primitive : after.primitive = initial.primitive
  width : after.draft.width = initial.draft.width
  equations : after.draft.equations = initial.draft.equations
  constraints : after.draft.terms.constraints = initial.draft.terms.constraints

theorem trace_exact {initial after : Template} (trace : Trace initial after) (empty : initial.draft.terms.columns.val = []) :
    ColumnHistory initial after := by
  induction trace with
  | start => exact ⟨drain_start _ empty, rfl, rfl, rfl, rfl, rfl⟩
  | column arena slot tail _ current queued actual ih =>
    have checked := step_columns_one arena _ slot tail current queued
    rw [actual, WP.spec_ok] at checked
    exact ⟨drain_next ih.order checked, checked.nextStage.trans ih.stage, checked.primitive.trans ih.primitive,
      checked.width.trans ih.width, checked.equations.trans ih.equations, checked.constraints.trans ih.constraints⟩

end RwLogVerified.NativeTemplateColumns
