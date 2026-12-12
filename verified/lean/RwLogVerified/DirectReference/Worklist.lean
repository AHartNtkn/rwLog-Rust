import RwLogVerified.DirectReference.Emission
import RwLogVerified.DirectReference.Cartesian
import RwLogVerified.DirectTerm.Control

/-! Exact worklist boundaries of the extracted protected reference. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result
open rwlog_certificate

private theorem pop_eq {α : Type} (copy : core.marker.Copy α) (stack : alloc.vec.Vec α) :
    readback.take_last copy stack = rwlog_term.direct.take_last copy stack := by
  unfold readback.take_last rwlog_term.direct.take_last alloc.vec.Vec.is_empty
  simp only [bind_ok]
  by_cases empty : stack.val.length = 0
  · have zero : stack.len = 0#usize := UScalar.eq_of_val_eq (by simpa using empty)
    simp [empty]
  · have nonzero : stack.len ≠ 0#usize := by
      intro zero
      exact empty (by simpa using congrArg (fun n : Usize => n.val) zero)
    simp [nonzero, empty]

/-- Both actual kernels use the same stack read and truncation. -/
theorem pop_spec {α : Type} (copy : core.marker.Copy α) (stack : alloc.vec.Vec α)
    (rest : List α) (top : α) (current : stack.val = rest ++ [top]) :
    readback.take_last copy stack ⦃ item after => item = some top ∧ after.val = rest ⦄ := by
  rw [pop_eq]
  apply WP.spec_mono (Runtime.Term.take_last_spec copy stack)
  rintro ⟨item, after⟩ exactPop
  cases item with
  | none =>
    have empty := exactPop.1
    simp [current] at empty
  | some value =>
    change stack.val = after.val ++ [value] at exactPop
    have eq : rest ++ [top] = after.val ++ [value] := current.symm.trans exactPop
    have last := congrArg List.getLast? eq
    have same : top = value := by simpa using last
    exact ⟨by rw [same], List.append_cancel_right (same ▸ eq.symm)⟩

/-- Finishing a work item transfers precisely its populated output interval
onto the value stack and consumes exactly one frame. -/
theorem finish_spec (before : machine.Reference) (first : Usize)
    (outer : List machine.Frame) (top : machine.Frame) (frame : before.frames.val = outer ++ [top])
    (room : before.values.val.length < Usize.max) :
    before.finish first ⦃ event after => event = .Pending ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [⟨first, before.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values } ⦄ := by
  unfold machine.Reference.finish
  step with alloc.vec.Vec.push_spec before.values ⟨first, before.products.len⟩ room as ⟨values, stored⟩
  step with pop_spec machine.Frame.Insts.CoreMarkerCopy before.frames outer top frame as ⟨_, _, _, popped⟩
  exact ⟨popped, stored⟩

private theorem normalize_entry (before : machine.Reference) (range : machine.Range)
    (frames : before.frames.val = []) (values : before.values.val = [range]) :
    ({ before with phase := .Normalize } : machine.Reference).normalize
      ⦃ event after => event = .Pending ∧ after.values.val = [] ∧
        after = { before with values := after.values, phase := .Emitting range true } ⦄ := by
  unfold machine.Reference.normalize
  have empty : before.frames.length = 0 := by change before.frames.val.length = 0; simp [frames]
  simp [alloc.vec.Vec.is_empty, empty]
  step with pop_spec machine.Range.Insts.CoreMarkerCopy before.values [] range values as ⟨item, _, read, popped⟩
  rw [read]
  simp [WP.spec_ok, popped]

/-- When the worklist has one remaining value and no pending frame, the
actual public step installs that exact range as the emission cursor. -/
theorem step_round_entry (before : machine.Reference) (range : machine.Range)
    (phase : before.phase = .Normalize) (frames : before.frames.val = [])
    (values : before.values.val = [range]) (ordered : range.first.val ≤ range.end.val)
    (bound : range.end.val ≤ before.products.val.length) :
    before.step ⦃ event after => event = .Pending ∧ after.values.val = [] ∧
      after = { before with values := after.values, phase := .Emitting range true } ∧
      EmittingPrefix after range.first.val range true [] ⦄ := by
  unfold machine.Reference.step
  simp only [phase, core.mem.replace]
  refine WP.spec_bind (Pₘ := fun out : machine.Reference × machine.Step =>
    out.2 = .Pending ∧ out.1.values.val = [] ∧
      out.1 = { before with values := out.1.values, phase := .Emitting range true }) ?_ ?_
  · change (do
      let (event, after) ← ({ before with phase := .Normalize } : machine.Reference).normalize
      ok (after, event)) ⦃ after event => event = .Pending ∧ after.values.val = [] ∧
        after = { before with values := after.values, phase := .Emitting range true } ⦄
    refine WP.spec_bind (normalize_entry before range frames values) ?_
    rintro ⟨_, _⟩ receipt
    exact (WP.spec_ok _).mpr receipt
  · rintro ⟨after, event⟩ ⟨rfl, popped, kept⟩
    change after = { before with values := after.values, phase := .Emitting range true } at kept
    have initialized : EmittingPrefix after range.first.val range true [] := by
      apply EmittingPrefix.start _ ordered _ _
      · rw [kept]
      · rw [kept]; exact bound
      · rw [kept]; exact frames
    simpa [WP.spec_ok] using And.intro popped (And.intro kept initialized)


/-- Native initialization owns the input tape and begins with exactly the root
visit at depth zero, before any normalized product or answer exists. -/
theorem new_spec (input : machine.Input) :
    machine.Reference.new input ⦃ state =>
      state.input = input ∧ state.nodes.val = [] ∧ state.guards.val = [] ∧ state.rows.val = [] ∧
      state.cached_leaves.val = List.replicate input.instructions.val.length (none, none) ∧
      state.frames.val = [.Visit ⟨input.root, 0#usize, false⟩] ∧
      state.products.val = [] ∧ state.values.val = [] ∧
      state.depth = 0#usize ∧ state.phase = .Normalize ⦄ := by
  unfold machine.Reference.new
  step with alloc.vec.Vec.resize_spec (BuiltinClone ((Option Usize) × (Option Usize)))
    (alloc.vec.Vec.new _) input.instructions.len (none, none) rfl as ⟨cached, slots⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new machine.Frame)
    (.Visit ⟨input.root, 0#usize, false⟩) (by change 0 < Usize.max; scalar_tac) as ⟨frames, stacked⟩
  have ready : cached.val = List.replicate input.instructions.val.length (none, none) := by
    simpa [List.resize] using slots
  simp [alloc.vec.Vec.new, ready, stacked]

/-- At the actual terminal branch of `cross`, all pairs have been discharged.
Finishing exposes the exact ordered survivor range already appended by commits. -/
theorem cross_exhausted_spec (before : machine.Reference) (pair : machine.Cross)
    (outer : List machine.Frame) (frame : before.frames.val = outer ++ [.Cross pair])
    (done : pair.left = pair.left_end ∨ pair.right_start = pair.right_end)
    (room : before.values.val.length < Usize.max) :
    before.cross pair ⦃ event after => event = .Pending ∧ pendingPairs pair = [] ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [⟨pair.output, before.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values } ⦄ := by
  have empty : pendingPairs pair = [] := by
    rcases done with left | right
    · simp [pendingPairs, left]
    · simp [pendingPairs, right]
  have finished : before.cross pair = before.finish pair.output := by
    unfold machine.Reference.cross
    rcases done with left | right
    · simp [left]
    · simp [right]
  rw [finished]
  exact WP.spec_mono (finish_spec before pair.output outer (.Cross pair) frame room)
    (fun _ h => ⟨h.1, empty, h.2⟩)


/-- The physical Cartesian frame for two removed operand ranges. -/
def initialCross (before : machine.Reference) (operation : machine.Binary) (left right : machine.Range) :
    machine.Cross :=
  ⟨operation, left.first, left.end, right.first, right.first, right.end, before.products.len⟩

/-- The extracted combine method removes exactly the two most recent operand
ranges and installs a pair cursor at the beginning of both. -/
theorem combine_cross_frame_spec (before : machine.Reference) (operation : machine.Binary)
    (left right : machine.Range) (outer : List machine.Range)
    (values : before.values.val = outer ++ [left, right]) (nonempty : before.frames.val ≠ [])
    (crossOperation : operation ≠ .Union) :
    before.combine operation ⦃ event after => event = .Pending ∧
      after.values.val = outer ∧ after.products = before.products ∧
      after.frames.val = before.frames.val.set (before.frames.val.length - 1)
        (.Cross (initialCross before operation left right)) ∧
      after = { before with frames := after.frames, values := after.values } ⦄ := by
  unfold machine.Reference.combine
  have top : before.values.val = (outer ++ [left]) ++ [right] := by simpa using values
  step with pop_spec machine.Range.Insts.CoreMarkerCopy before.values (outer ++ [left]) right top as
    ⟨rhs, remaining, gotRight, lower⟩
  rw [gotRight]
  step with pop_spec machine.Range.Insts.CoreMarkerCopy remaining outer left lower as
    ⟨lhs, below, gotLeft, base⟩
  rw [gotLeft]
  cases operation
  case Union => exact (crossOperation rfl).elim
  all_goals
    simp only [bind_ok]
    step with replace_frame_spec { before with values := below } _ nonempty as
      ⟨result, updated, exactResult⟩
    have sameValues : result.values = below := by rw [exactResult]
    have products : result.products = before.products := by rw [exactResult]
    refine ⟨sameValues ▸ base, products, updated, ?_⟩
    rw [sameValues, exactResult]

/-- The installed Cartesian frame starts at the two popped operands. -/
theorem combine_cross_spec (before : machine.Reference) (operation : machine.Binary) (left right : machine.Range)
    (outer : List machine.Range) (values : before.values.val = outer ++ [left, right])
    (nonempty : before.frames.val ≠ []) (crossOperation : operation ≠ .Union) :
    before.combine operation ⦃ event after => event = .Pending ∧
      after.values.val = outer ∧ after.products = before.products ∧
      after.frames.val = before.frames.val.set (before.frames.val.length - 1)
        (.Cross (initialCross before operation left right)) ⦄ := by
  apply WP.spec_mono (combine_cross_frame_spec before operation left right outer values nonempty crossOperation)
  rintro ⟨_, _⟩ ⟨pending, stack, products, frames, _⟩
  exact ⟨pending, stack, products, frames⟩

end RwLogVerified.DirectReference
