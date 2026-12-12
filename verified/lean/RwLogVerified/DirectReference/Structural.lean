import RwLogVerified.DirectReference.Worklist

/-! Structural expression visits of the extracted normalization worklist. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate

/-- Replace the actual last work item, retaining every older frame. -/
theorem replace_top_spec (before : machine.Reference) (old new : machine.Frame)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [old]) :
    before.replace_frame new ⦃ after =>
      after.frames.val = outer ++ [new] ∧ after = { before with frames := after.frames } ⦄ := by
  have nonempty : before.frames.val ≠ [] := by simp [top]
  apply WP.spec_mono (replace_frame_spec before new nonempty)
  intro after ⟨written, exactState⟩
  exact ⟨by simpa [top, List.set_append_right] using written, exactState⟩

private theorem get_vec {α : Type} (values : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.deref values) i =
      .ok values.val[i.val]? := by
  let items := alloc.vec.Vec.deref values
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) items i =
      .ok items.val[i.val]? := rfl
  have data : items.val = values.val := by simp [items, alloc.vec.Vec.deref]
  exact data ▸ read

/-- A zero leaf completes with an empty slice and no products appended. -/
theorem visit_zero_spec (before : machine.Reference) (visit : machine.Visit)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some .Zero)
    (room : before.values.val.length < Usize.max) :
    before.visit visit ⦃ event after => event = .Pending ∧ after.frames.val = outer ∧
      after.values.val = before.values.val ++ [⟨before.products.len, before.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values } ⦄ := by
  simpa only [machine.Reference.visit, get_vec, instruction, bind_ok] using
    finish_spec before before.products.len outer (.Visit visit) top room

private theorem binary_spec (before : machine.Reference) (visit : machine.Visit)
    (operation : machine.Binary) (left right : Usize) (outer : List machine.Frame)
    (top : before.frames.val = outer ++ [.Visit visit])
    (room : before.frames.val.length + 2 ≤ Usize.max) :
    before.binary visit operation left right ⦃ event after => event = .Pending ∧
      after.frames.val = outer ++ [.Combine operation, .Visit { visit with instruction := right },
        .Visit { visit with instruction := left }] ∧
      after = { before with frames := after.frames } ⦄ := by
  unfold machine.Reference.binary
  step with replace_top_spec before (.Visit visit) (.Combine operation) outer top as
    ⟨prepared, current, unchanged⟩
  have len : prepared.frames.val.length = before.frames.val.length := by simp [current, top]
  step with alloc.vec.Vec.push_spec prepared.frames (.Visit { visit with instruction := right })
    (by omega) as ⟨rhs, placedRight⟩
  have rhsLen : rhs.val.length = before.frames.val.length + 1 := by simp [placedRight, len]
  step with alloc.vec.Vec.push_spec rhs (.Visit { visit with instruction := left })
    (by omega) as ⟨lhs, placedLeft⟩
  refine ⟨by simp [placedLeft, placedRight, current, List.append_assoc], ?_⟩
  conv_lhs => rw [unchanged]

/-- Instruction-to-child routing for a binary visit. In a converse sequence
it is the right child that runs first. -/
inductive ForkAt (converse : Bool) : source.Instruction → machine.Binary → Usize → Usize → Prop where
  | union (left right : Usize) : ForkAt converse (.Or left right) .Union left right
  | meet (left right : Usize) : ForkAt converse (.And left right) .Meet left right
  | compose (left right : Usize) (forward : converse = false) :
      ForkAt converse (.Seq left right) .Compose left right
  | converseCompose (left right : Usize) (backward : converse = true) :
      ForkAt converse (.Seq left right) .Compose right left

/-- The live binary visit installs left above right in its LIFO continuation,
so both operands are computed in pinned order before combining. -/
theorem visit_fork_spec (before : machine.Reference) (visit : machine.Visit)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    {instruction : source.Instruction} {op : machine.Binary} {left right : Usize}
    (read : before.input.instructions.val[visit.instruction.val]? = some instruction)
    (fork : ForkAt visit.converse instruction op left right)
    (room : before.frames.val.length + 2 ≤ Usize.max) :
    before.visit visit ⦃ event after => event = .Pending ∧
      after.frames.val = outer ++ [.Combine op, .Visit { visit with instruction := right },
        .Visit { visit with instruction := left }] ∧
      after = { before with frames := after.frames } ⦄ := by
  cases fork with
  | union l r =>
    simp only [machine.Reference.visit, get_vec, read, bind_ok]
    exact binary_spec before visit .Union _ _ outer top room
  | meet l r =>
    simp only [machine.Reference.visit, get_vec, read, bind_ok]
    exact binary_spec before visit .Meet _ _ outer top room
  | compose l r forward =>
    simp only [machine.Reference.visit, get_vec, read, forward, Bool.false_eq_true, ite_false, bind_ok]
    change WP.spec (before.binary visit .Compose left right) _
    simpa only [forward] using binary_spec before visit .Compose left right outer top room
  | converseCompose l r backward =>
    simp only [machine.Reference.visit, get_vec, read, backward, ite_true, bind_ok]
    change WP.spec (before.binary visit .Compose left right) _
    simpa only [backward] using binary_spec before visit .Compose left right outer top room

/-- Converse replaces only the top visit and flips its orientation. -/
theorem visit_conv_spec (before : machine.Reference) (visit : machine.Visit) (body : Usize)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Conv body)) :
    before.visit visit ⦃ event after => event = .Pending ∧
      after.frames.val = outer ++ [.Visit { visit with instruction := body, converse := !visit.converse }] ∧
      after = { before with frames := after.frames } ⦄ := by
  simp only [machine.Reference.visit, get_vec, instruction, bind_ok]
  cases visit.converse <;> simp only [Bool.not_true, Bool.not_false]
  all_goals
    step with replace_top_spec before (.Visit visit) _ outer top as ⟨after, written, exactState⟩
    exact ⟨written, exactState⟩


/-- The singleton operation stores the sole product and pushes the exact
one-element range. -/
theorem singleton_spec (before : machine.Reference) (product : machine.Product)
    (outer : List machine.Frame) (old : machine.Frame) (top : before.frames.val = outer ++ [old])
    (productRoom : before.products.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    before.singleton product ⦃ event after => event = .Pending ∧ after.frames.val = outer ∧
      after.products.val = before.products.val ++ [product] ∧
      after.values.val = before.values.val ++ [⟨before.products.len, after.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values, products := after.products } ⦄ := by
  unfold machine.Reference.singleton
  step with alloc.vec.Vec.push_spec before.products product productRoom as ⟨appended, stored⟩
  refine WP.spec_mono (finish_spec { before with products := appended }
    before.products.len outer old top valueRoom) ?_
  rintro ⟨event, after⟩ ⟨pending, frames, values, exactState⟩
  change after = { before with products := appended, frames := after.frames, values := after.values } at exactState
  have same : after.products = appended := by rw [exactState]
  exact ⟨pending, frames, same ▸ stored, by rw [same]; exact values, by rw [same, exactState]⟩

/-- A call at the unfolding limit contributes one opaque factor and does
not visit its definition. -/
theorem visit_call_zero_spec (before : machine.Reference) (visit : machine.Visit) (definition : Usize)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Call definition))
    (depth : visit.depth = 0#usize) (productRoom : before.products.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    before.visit visit ⦃ event after => event = .Pending ∧ after.frames.val = outer ∧
      after.products.val = before.products.val ++ [.Open none none] ∧
      after.values.val = before.values.val ++ [⟨before.products.len, after.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values, products := after.products } ⦄ := by
  simpa only [machine.Reference.visit, get_vec, instruction, bind_ok, depth, ite_true] using
    singleton_spec before (.Open none none) outer (.Visit visit) top productRoom valueRoom

/-- A positive-depth call replaces its visit by the checked body at exactly
one lower depth and keeps the current orientation. -/
theorem visit_call_succ_spec (before : machine.Reference) (visit : machine.Visit) (definition entry : Usize)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Call definition))
    (body : before.input.bodies.val[definition.val]? = some entry) (depth : visit.depth ≠ 0#usize) :
    before.visit visit ⦃ event after => event = .Pending ∧
      after = { before with frames := after.frames } ∧
      ∃ next, next.val + 1 = visit.depth.val ∧
        after.frames.val = outer ++ [.Visit { visit with instruction := entry, depth := next }] ⦄ := by
  simp only [machine.Reference.visit, get_vec, instruction, bind_ok, depth, ite_false, body]
  have positive : 0 < visit.depth.val := by
    by_contra! noRoom
    exact depth (UScalar.eq_of_val_eq (show visit.depth.val = 0 by omega))
  step with Usize.sub_spec (x := visit.depth) (y := 1#usize) (by scalar_tac) as ⟨next, decreased⟩
  step with replace_top_spec before (.Visit visit) _ outer top as ⟨after, written, exactState⟩
  exact ⟨exactState, next, by have h : next.val = visit.depth.val - 1 := decreased; omega, written⟩

/-- Which extracted worker is selected by the stored LIFO frame. -/
private def frameCall (before : machine.Reference) : machine.Frame → Result (machine.Step × machine.Reference)
  | .Visit visit => before.visit visit
  | .Combine operation => before.combine operation
  | .Union left right output => before.union left right output
  | .Cross pair => before.cross pair

private theorem normalize_top_spec (before : machine.Reference) (outer : List machine.Frame) (frame : machine.Frame)
    (top : before.frames.val = outer ++ [frame]) {post : machine.Step × machine.Reference → Prop}
    (worker : frameCall before frame ⦃ out => post out ⦄) :
    before.normalize ⦃ out => post out ⦄ := by
  unfold machine.Reference.normalize
  have nonempty : before.frames.length ≠ 0 := by change before.frames.val.length ≠ 0; simp [top]
  simp [alloc.vec.Vec.is_empty, nonempty]
  step with Usize.sub_spec (x := before.frames.len) (y := 1#usize) (by scalar_tac) as ⟨index, sub⟩
  have inside : index.val < before.frames.val.length := by scalar_tac
  step with alloc.vec.Vec.index_usize_spec before.frames index inside as ⟨stored, selected⟩
  have atTop : index.val = outer.length := by
    have len : before.frames.val.length = outer.length + 1 := by simp [top]
    scalar_tac
  have selectedTop : before.frames.val[index.val]? = some frame := by
    rw [top, atTop, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have storedExact : stored = frame := by
    rw [List.getElem?_eq_getElem inside, ← selected] at selectedTop
    exact Option.some.inj selectedTop
  cases frame <;> simpa [storedExact, frameCall] using worker

/-- Lift an exact pending transition of the actual top work item through
`Reference.step`'s normalization dispatch. -/
theorem step_top_pending_spec (before : machine.Reference) (outer : List machine.Frame) (frame : machine.Frame)
    (top : before.frames.val = outer ++ [frame]) (phase : before.phase = .Normalize)
    {post : machine.Reference → Prop}
    (worker : frameCall before frame ⦃ event after => event = .Pending ∧ post after ⦄) :
    before.step ⦃ event after => event = .Pending ∧ post after ⦄ := by
  have normalized := normalize_top_spec before outer frame top worker
  unfold machine.Reference.step
  simp only [phase, core.mem.replace]
  refine WP.spec_bind (Pₘ := fun out : machine.Reference × machine.Step => out.2 = .Pending ∧ post out.1) ?_ ?_
  · change (do
      let (event, after) ← ({ before with phase := .Normalize } : machine.Reference).normalize
      ok (after, event)) ⦃ after event => event = .Pending ∧ post after ⦄
    have same : { before with phase := machine.Phase.Normalize } = before := by
      cases before; simp_all
    rw [same]
    refine WP.spec_bind normalized ?_
    rintro ⟨_, _⟩ receipt
    exact (WP.spec_ok _).mpr receipt
  · rintro ⟨after, event⟩ ⟨rfl, receipt⟩
    simpa [WP.spec_ok] using receipt

end RwLogVerified.DirectReference
