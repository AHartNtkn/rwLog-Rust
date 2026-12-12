import RwLogVerified.DirectReference.PublicRows

/-! Exact materialization of public span payloads by the extracted gate. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate

private theorem copy_constraints (guards : Slice Usize) (first stop : Usize)
    (ordered : first.val ≤ stop.val) (bounded : stop.val ≤ guards.val.length) :
    gate.Query.read_answer_loop stop guards (alloc.vec.Vec.new _) first ⦃ copied =>
      copied.val = window guards.val first.val stop.val ⦄ := by
  unfold gate.Query.read_answer_loop
  apply loop.spec_decr_nat (fun (state : alloc.vec.Vec Usize × Usize) => stop.val - state.2.val)
    (fun (state : alloc.vec.Vec Usize × Usize) => first.val ≤ state.2.val ∧ state.2.val ≤ stop.val ∧
      state.1.val = window guards.val first.val state.2.val)
  · rintro ⟨copied, cursor⟩ known
    dsimp only at known ⊢
    obtain ⟨lower, upper, prefixWindow⟩ := known
    simp only [gate.Query.read_answer_loop.body]
    split
    · rename_i active
      have within : cursor.val < stop.val := (UScalar.lt_equiv _ _).mp active
      have inside : cursor.val < guards.val.length := within.trans_le bounded
      have copiedBound : copied.val.length < Usize.max := by
        rw [prefixWindow, window, List.length_take]
        have stopBound : stop.val ≤ Usize.max := by scalar_tac
        omega
      step with Slice.index_usize_spec guards cursor inside as ⟨id, read⟩
      step with alloc.vec.Vec.push_spec copied id copiedBound as ⟨after, appended⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      have exactRead : guards.val[cursor.val]? = some id := by
        rw [List.getElem?_eq_getElem inside, ← read]
      have movedAt : next.val = cursor.val + 1 := moved
      have copiedNext : after.val = window guards.val first.val next.val := by
        rw [appended, prefixWindow, movedAt, window_tick lower exactRead]
      have lowerNext : first.val ≤ next.val := by omega
      have upperNext : next.val ≤ stop.val := by omega
      have rank : stop.val - next.val < stop.val - cursor.val := by omega
      exact ⟨lowerNext, upperNext, copiedNext, rank⟩
    · rename_i done
      have after : stop.val ≤ cursor.val := by scalar_tac
      rw [WP.spec_ok]
      rwa [show cursor.val = stop.val by omega] at prefixWindow
  · exact ⟨le_rfl, ordered, by simp [window, alloc.vec.Vec.new]⟩

theorem published_len_exact (state : gate.Query) :
    state.published_len ⦃ count => count.val = state.published.val.length ⦄ := by
  simp [gate.Query.published_len, WP.spec_ok]

/-- Actual public materialization retains the same two ports, visible
scope, and contiguous guards from the authorized span. -/
theorem read_answer_exact {state : gate.Query} {index id : Usize} {row : machine.Row}
    (authorized : state.published.val[index.val]? = some id)
    (payload : state.reference.rows.val[id.val]? = some row)
    (ordered : row.first_guard.val ≤ row.end_guard.val)
    (bounded : row.end_guard.val ≤ state.reference.guards.val.length) :
    state.read_answer index ⦃ result => ∃ output, result = some output ∧
      output.width = row.width ∧ output.visible_width = row.visible_width ∧
      output.columns.val = [(0#usize, row.left), (1#usize, row.right)] ∧
      output.constraints.val = window state.reference.guards.val row.first_guard.val row.end_guard.val ⦄ := by
  have first : ¬ row.first_guard > row.end_guard := by scalar_tac
  have last : ¬ row.end_guard > state.reference.guards.deref.len := by
    rw [GT.gt, UScalar.lt_equiv, Slice.len_val]
    change ¬ state.reference.guards.deref.val.length < row.end_guard.val
    rw [Runtime.Term.deref_list]
    exact Nat.not_lt.mpr bounded
  simp only [gate.Query.read_answer, Gate.answer_readback, authorized, Option.bind_some, payload,
    bind_ok, gate.Query.guards, machine.Reference.impl.guards, first, last, ite_false]
  have copied := copy_constraints state.reference.guards.deref row.first_guard row.end_guard ordered
    (by simpa only [Runtime.Term.deref_list] using bounded)
  step with copied as ⟨constraints, exactConstraints⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new (Usize × Usize)) (0#usize, row.left)
    (by change 0 < Usize.max; scalar_tac) as ⟨left, firstColumn⟩
  step with alloc.vec.Vec.push_spec left (1#usize, row.right)
    (by rw [firstColumn]; change 1 < Usize.max; scalar_tac) as ⟨columns, both⟩
  exact ⟨_, rfl, rfl, rfl, by simp [both, firstColumn, alloc.vec.Vec.new],
    by simpa only [Runtime.Term.deref_list] using exactConstraints⟩

/-- The public accessor for any represented handle returns the exact
decoded span payload with the same denotation. -/
theorem read_answer_decoded {spell : Nat → RwLog.Sym} {state : gate.Query} {index id : Usize}
    {original : RwLog.Span} (authorized : state.published.val[index.val]? = some id)
    (known : ConcreteRowAt spell state.reference id original) :
    state.read_answer index ⦃ result => ∃ row dense output, result = some output ∧
      output.width = row.width ∧ output.visible_width = row.visible_width ∧
      output.columns.val = [(0#usize, row.left), (1#usize, row.right)] ∧
      output.constraints.val = window state.reference.guards.val row.first_guard.val row.end_guard.val ∧
      RowSpanAt state.reference.nodes.deref spell state.reference.guards.val row dense ∧
      ∀ M, dense.denAt M = original.denAt M ⦄ := by
  obtain ⟨row, stored, dense, shaped, denotes⟩ := known
  have ordered : row.first_guard.val ≤ row.end_guard.val := by have := shaped.guardCount; omega
  apply WP.spec_mono (read_answer_exact authorized stored ordered shaped.guardBound)
  rintro _ ⟨output, someResult, width, visible, columns, constraints⟩
  exact ⟨row, dense, output, someResult, width, visible, columns, constraints, shaped, denotes⟩

end RwLogVerified.DirectReference
