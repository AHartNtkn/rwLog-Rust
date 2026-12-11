import RwLogVerified.ProductiveDemand

/-! A finite upper bound on the native worklist's charged edge visits. -/

open Aeneas Aeneas.Std rwlog_core alloc.vec

namespace RwLogVerified.ProductiveDemand

open FiniteClosure (Fact rowAt)

private theorem sum_rows_le (rows : List (Vec Usize)) (facts : List Fact) (bound : Nat)
    (h : ∀ k, (rowAt rows k).length ≤ bound) :
    (facts.map fun fact => (rowAt rows fact.1.val).length).sum ≤ facts.length * bound := by
  induction facts with
  | nil => simp
  | cons fact rest ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (rest.length * bound)] using Nat.add_le_add (h fact.1.val) ih

theorem TableAt.charge_limit {definitions pairs : Nat} {edges seeds : List Fact} {t : productive_demand.Table}
    (h : TableAt definitions pairs edges seeds t) : charged t ≤ definitions * pairs * edges.length := by
  let width := edges.length
  let queue := t.queue.val
  let cursor := t.fact_at.val
  let rows := t.consumers.val
  have hSum := sum_rows_le rows (queue.take cursor) width h.graph.length_le
  have hPart : (queue.take cursor).length ≤ cursor := by simp
  have hSum' := hSum.trans (Nat.mul_le_mul_right width hPart)
  have hCap : queue.length ≤ definitions * pairs := h.index.length_le
  have hc : cursor ≤ queue.length := h.cursor
  have hCurrent := h.current
  change (match queue[cursor]? with
    | none => t.consumer_at.val = 0
    | some fact =>
      let row := rowAt rows fact.1.val
      t.consumer_at.val ≤ row.length ∧ ∀ user ∈ row.take t.consumer_at.val, (user, fact.2) ∈ queue) at hCurrent
  change (queue.take cursor |>.map (fun f => (rowAt rows f.1.val).length)).sum +
      t.consumer_at.val ≤ definitions * pairs * width
  cases he : queue[cursor]? with
  | none =>
    rw [he] at hCurrent
    rw [hCurrent, Nat.add_zero]
    exact hSum'.trans (Nat.mul_le_mul_right _ (hc.trans hCap))
  | some fact =>
    rw [he] at hCurrent
    have hNext := (List.getElem?_eq_some_iff.mp he).1
    have hOffset := hCurrent.1.trans (h.graph.length_le fact.1.val)
    calc
      _ ≤ cursor * width + width := Nat.add_le_add hSum' hOffset
      _ = (cursor + 1) * width := by simp [Nat.add_mul]
      _ ≤ definitions * pairs * width := Nat.mul_le_mul_right width (hNext.trans_le hCap)

/-- More credit than the whole rectangular graph can spend guarantees native
completion even if the supplied cursor already has a partially processed row. -/
theorem advance_sufficient_credit {definitions pairs : Nat} {edges seeds : List Fact}
    (before : productive_demand.Table) (limit : Usize)
    (h : TableAt definitions pairs edges seeds before)
    (hLimit : definitions * pairs * edges.length < limit.val) :
    before.advance limit ⦃ out => ProgressAt definitions pairs edges seeds limit.val before out ∧
      out.complete = true ⦄ := by
  refine WP.spec_mono (advance_spec definitions pairs edges seeds before limit h) ?_
  intro out hp
  refine ⟨hp, ?_⟩
  cases he : out.complete with
  | true => rfl
  | false =>
    have hbound := hp.table.charge_limit
    have hpaid := hp.visitsExact
    have hPaused := hp.paused he
    omega

end RwLogVerified.ProductiveDemand
