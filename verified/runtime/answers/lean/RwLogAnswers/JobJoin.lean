import RwLogAnswers.JobReadback

/-! A completed scoped join combines the actual column decisions with the
checked delayed readback of the resulting candidate. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std RwLog
open RwLogVerified.Runtime.Term

def mergeDraft (left right : Row) (width : Nat) (columns : List ScopedColumn)
    (eqs : List ScopedEquation) (decodeLeft decodeRight : Usize → Pat) : Draft :=
  ⟨⟨columns.map (decodeProjected decodeLeft decodeRight),
    left.constraints ++ (right.rename (width + ·)).constraints⟩,
    eqs.map (decodeEquation decodeLeft decodeRight)⟩

/-- The result of checked readback has the exact conjunction of the two
rows under their original scopes. The supplied solver evidence expresses
which held binding solution has already finished. -/
theorem join_job_exact (sorts : Sorts) (left right : Row) (width : Nat) (external : Assignment)
    {nativeLeft nativeRight : List NativeColumn} {columns : List ScopedColumn} {eqs : List ScopedEquation}
    (decodeLeft decodeRight : Usize → Pat)
    (leftScope : left.Supported (· < width))
    (leftRead : nativeLeft.map (decodeColumn decodeLeft) = left.columns)
    (rightRead : nativeRight.map (decodeColumn decodeRight) = (right.rename (width + ·)).columns)
    (ordering : MergeTrace nativeLeft nativeRight columns eqs)
    {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {symbol : Nat → Sym} {output : Row} {θ : Nat → Pat}
    (observed : RowReadbackAt nodes bindings allocated symbol
      (mergeDraft left right width columns eqs decodeLeft decodeRight).toRow output)
    (unique : allocated.Nodup) (solution : Model nodes symbol bindings.val.length bindings.val θ)
    (sound : (mergeDraft left right width columns eqs decodeLeft decodeRight).equations.Unifies θ)
    (principal : ∀ witness : Assignment,
      (mergeDraft left right width columns eqs decodeLeft decodeRight).equations.Unifies witness →
      ∀ v, (θ v).bind witness = witness v) :
    output.Valid sorts external ↔ left.Valid sorts external ∧ right.Valid sorts external := by
  have merged := ordering.decoded decodeLeft decodeRight
  rw [leftRead, rightRead] at merged
  exact (job_readback_exact observed unique solution sound principal sorts external).trans
    (join_exact sorts left right width external leftScope _ _ merged)

end RwLogAnswers
