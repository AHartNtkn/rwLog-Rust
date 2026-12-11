import RwlogAgenda.Funs
import Mathlib.Data.List.TakeDrop

namespace RwLogVerified.RuntimePublicationKey

open Aeneas Aeneas.Std Result rwlog_agenda publication

structure RowKey where
  width : Usize
  columns : List (Usize × Usize)
  constraints : List Usize

def remaining (key : RowKey) : PublishPhase → List KeyCell
  | .Width => .Width key.width ::
      (key.columns.map (fun (slot, term) => .Column slot term) ++ key.constraints.map .Constraint)
  | .Column index =>
      (key.columns.drop index.val).map (fun (slot, term) => .Column slot term) ++
        key.constraints.map .Constraint
  | .Constraint index => (key.constraints.drop index.val).map .Constraint
  | .Finish => []

def separators : PublishPhase → Nat
  | .Width | .Column _ => 2
  | .Constraint _ => 1
  | .Finish => 0

def work (key : RowKey) (phase : PublishPhase) : Nat :=
  (remaining key phase).length + separators phase + 1

def Receipt (key : RowKey) (phase : PublishPhase) : KeyStep → Prop
  | .Cell cell next => remaining key phase = cell :: remaining key next ∧
      work key phase = work key next + 1
  | .Skip next => remaining key phase = remaining key next ∧
      work key phase = work key next + 1
  | .Finish => remaining key phase = [] ∧ work key phase = 1

/-- Each real publication pulse consumes one key cell or one phase separator.
The terminal pulse commits the leaf after the entire key has been visited. -/
theorem next_cell_spec (width : Usize) (columns : Slice (Usize × Usize)) (constraints : Slice Usize)
    (phase : PublishPhase) :
    next_cell width columns constraints phase ⦃ step =>
      Receipt ⟨width, columns.val, constraints.val⟩ phase step ⦄ := by
  cases phase with
  | Width => simp [next_cell, Receipt, work, remaining, separators, WP.spec_ok]
  | Finish => simp [next_cell, Receipt, work, remaining, separators, WP.spec_ok]
  | Column index =>
    unfold next_cell
    dsimp only
    split
    · have inside : index.val < columns.val.length := by scalar_tac
      step with Slice.index_usize_spec columns index inside as ⟨pair, entry⟩
      obtain ⟨slot, term⟩ := pair
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, counted⟩
      have advances : next.val = index.val + 1 := by scalar_tac
      have exactDrop : columns.val.drop index.val = (slot, term) :: columns.val.drop next.val := by
        rw [List.drop_eq_getElem_cons inside, entry, advances]
      simp [Receipt, work, remaining, separators, exactDrop, Nat.add_comm]
      omega
    · have past : columns.val.length ≤ index.val := by scalar_tac
      simp [Receipt, work, remaining, separators, List.drop_eq_nil_of_le past, WP.spec_ok]
  | Constraint index =>
    unfold next_cell
    dsimp only
    split
    · have inside : index.val < constraints.val.length := by scalar_tac
      step with Slice.index_usize_spec constraints index inside as ⟨term, entry⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, counted⟩
      have advances : next.val = index.val + 1 := by scalar_tac
      have exactDrop : constraints.val.drop index.val = term :: constraints.val.drop next.val := by
        rw [List.drop_eq_getElem_cons inside, entry, advances]
      simp [Receipt, work, remaining, separators, exactDrop, Nat.add_comm]
    · have past : constraints.val.length ≤ index.val := by scalar_tac
      simp [Receipt, work, remaining, separators, List.drop_eq_nil_of_le past, WP.spec_ok]

def Traversed (key : RowKey) (phase : PublishPhase) (visited : List KeyCell) : Prop :=
  remaining key .Width = visited ++ remaining key phase

theorem at_start (key : RowKey) : Traversed key .Width [] := by
  rfl

/-- The stored trie path is extended by the next exact cell. When the
cursor commits, the path names the entire row key. -/
theorem visited_of_receipt {key : RowKey} {phase : PublishPhase} {visited : List KeyCell}
    {result : KeyStep} (previous : Traversed key phase visited) (step : Receipt key phase result) :
    match result with
    | .Cell cell next => Traversed key next (visited ++ [cell])
    | .Skip next => Traversed key next visited
    | .Finish => visited = remaining key .Width := by
  unfold Traversed at previous ⊢
  cases result with
  | Cell cell next =>
    change remaining key .Width = (visited ++ [cell]) ++ remaining key next
    rw [previous, step.1, List.append_assoc]
    rfl
  | Skip next =>
    change remaining key .Width = visited ++ remaining key next
    rw [previous, step.1]
  | Finish => simpa [step.1] using previous.symm

end RwLogVerified.RuntimePublicationKey
