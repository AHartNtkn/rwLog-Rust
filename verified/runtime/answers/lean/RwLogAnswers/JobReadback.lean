import RwLogAnswers.ReadbackStep
import RwLogAnswers.MergeTrace
import RwLog.Kernel.SolveFacts

/-! The checked term receipts assemble one decoded answer. The same alpha
dictionary is shared by every projected column and retained constraint. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result RwLog
open RwLogVerified.Runtime.Term

def CheckedTermAt (nodes : Slice Node) (bindings : Slice (Option View))
    (allocated : List Nat) (symbol : Nat → Sym) (output : Usize) (before after : Pat) : Prop :=
  ∃ source,
    TermAt nodes symbol bindings.val.length source before ∧
    Reifies nodes bindings allocated source output ∧
    TermAt nodes symbol allocated.length (atZero output) after

def CheckedTerm (nodes : Slice Node) (bindings : Slice (Option View))
    (allocated : List Nat) (symbol : Nat → Sym) (before after : Pat) : Prop :=
  ∃ output, CheckedTermAt nodes bindings allocated symbol output before after

private theorem CheckedTerm.exact {nodes : Slice Node} {bindings : Slice (Option View)}
    {allocated : List Nat} {symbol : Nat → Sym} {before after : Pat} {θ : Nat → Pat}
    (checked : CheckedTerm nodes bindings allocated symbol before after)
    (unique : allocated.Nodup) (solution : Model nodes symbol bindings.val.length bindings.val θ) :
    after = (before.bind θ).rename (alphaName allocated) ∧
      ∀ v ∈ (before.bind θ).vars, v ∈ allocated := by
  obtain ⟨_, _, raw, trace, decoded⟩ := checked
  have result := trace.exact unique symbol θ solution raw
  refine ⟨term_unique decoded result, ?_⟩
  intro v present
  have located : alphaName allocated v ∈ ((before.bind θ).rename (alphaName allocated)).vars := by
    rw [Term.vars_rename]
    exact List.mem_map.mpr ⟨v, present, rfl⟩
  exact List.idxOf_lt_length_iff.mp (result.variables_lt _ located)

structure RowReadbackAt (nodes : Slice Node) (bindings : Slice (Option View))
    (allocated : List Nat) (symbol : Nat → Sym) (input output : Row) : Prop where
  columns : List.Forall₂ (fun a b : Column => a.1 = b.1 ∧ CheckedTerm nodes bindings allocated symbol a.2 b.2)
    input.columns output.columns
  constraints : ∃ read : Store, List.Forall₂ (CheckedTerm nodes bindings allocated symbol) input.constraints read ∧
    ∀ c, c ∈ output.constraints ↔ c ∈ read

private theorem paired_map {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (paired : List.Forall₂ R xs ys) (f : A → B) (exactValue : ∀ a b, R a b → b = f a) :
    ys = xs.map f := by
  induction paired with
  | nil => rfl
  | cons row _ ih =>
    rw [List.map_cons, exactValue _ _ row, ← ih]

private theorem paired_left {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (paired : List.Forall₂ R xs ys) {a : A} (seen : a ∈ xs) : ∃ b, R a b := by
  induction paired with
  | nil => simp at seen
  | @cons x y xs ys row _ ih =>
    rcases List.mem_cons.mp seen with rfl | there
    · exact ⟨y, row⟩
    · exact ih there

private def undoAlpha (allocated : List Nat) (dense : Nat) : Nat :=
  (allocated[dense]?).getD 0

private theorem undo_mem {allocated : List Nat} {sourceSlot : Nat} (seen : sourceSlot ∈ allocated) :
    undoAlpha allocated (alphaName allocated sourceSlot) = sourceSlot := by
  simp [undoAlpha, alphaName, List.getElem?_idxOf seen]

/-- Successful native witness readback preserves the selected draft under
the bound environment's most-general solution and exact arena receipts. -/
theorem job_readback_exact_interp {nodes : Slice Node} {bindings : Slice (Option View)}
    {allocated : List Nat} {symbol : Nat → Sym} {draft : Draft} {output : Row} {θ : Nat → Pat}
    (observed : RowReadbackAt nodes bindings allocated symbol draft.toRow output)
    (unique : allocated.Nodup) (solution : Model nodes symbol bindings.val.length bindings.val θ)
    (sound : draft.equations.Unifies θ)
    (principal : ∀ witness : Assignment, draft.equations.Unifies witness →
      ∀ v, (θ v).bind witness = witness v)
    (interpretation : Interp) (external : Assignment) :
    output.ValidInterp interpretation external ↔ draft.ValidInterp interpretation external := by
  let substituted := draft.toRow.substitute θ
  let renamed := substituted.rename (alphaName allocated)
  have columnsEq : output.columns = renamed.columns := by
    unfold renamed substituted Row.rename Row.substitute Row.transform
    rw [List.map_map]
    exact paired_map observed.columns _ fun a b checked =>
      Prod.ext checked.1.symm (checked.2.exact unique solution).1
  obtain ⟨read, fields, duplicate⟩ := observed.constraints
  have readEq : read = renamed.constraints := by
    change read = (draft.constraints.map (Term.bind θ)).map (Term.rename (alphaName allocated))
    rw [List.map_map]
    exact paired_map fields _ fun _ _ checked => (checked.exact unique solution).1
  have kept : output.ValidInterp interpretation external ↔ renamed.ValidInterp interpretation external := by
    simp only [Row.ValidInterp, Row.ValidAtInterp, columnsEq, ConstraintsAtInterp, duplicate, readEq]
  have invert : substituted.Supported (fun v => undoAlpha allocated (alphaName allocated v) = v) := by
    constructor
    · intro c present slot appears
      obtain ⟨old, inputMember, rfl⟩ := List.mem_map.mp present
      obtain ⟨_, _, checked⟩ := paired_left observed.columns inputMember
      exact undo_mem ((checked.exact unique solution).2 slot appears)
    · intro c present slot appears
      obtain ⟨old, inputMember, rfl⟩ := List.mem_map.mp present
      obtain ⟨_, checked⟩ := paired_left fields inputMember
      exact undo_mem ((checked.exact unique solution).2 slot appears)
  exact kept.trans ((alpha_exact_interp interpretation substituted _ _ invert external).trans
    (readback_exact_interp interpretation draft θ external sound principal))

theorem job_readback_exact {nodes : Slice Node} {bindings : Slice (Option View)}
    {allocated : List Nat} {symbol : Nat → Sym} {draft : Draft} {output : Row} {θ : Nat → Pat}
    (observed : RowReadbackAt nodes bindings allocated symbol draft.toRow output)
    (unique : allocated.Nodup) (solution : Model nodes symbol bindings.val.length bindings.val θ)
    (sound : draft.equations.Unifies θ)
    (principal : ∀ witness : Assignment, draft.equations.Unifies witness →
      ∀ v, (θ v).bind witness = witness v)
    (sorts : Sorts) (external : Assignment) :
    output.Valid sorts external ↔ draft.Valid sorts external :=
  job_readback_exact_interp observed unique solution sound principal sorts.interp external

end RwLogAnswers
