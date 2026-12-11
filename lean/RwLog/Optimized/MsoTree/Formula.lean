import Mathlib.Data.List.FinRange

/-!
# Monadic second-order formulas on a finite ordered input tree

First-order variables denote input nodes. Monadic variables denote finite
sets of those nodes. Each binder extends its environment at index zero.
-/

namespace RwLog.Optimized.MsoTree

structure Input (Symbol : Type) (size : Nat) where
  label : Fin size → Symbol
  child : Nat → Fin size → Fin size → Bool

inductive Formula (Symbol : Type) : Nat → Nat → Type where
  | truth {nodes sets : Nat} : Formula Symbol nodes sets
  | labeled {nodes sets : Nat} (symbol : Symbol) (node : Fin nodes) : Formula Symbol nodes sets
  | child {nodes sets : Nat} (position : Nat) (parent node : Fin nodes) : Formula Symbol nodes sets
  | same {nodes sets : Nat} (left right : Fin nodes) : Formula Symbol nodes sets
  | member {nodes sets : Nat} (node : Fin nodes) (set : Fin sets) : Formula Symbol nodes sets
  | negate {nodes sets : Nat} (body : Formula Symbol nodes sets) : Formula Symbol nodes sets
  | both {nodes sets : Nat} (left right : Formula Symbol nodes sets) : Formula Symbol nodes sets
  | chooseNode {nodes sets : Nat} (body : Formula Symbol (nodes + 1) sets) : Formula Symbol nodes sets
  | chooseSet {nodes sets : Nat} (body : Formula Symbol nodes (sets + 1)) : Formula Symbol nodes sets

def allSets : (size : Nat) → List (Fin size → Bool)
  | 0 => [Fin.elim0]
  | size + 1 => (allSets size).map (Fin.cons false) ++ (allSets size).map (Fin.cons true)

theorem allSets_length (size : Nat) : (allSets size).length = 2 ^ size := by
  induction size with
  | zero => rfl
  | succ size ih =>
    simp only [allSets, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allSets (size : Nat) (set : Fin size → Bool) : set ∈ allSets size := by
  induction size with
  | zero =>
    have empty : set = Fin.elim0 := funext fun i => i.elim0
    simp [allSets, empty]
  | succ size ih =>
    have consEq : Fin.cons (set 0) (fun i => set i.succ) = set := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have mem := ih (fun i => set i.succ)
    cases first : set 0 with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, first ▸ consEq⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, first ▸ consEq⟩)

section

variable {Symbol : Type} {size : Nat} (input : Input Symbol size)

def Formula.Holds : {nodes sets : Nat} → Formula Symbol nodes sets → (Fin nodes → Fin size) →
    (Fin sets → Fin size → Bool) → Prop
  | _, _, .truth, _, _ => True
  | _, _, .labeled symbol node, values, _ => input.label (values node) = symbol
  | _, _, .child position parent node, values, _ => input.child position (values parent) (values node) = true
  | _, _, .same left right, values, _ => values left = values right
  | _, _, .member node set, values, masks => masks set (values node) = true
  | _, _, .negate body, values, masks => ¬ body.Holds values masks
  | _, _, .both left right, values, masks => left.Holds values masks ∧ right.Holds values masks
  | _, _, .chooseNode body, values, masks => ∃ node, body.Holds (Fin.cons node values) masks
  | _, _, .chooseSet body, values, masks => ∃ set, body.Holds values (Fin.cons set masks)

def Formula.evaluate [DecidableEq Symbol] : {nodes sets : Nat} → Formula Symbol nodes sets → (Fin nodes → Fin size) →
    (Fin sets → Fin size → Bool) → Bool
  | _, _, .truth, _, _ => true
  | _, _, .labeled symbol node, values, _ => decide (input.label (values node) = symbol)
  | _, _, .child position parent node, values, _ => input.child position (values parent) (values node)
  | _, _, .same left right, values, _ => decide (values left = values right)
  | _, _, .member node set, values, masks => masks set (values node)
  | _, _, .negate body, values, masks => ! body.evaluate values masks
  | _, _, .both left right, values, masks => left.evaluate values masks && right.evaluate values masks
  | _, _, .chooseNode body, values, masks => (List.finRange size).any (fun node => body.evaluate (Fin.cons node values) masks)
  | _, _, .chooseSet body, values, masks => (allSets size).any (fun set => body.evaluate values (Fin.cons set masks))

theorem Formula.evaluate_iff [DecidableEq Symbol] {nodes sets : Nat} (formula : Formula Symbol nodes sets)
    (values : Fin nodes → Fin size) (masks : Fin sets → Fin size → Bool) :
    formula.evaluate input values masks = true ↔ formula.Holds input values masks := by
  induction formula with
  | truth => simp [evaluate, Holds]
  | labeled => simp [evaluate, Holds]
  | child => rfl
  | same => simp [evaluate, Holds]
  | member => rfl
  | negate _ ih => simp [evaluate, Holds, ← ih]
  | both _ _ ihLeft ihRight => simp [evaluate, Holds, ihLeft, ihRight]
  | chooseNode _ ih => simp [evaluate, Holds, List.any_eq_true, ih]
  | chooseSet _ ih => simp [evaluate, Holds, List.any_eq_true, ih, mem_allSets]

end

structure Interpretation (Symbol : Type) (labels copies slots : Nat) where
  domain : Formula Symbol 0 0
  label : Fin copies → Fin labels → Formula Symbol 1 0
  child : Fin copies → Fin copies → Fin slots → Formula Symbol 2 0

structure Relations (labels copies slots size : Nat) where
  label : Fin copies × Fin size → Fin labels → Bool
  child : Fin slots → Fin copies × Fin size → Fin copies × Fin size → Bool

def Interpretation.evaluate {Symbol : Type} [DecidableEq Symbol] {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (input : Input Symbol size) : Option (Relations labels copies slots size) :=
  if spec.domain.evaluate input Fin.elim0 Fin.elim0 then some {
    label := fun (copy, node) label => (spec.label copy label).evaluate input (Fin.cons node Fin.elim0) Fin.elim0
    child := fun slot (firstCopy, parent) (secondCopy, child) =>
      (spec.child firstCopy secondCopy slot).evaluate input (Fin.cons parent (Fin.cons child Fin.elim0)) Fin.elim0
  } else none

theorem Interpretation.evaluate_spec {Symbol : Type} [DecidableEq Symbol] {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (input : Input Symbol size) :
    match spec.evaluate input with
    | none => ¬ spec.domain.Holds input Fin.elim0 Fin.elim0
    | some output => spec.domain.Holds input Fin.elim0 Fin.elim0 ∧
      (∀ c x label, output.label (c, x) label = true ↔
        (spec.label c label).Holds input (Fin.cons x Fin.elim0) Fin.elim0) ∧
      ∀ c d slot x y, output.child slot (c, x) (d, y) = true ↔
        (spec.child c d slot).Holds input (Fin.cons x (Fin.cons y Fin.elim0)) Fin.elim0 := by
  by_cases domain : spec.domain.evaluate input Fin.elim0 Fin.elim0 = true
  · rw [evaluate, ite_eq_left domain]
    exact ⟨(spec.domain.evaluate_iff input _ _).mp domain,
      fun c x label => (spec.label c label).evaluate_iff input _ _,
      fun c d slot x y => (spec.child c d slot).evaluate_iff input _ _⟩
  · rw [evaluate, ite_eq_right domain]
    exact fun allowed => domain ((spec.domain.evaluate_iff input _ _).mpr allowed)

end RwLog.Optimized.MsoTree
