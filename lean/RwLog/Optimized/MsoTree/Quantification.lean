import RwLog.Optimized.MsoTree.Structure

/-! Finite disjunctions and simultaneous quantification for a fixed copy set. -/

namespace RwLog.Optimized.MsoTree

def Formula.either {Symbol : Type} {nodes sets : Nat} (left right : Formula Symbol nodes sets) :
    Formula Symbol nodes sets := .negate (.both (.negate left) (.negate right))

def Formula.anyOf {Symbol : Type} {nodes sets : Nat} (alternatives : List (Formula Symbol nodes sets)) :
    Formula Symbol nodes sets := alternatives.foldr Formula.either (.negate .truth)

theorem Formula.holdsOn_anyOf {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (alternatives : List (Formula Symbol nodes sets)) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (Formula.anyOf alternatives).HoldsOn graph values masks ↔ ∃ option ∈ alternatives, option.HoldsOn graph values masks := by
  classical
  induction alternatives with
  | nil => simp [anyOf, HoldsOn]
  | cons first rest ih =>
    change (Formula.either first (Formula.anyOf rest)).HoldsOn graph values masks ↔ _
    rw [either, HoldsOn, HoldsOn, HoldsOn, HoldsOn, not_and_or, not_not, not_not, ih]
    simp [List.mem_cons]

def prepend {V : Type} {tail : Nat} : (count : Nat) → (Fin count → V) → (Fin tail → V) → Fin (tail + count) → V
  | 0, _, old => old
  | n + 1, fresh, old => Fin.cons (fresh 0) (prepend n (fun i => fresh i.succ) old)

def firstIndex {count tail : Nat} (index : Fin count) : Fin (tail + count) :=
  ⟨index.val, by omega⟩

def restIndex {tail : Nat} (count : Nat) (index : Fin tail) : Fin (tail + count) :=
  ⟨count + index.val, by omega⟩

theorem prepend_first {V : Type} {tail count : Nat} (fresh : Fin count → V) (old : Fin tail → V) (index : Fin count) :
    prepend count fresh old (firstIndex index) = fresh index := by
  induction count with
  | zero => exact index.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) index
    · rfl
    · have firstSucc : firstIndex (tail := tail) i.succ = (firstIndex i).succ := rfl
      rw [firstSucc, prepend, Fin.cons_succ]
      exact ih _ i

theorem prepend_rest {V : Type} {tail count : Nat} (fresh : Fin count → V) (old : Fin tail → V) (index : Fin tail) :
    prepend count fresh old (restIndex count index) = old index := by
  induction count with
  | zero =>
    have same : restIndex 0 index = index := Fin.ext (Nat.zero_add index.val)
    change old (restIndex 0 index) = old index
    rw [same]
  | succ n ih =>
    have restSucc : restIndex (n + 1) index = (restIndex n index).succ := by
      apply Fin.ext
      simp only [restIndex, Fin.val_succ]
      omega
    rw [restSucc, prepend, Fin.cons_succ]
    exact ih _

def Formula.chooseSets {Symbol : Type} {nodes sets : Nat} : (count : Nat) → Formula Symbol nodes (sets + count) →
    Formula Symbol nodes sets
  | 0, body => body
  | n + 1, body => chooseSets n (.chooseSet body)

theorem Formula.holdsOn_chooseSets {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (count : Nat) (formula : Formula Symbol nodes (sets + count)) (values : Fin nodes → Node)
    (masks : Fin sets → Node → Bool) :
    (formula.chooseSets count).HoldsOn graph values masks ↔
      ∃ new, formula.HoldsOn graph values (prepend count new masks) := by
  induction count with
  | zero =>
    exact ⟨fun holds => ⟨Fin.elim0, holds⟩, fun ⟨_, holds⟩ => holds⟩
  | succ n ih =>
    rw [chooseSets, ih]
    change (∃ tail head, formula.HoldsOn graph values (Fin.cons head (prepend n tail masks))) ↔ _
    constructor
    · rintro ⟨tail, head, holds⟩
      exact ⟨Fin.cons head tail, by simpa only [prepend, Fin.cons_zero, Fin.cons_succ] using holds⟩
    · rintro ⟨fresh, holds⟩
      exact ⟨fun j => fresh j.succ, fresh 0, holds⟩

end RwLog.Optimized.MsoTree
