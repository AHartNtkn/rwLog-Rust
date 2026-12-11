import RwLog.Optimized.MsoTree.Paths
import RwLog.Optimized.MacroTree.Marked
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! A singleton marker denotes one actual node address. -/

namespace RwLog.Optimized.MacroTree

variable {Label : Type} {arity : Label → Nat}

private def markedChildren {n : Nat} (children : Fin n → List (List Nat)) : List (List Nat) :=
  (List.finRange n).flatMap fun i => (children i).map (i.val :: ·)

def Tree.markedPaths (mark : Label → Bool) (tree : Tree arity) : List (List Nat) :=
  tree.fold fun label children =>
    if mark label then [] :: markedChildren children else markedChildren children

theorem Tree.markedPaths_node (mark : Label → Bool) (label : Label) (children : Fin (arity label) → Tree arity) :
    (.node label children : Tree arity).markedPaths mark =
      if mark label then [] :: markedChildren (fun i => (children i).markedPaths mark)
      else markedChildren (fun i => (children i).markedPaths mark) :=
  Tree.fold_node _ _ _

private theorem nil_notMem_markedChildren {n : Nat} (children : Fin n → List (List Nat)) :
    [] ∉ markedChildren children := by
  simp [markedChildren, List.mem_flatMap]

private theorem mem_cons_markedChildren {n : Nat} (children : Fin n → List (List Nat)) (i : Nat) (path : List Nat) :
    i :: path ∈ markedChildren children ↔ ∃ valid : i < n, path ∈ children ⟨i, valid⟩ := by
  simp only [markedChildren, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.cons.injEq]
  constructor
  · rintro ⟨index, other, found, indexEq, rfl⟩
    have bound : i < n := indexEq ▸ index.isLt
    obtain rfl : index = ⟨i, bound⟩ := Fin.ext indexEq
    exact ⟨bound, found⟩
  · rintro ⟨valid, found⟩
    exact ⟨⟨i, valid⟩, path, found, rfl, rfl⟩

theorem Tree.mem_markedPaths (mark : Label → Bool) (tree : Tree arity) (path : List Nat) :
    path ∈ tree.markedPaths mark ↔ ∃ label, tree.atAddress path = some label ∧ mark label = true := by
  induction tree generalizing path with
  | node label children ih =>
    rw [Tree.markedPaths_node]
    cases path with
    | nil =>
      by_cases checked : mark label = true <;> simp [checked, Tree.atAddress, Tree.rootLabel, nil_notMem_markedChildren]
    | cons index rest =>
      have childOnly : (index :: rest ∈
          if mark label then [] :: markedChildren (fun i => (children i).markedPaths mark)
            else markedChildren (fun i => (children i).markedPaths mark)) ↔
          index :: rest ∈ markedChildren (fun i => (children i).markedPaths mark) := by
        split <;> simp
      rw [childOnly, mem_cons_markedChildren]
      unfold Tree.atAddress
      by_cases within : index < arity label
      · simp only [dite_eq_left within]
        exact ⟨fun ⟨_, found⟩ => (ih ⟨index, within⟩ rest).mp found,
          fun found => ⟨within, (ih ⟨index, within⟩ rest).mpr found⟩⟩
      · simp [within]

theorem Tree.markedPaths_nodup (mark : Label → Bool) (tree : Tree arity) : (tree.markedPaths mark).Nodup := by
  induction tree with
  | node label children ih =>
    have distinct : (markedChildren (fun i => (children i).markedPaths mark)).Nodup := by
      unfold markedChildren
      apply List.nodup_flatMap.mpr
      refine ⟨fun i _ => (ih i).map (fun _ _ same => (List.cons.inj same).2), ?_⟩
      apply (List.nodup_finRange _).imp
      intro i j unequal path left right
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨b, _, same⟩ := List.mem_map.mp right
      exact unequal (Fin.ext (List.cons.inj same).1.symm)
    rw [Tree.markedPaths_node]
    split
    · exact List.nodup_cons.mpr ⟨nil_notMem_markedChildren _, distinct⟩
    · exact distinct

theorem Tree.markedPaths_length (mark : Label → Bool) (tree : Tree arity) :
    (tree.markedPaths mark).length = markCount mark tree := by
  induction tree with
  | node label children ih =>
    have size : (markedChildren (fun i => (children i).markedPaths mark)).length =
        (List.ofFn (fun i => markCount mark (children i))).sum := by
      simp only [markedChildren, List.length_flatMap, List.length_map, ih, List.ofFn_eq_map]
    have nodeCount : markCount mark (.node label children) =
        (mark label).toNat + (List.ofFn (fun i => markCount mark (children i))).sum := Tree.fold_node _ _ _
    rw [Tree.markedPaths_node, nodeCount]
    cases mark label <;> simp [size, Nat.add_comm]

theorem Tree.markCount_one_iff (mark : Label → Bool) (tree : Tree arity) :
    markCount mark tree = 1 ↔ ∃ path, (∃ label, tree.atAddress path = some label ∧ mark label = true) ∧
      ∀ other, (∃ label, tree.atAddress other = some label ∧ mark label = true) → other = path := by
  rw [← Tree.markedPaths_length, List.length_eq_one_iff]
  constructor
  · rintro ⟨path, written⟩
    refine ⟨path, (Tree.mem_markedPaths _ _ _).mp (by simp [written]), ?_⟩
    intro other found
    have present := (Tree.mem_markedPaths _ _ _).mpr found
    simpa [written] using present
  · rintro ⟨path, present, unique⟩
    have known := (Tree.mem_markedPaths _ _ _).mpr present
    have distinct := tree.markedPaths_nodup mark
    cases values : tree.markedPaths mark with
    | nil => simp [values] at known
    | cons first tail =>
      have firstEq : first = path := unique _ ((Tree.mem_markedPaths _ _ _).mp (by simp [values]))
      subst first
      have only : tail = [] := by
        cases tail with
        | nil => rfl
        | cons second rest =>
          have again : second = path := unique _ ((Tree.mem_markedPaths _ _ _).mp (by simp [values]))
          obtain rfl := again
          rw [values] at distinct
          simp at distinct
      exact ⟨path, by simp [only]⟩

end RwLog.Optimized.MacroTree
