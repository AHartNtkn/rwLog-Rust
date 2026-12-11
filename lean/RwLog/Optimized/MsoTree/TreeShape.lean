import RwLog.Optimized.MsoTree.Equivalence

/-! A singleton ranked tree language expressed directly as an MSO sentence. -/

namespace RwLog.Optimized.MsoTree

open MacroTree Formula

variable {Symbol : Type} {arity : Symbol → Nat}

private def shapeAt : Tree arity → Formula Symbol 1 0
  | .node label children => .both (.labeled label 0)
      (everyFin (arity label) fun index => .chooseNode (.both (.child index.val 1 0)
        ((shapeAt (children index)).rename (fun _ => 0) Fin.elim0)))

private theorem shapeAt_exact (expected actual : Tree arity) (path : List Nat) :
    (shapeAt expected).HoldsOn actual.structure (Fin.cons path Fin.elim0) Fin.elim0 ↔
      actual.subtreeAt path = some expected := by
  induction expected generalizing path with
  | node label children ih =>
    rw [shapeAt]
    change (actual.atAddress path = some label ∧
      (everyFin (arity label) fun index => .chooseNode (.both (.child index.val 1 0)
        ((shapeAt (children index)).rename (fun _ => 0) Fin.elim0))).HoldsOn
          actual.structure (Fin.cons path Fin.elim0) Fin.elim0) ↔ _
    rw [holdsOn_everyFin]
    have atChildren (index : Fin (arity label)) :
        (chooseNode (.both (.child index.val 1 0) ((shapeAt (children index)).rename (fun _ => 0) Fin.elim0))).HoldsOn
          actual.structure (Fin.cons path Fin.elim0) Fin.elim0 ↔
        actual.structure.active path ∧ actual.subtreeAt (path ++ [index.val]) = some (children index) := by
      have reindex (child : List Nat) :
          ((Fin.cons child (Fin.cons path Fin.elim0) : Fin 2 → List Nat) ∘ (fun _ : Fin 1 => (0 : Fin 2))) =
            Fin.cons child Fin.elim0 := funext fun v => Fin.cases rfl (fun impossible => impossible.elim0) v
      have freeSets : (Fin.elim0 : Fin 0 → List Nat → Bool) ∘ (Fin.elim0 : Fin 0 → Fin 0) =
          Fin.elim0 := funext fun i => i.elim0
      change (∃ child, actual.structure.active child ∧ actual.structure.child index.val path child ∧
        ((shapeAt (children index)).rename (fun _ => 0) Fin.elim0).HoldsOn actual.structure
          (Fin.cons child (Fin.cons path Fin.elim0)) Fin.elim0) ↔ _
      simp only [holdsOn_rename, reindex, freeSets, ih index]
      constructor
      · rintro ⟨_, _, ⟨rfl, parent, _⟩, same⟩
        exact ⟨parent, same⟩
      · rintro ⟨parent, same⟩
        have live : actual.structure.active (path ++ [index.val]) := by
          exact ⟨(children index).rootLabel, by rw [Tree.atAddress_subtree, same, Option.map_some]⟩
        exact ⟨_, live, ⟨rfl, parent, live⟩, same⟩
    simp only [atChildren]
    constructor
    · rintro ⟨root, descendants⟩
      rw [Tree.atAddress_subtree] at root
      cases located : actual.subtreeAt path with
      | none => simp [located] at root
      | some other =>
        cases other with
        | node otherLabel otherChildren =>
          rw [located, Option.map_some] at root
          have sameLabel : otherLabel = label := Option.some.inj root
          subst otherLabel
          congr 2
          funext index
          exact Option.some.inj ((Tree.subtreeAt_child located index).symm.trans (descendants index).2)
    · intro found
      refine ⟨?_, fun index => ⟨?_, Tree.subtreeAt_child found index⟩⟩
      · rw [Tree.atAddress_subtree, found, Option.map_some]
        rfl
      · exact ⟨label, by rw [Tree.atAddress_subtree, found, Option.map_some]; rfl⟩

private def rootAt (slots : Nat) : Formula Symbol 1 0 :=
  everyNode (everyFin slots fun index => .negate (.child index.val 0 1))

private theorem rootAt_exact (slots : Nat) (bounded : ∀ label, arity label ≤ slots) (tree : Tree arity)
    (path : List Nat) (present : tree.structure.active path) :
    (rootAt (Symbol := Symbol) slots).HoldsOn tree.structure (Fin.cons path Fin.elim0) Fin.elim0 ↔ path = [] := by
  simp only [rootAt, holdsOn_everyNode, holdsOn_everyFin, HoldsOn, Fin.cons_zero, Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
  constructor
  · intro noEdge
    induction path using List.reverseRecOn with
    | nil => rfl
    | append_singleton parent position _ =>
      obtain ⟨label, found, within⟩ := Tree.active_child present
      let index : Fin slots := ⟨position, lt_of_lt_of_le within (bounded label)⟩
      exact (noEdge parent ⟨label, found⟩ index ⟨rfl, ⟨label, found⟩, present⟩).elim
  · rintro rfl parent _ index edge
    have impossible : ([] : List Nat) = parent ++ [index.val] := edge.1
    simp at impossible

def treeSentence (slots : Nat) (tree : Tree arity) : Formula Symbol 0 0 :=
  .chooseNode (.both (rootAt slots) (shapeAt tree))

theorem treeSentence_exact (slots : Nat) (bounded : ∀ label, arity label ≤ slots) (expected actual : Tree arity) :
    (treeSentence slots expected).HoldsOn actual.structure Fin.elim0 Fin.elim0 ↔ actual = expected := by
  change (∃ path, actual.structure.active path ∧
      (rootAt slots).HoldsOn actual.structure (Fin.cons path Fin.elim0) Fin.elim0 ∧
      (shapeAt expected).HoldsOn actual.structure (Fin.cons path Fin.elim0) Fin.elim0) ↔ _
  simp only [shapeAt_exact]
  constructor
  · rintro ⟨path, present, root, found⟩
    obtain rfl := (rootAt_exact slots bounded actual path present).mp root
    exact Option.some.inj (by simpa only [Tree.subtreeAt] using found)
  · rintro rfl
    have atRoot : actual.atAddress [] = some actual.rootLabel := by
      cases actual with
      | node label children => rfl
    have present : actual.structure.active [] := ⟨actual.rootLabel, atRoot⟩
    exact ⟨[], present, (rootAt_exact slots bounded actual [] present).mpr rfl, by simp only [Tree.subtreeAt]⟩

end RwLog.Optimized.MsoTree
