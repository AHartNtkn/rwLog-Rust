import RwLog.Optimized.MsoTree.PreorderFormula
import RwLog.Optimized.MsoTree.PreorderAddress

/-! A ranked MSO graph orders its vertices by the preorder indices of the reconstructed tree. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

private theorem lex_split (left right : List Nat) : List.Lex (· < ·) left right ↔
    (∃ suffix, suffix ≠ [] ∧ right = left ++ suffix) ∨
    ∃ common i j first second, i < j ∧ left = common ++ i :: first ∧ right = common ++ j :: second := by
  constructor
  · intro earlier
    induction earlier with
    | nil => exact .inl ⟨_, List.cons_ne_nil _ _, rfl⟩
    | rel smaller => exact .inr ⟨[], _, _, _, _, smaller, rfl, rfl⟩
    | @cons head first second _ ih =>
      rcases ih with ⟨suffix, nonempty, rfl⟩ | ⟨common, i, j, firstTail, secondTail, smaller, rfl, rfl⟩
      · exact .inl ⟨suffix, nonempty, rfl⟩
      · exact .inr ⟨head :: common, i, j, firstTail, secondTail, smaller, rfl, rfl⟩
  · rintro (⟨suffix, nonempty, rfl⟩ | ⟨common, i, j, first, second, smaller, rfl, rfl⟩)
    · induction left with
      | nil => cases suffix with
        | nil => contradiction
        | cons _ _ => exact .nil
      | cons _ _ ih => exact .cons ih
    · induction common with
      | nil => exact .rel smaller
      | cons _ _ ih => exact .cons ih

namespace Relations

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

private theorem reach_after_edge {start middle last : Vertex copies size}
    (edge : graph.Edge start middle) (rest : graph.Reach middle last) : graph.Reach start last := by
  induction rest with
  | start => exact .extend .start edge
  | extend _ next ih => exact .extend ih next

private theorem reach_follow {arity : Fin labels → Nat} (rules : graph.Local arity)
    {start finish : Vertex copies size} : graph.Reach start finish ↔ ∃ path, graph.follow start path = some finish := by
  constructor
  · intro reachable
    induction reachable with
    | start => exact ⟨[], rfl⟩
    | extend _ edge ih =>
      obtain ⟨path, followed⟩ := ih
      obtain ⟨slot, present⟩ := edge
      refine ⟨path ++ [slot.val], ?_⟩
      rw [graph.follow_snoc, followed, Option.bind_some]
      exact graph.readChild_complete rules ⟨slot, rfl, present⟩
  · rintro ⟨path, followed⟩
    induction path generalizing start with
    | nil =>
      obtain rfl := Option.some.inj followed
      exact .start
    | cons position path ih =>
      obtain ⟨child, step, rest⟩ := Option.bind_eq_some_iff.mp followed
      obtain ⟨slot, _, present⟩ := graph.readChild_sound step
      exact graph.reach_after_edge ⟨slot, present⟩ (ih rest)

private theorem branch_path {arity : Fin labels → Nat} {root parent child finish : Vertex copies size}
    (ranked : graph.Ranked arity root) {common : List Nat} (parentAt : graph.follow root common = some parent)
    (slot : Fin slots) (edge : graph.child slot parent child = true) (path : List Nat) (follows : graph.follow child path = some finish) :
    graph.follow root (common ++ slot.val :: path) = some finish := by
  rw [graph.follow_append, parentAt, Option.bind_some]
  change (graph.readChild slot.val parent).bind (fun next => graph.follow next path) = _
  rw [graph.readChild_complete ranked.localRules ⟨slot, rfl, edge⟩, Option.bind_some, follows]

private theorem branch_split {root finish : Vertex copies size} {common path : List Nat} {position : Nat}
    (followed : graph.follow root (common ++ position :: path) = some finish) :
    ∃ parent child, graph.follow root common = some parent ∧ graph.follow child path = some finish ∧
      ∃ slot : Fin slots, slot.val = position ∧ graph.child slot parent child = true := by
  rw [graph.follow_append] at followed
  obtain ⟨parent, prefixPath, rest⟩ := Option.bind_eq_some_iff.mp followed
  obtain ⟨child, step, suffix⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨parent, child, prefixPath, suffix, graph.readChild_sound step⟩

theorem preorderBefore_addresses {arity : Fin labels → Nat} {root : Vertex copies size}
    (ranked : graph.Ranked arity root) {left right : List Nat} {first second : Vertex copies size}
    (firstAt : graph.follow root left = some first) (secondAt : graph.follow root right = some second) :
    (Formula.preorderBefore (Symbol := Fin labels) (sets := 0) slots (0 : Fin 2) 1).HoldsOn graph.structure
      (Fin.cons first (Fin.cons second Fin.elim0)) Fin.elim0 ↔ List.Lex (· < ·) left right := by
  rw [Formula.preorderBefore_exact graph ranked, lex_split]
  simp only [Fin.cons_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ]
  constructor
  · rintro (⟨reaches, distinct⟩ | ⟨parent, leftChild, rightChild, active, _, _, i, j, smaller, leftEdge, rightEdge, reachesLeft, reachesRight⟩)
    · obtain ⟨suffix, continued⟩ := (graph.reach_follow ranked.localRules).mp reaches
      have complete : graph.follow root (left ++ suffix) = some second := by
        rw [graph.follow_append, firstAt, Option.bind_some, continued]
      refine .inl ⟨suffix, ?_, Ranked.follow_injective graph ranked secondAt complete⟩
      rintro rfl
      exact distinct (Option.some.inj continued)
    · obtain ⟨common, parentAt⟩ := Ranked.exists_follow graph ranked active
      obtain ⟨leftTail, continuedLeft⟩ := (graph.reach_follow ranked.localRules).mp reachesLeft
      obtain ⟨rightTail, continuedRight⟩ := (graph.reach_follow ranked.localRules).mp reachesRight
      have leftPath := graph.branch_path ranked parentAt i leftEdge leftTail continuedLeft
      have rightPath := graph.branch_path ranked parentAt j rightEdge rightTail continuedRight
      exact .inr ⟨common, i.val, j.val, leftTail, rightTail, smaller,
        Ranked.follow_injective graph ranked firstAt leftPath, Ranked.follow_injective graph ranked secondAt rightPath⟩
  · rintro (⟨suffix, nonempty, rfl⟩ | ⟨common, i, j, leftTail, rightTail, smaller, rfl, rfl⟩)
    · rw [graph.follow_append, firstAt, Option.bind_some] at secondAt
      refine .inl ⟨(graph.reach_follow ranked.localRules).mpr ⟨suffix, secondAt⟩, ?_⟩
      intro equal
      have complete : graph.follow root (left ++ suffix) = some first := by
        rw [graph.follow_append, firstAt, Option.bind_some, secondAt, equal]
      have same := Ranked.follow_injective graph ranked firstAt complete
      have lengths := congrArg List.length same
      simp only [List.length_append] at lengths
      exact nonempty (List.length_eq_zero_iff.mp (by omega))
    · obtain ⟨parent, leftChild, parentAt, leftContinues, leftSlot, leftPosition, leftEdge⟩ := graph.branch_split firstAt
      obtain ⟨other, rightChild, otherAt, rightContinues, rightSlot, rightPosition, rightEdge⟩ := graph.branch_split secondAt
      have sameParent : other = parent := Option.some.inj (otherAt.symm.trans parentAt)
      have rightEdgeAtParent : graph.child rightSlot parent rightChild = true := by
        rwa [← sameParent]
      obtain ⟨parentLive, leftLive, _⟩ := ranked.localRules.2.2.1 leftSlot parent leftChild leftEdge
      obtain ⟨_, rightLive, _⟩ := ranked.localRules.2.2.1 rightSlot parent rightChild rightEdgeAtParent
      have slotsBefore : leftSlot < rightSlot := by
        change leftSlot.val < rightSlot.val
        rwa [leftPosition, rightPosition]
      exact .inr ⟨parent, leftChild, rightChild, parentLive, leftLive, rightLive, leftSlot, rightSlot,
        slotsBefore, leftEdge, rightEdgeAtParent,
        (graph.reach_follow ranked.localRules).mpr ⟨leftTail, leftContinues⟩,
        (graph.reach_follow ranked.localRules).mpr ⟨rightTail, rightContinues⟩⟩

theorem reconstruct_preorder_index {arity : Fin labels → Nat} {tree : Tree arity} {root : Vertex copies size}
    (checked : graph.check arity = some root) (reconstructed : graph.reconstruct arity = some tree)
    (left right : Fin tree.addresses.length) :
    (Formula.preorderBefore (Symbol := Fin labels) (sets := 0) slots (0 : Fin 2) 1).HoldsOn graph.structure
      (Fin.cons (graph.atIndex root tree left) (Fin.cons (graph.atIndex root tree right) Fin.elim0)) Fin.elim0 ↔ left.val < right.val := by
  have ranked := graph.check_sound arity checked
  rw [reconstruct, checked, Option.bind_some] at reconstructed
  have coordinate (i : Fin tree.addresses.length) :
      graph.follow root (tree.coordinate i) = some (graph.atIndex root tree i) := by
    obtain ⟨name, hName⟩ := tree.flatten_exact.active i
    change tree.atAddress (tree.coordinate i) = some name at hName
    rw [graph.buildAt_address ranked.localRules reconstructed] at hName
    obtain ⟨node, followed, _⟩ := Option.bind_eq_some_iff.mp hName
    simp [atIndex, followed]
  exact (graph.preorderBefore_addresses ranked (coordinate left) (coordinate right)).trans (tree.coordinate_before left right)

end Relations
end RwLog.Optimized.MsoTree
