import RwLog.Optimized.MsoTree.FiniteView
import Mathlib.Data.List.ProdSigma

/-! Executable navigation of the ordered edges in a finite interpreted graph. -/

namespace RwLog.Optimized.MsoTree.Relations

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

private def nodeOrder : List (Vertex copies size) :=
  (List.finRange copies).product (List.finRange size)

private theorem mem_nodeOrder (node : Vertex copies size) :
    node ∈ nodeOrder (copies := copies) (size := size) := by
  cases node
  simp [nodeOrder]

def readLabel (node : Vertex copies size) : Option (Fin labels) :=
  (List.finRange labels).find? (graph.label node)

def readChild (position : Nat) (parent : Vertex copies size) : Option (Vertex copies size) :=
  if bound : position < slots then
    nodeOrder.find? (graph.child ⟨position, bound⟩ parent)
  else none

theorem readLabel_sound {node : Vertex copies size} {name : Fin labels}
    (found : graph.readLabel node = some name) : graph.label node name = true :=
  List.find?_some found

theorem readLabel_complete {arity : Fin labels → Nat} (rules : graph.Local arity)
    {node : Vertex copies size} {name : Fin labels} (present : graph.label node name = true) :
    graph.readLabel node = some name := by
  cases found : graph.readLabel node with
  | none =>
    have absent := List.find?_eq_none.mp found name (List.mem_finRange name)
    rw [present] at absent
    contradiction
  | some actual =>
    exact congrArg some (rules.1 node actual name (graph.readLabel_sound found) present)

theorem readLabel_exact {arity : Fin labels → Nat} (rules : graph.Local arity)
    {node : Vertex copies size} {name : Fin labels} :
    graph.readLabel node = some name ↔ graph.label node name = true :=
  ⟨graph.readLabel_sound, graph.readLabel_complete rules⟩

theorem readChild_sound {position : Nat} {parent node : Vertex copies size}
    (found : graph.readChild position parent = some node) : graph.structure.child position parent node := by
  unfold readChild at found
  split at found
  · rename_i bound
    exact ⟨⟨position, bound⟩, rfl, List.find?_some found⟩
  · contradiction

theorem readChild_complete {arity : Fin labels → Nat} (rules : graph.Local arity)
    {position : Nat} {parent node : Vertex copies size} (present : graph.structure.child position parent node) :
    graph.readChild position parent = some node := by
  obtain ⟨slot, rfl, present⟩ := present
  rw [readChild, dite_eq_left slot.isLt]
  have test : graph.child slot parent node = true := present
  cases found : nodeOrder.find? (graph.child slot parent) with
  | none =>
    have absent := List.find?_eq_none.mp found node (mem_nodeOrder node)
    rw [test] at absent
    contradiction
  | some actual =>
    exact congrArg some (rules.2.2.2.1 slot parent actual node (List.find?_some found) test)

theorem readChild_exact {arity : Fin labels → Nat} (rules : graph.Local arity)
    {position : Nat} {parent node : Vertex copies size} :
    graph.readChild position parent = some node ↔ graph.structure.child position parent node :=
  ⟨graph.readChild_sound, graph.readChild_complete rules⟩

def follow : Vertex copies size → List Nat → Option (Vertex copies size)
  | start, [] => some start
  | start, position :: path => (graph.readChild position start).bind (fun node => follow node path)

theorem follow_append (start : Vertex copies size) (left right : List Nat) :
    graph.follow start (left ++ right) = (graph.follow start left).bind (fun node => graph.follow node right) := by
  induction left generalizing start with
  | nil => rfl
  | cons position path ih =>
    simp only [List.cons_append, follow, ih, Option.bind_assoc]

theorem follow_snoc (start : Vertex copies size) (path : List Nat) (position : Nat) :
    graph.follow start (path ++ [position]) =
      (graph.follow start path).bind (graph.readChild position) := by
  rw [follow_append]
  congr 1
  funext node
  simp only [follow]
  cases graph.readChild position node <;> rfl

private theorem Ranked.no_readChild_to_root {arity : Fin labels → Nat} {root : Vertex copies size}
    (ranked : graph.Ranked arity root) {position : Nat} {parent : Vertex copies size}
    (found : graph.readChild position parent = some root) : False := by
  obtain ⟨slot, _, present⟩ := graph.readChild_sound found
  rw [ranked.rootRules.2 parent slot] at present
  contradiction

private theorem Ranked.follow_root {arity : Fin labels → Nat} {root : Vertex copies size}
    (ranked : graph.Ranked arity root) {path : List Nat}
    (found : graph.follow root path = some root) : path = [] := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton initial position ih =>
    rw [graph.follow_snoc] at found
    obtain ⟨parent, _, last⟩ := Option.bind_eq_some_iff.mp found
    exact False.elim (Ranked.no_readChild_to_root graph ranked last)

theorem Ranked.follow_injective {arity : Fin labels → Nat} {root : Vertex copies size}
    (ranked : graph.Ranked arity root) {first second : List Nat} {node : Vertex copies size}
    (left : graph.follow root first = some node) (right : graph.follow root second = some node) :
    first = second := by
  induction first using List.reverseRecOn generalizing second node with
  | nil =>
    have he : root = node := Option.some.inj left
    subst node
    exact (Ranked.follow_root graph ranked right).symm
  | append_singleton path position ih =>
    have nonempty : second ≠ [] := by
      intro he
      subst second
      have he : root = node := Option.some.inj right
      subst node
      have bad := Ranked.follow_root graph ranked left
      simp at bad
    have splitLast (xs : List Nat) (h : xs ≠ []) : ∃ ys z, xs = ys ++ [z] := by
      induction xs using List.reverseRecOn with
      | nil => exact False.elim (h rfl)
      | append_singleton ys z _ => exact ⟨ys, z, rfl⟩
    obtain ⟨otherPath, otherPosition, rfl⟩ := splitLast second nonempty
    rw [graph.follow_snoc] at left right
    obtain ⟨parent, hParent, last⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨other, hOther, otherLast⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨slot, hSlot, hEdge⟩ := graph.readChild_sound last
    obtain ⟨otherSlot, hOtherSlot, hOtherEdge⟩ := graph.readChild_sound otherLast
    obtain ⟨rfl, rfl⟩ := ranked.localRules.2.2.2.2 slot otherSlot parent other node hEdge hOtherEdge
    exact congrArg₂ (fun p last => p ++ [last]) (ih hParent hOther) (hSlot.symm.trans hOtherSlot)

theorem Ranked.exists_follow {arity : Fin labels → Nat} {root node : Vertex copies size}
    (ranked : graph.Ranked arity root) (active : graph.Active node) :
    ∃ path, graph.follow root path = some node := by
  have reachable := ranked.connected node active
  clear active
  induction reachable with
  | start => exact ⟨[], rfl⟩
  | @extend parent child _ edge ih =>
    obtain ⟨path, followed⟩ := ih
    obtain ⟨slot, found⟩ := edge
    exact ⟨path ++ [slot.val], by
      rw [graph.follow_snoc, followed, Option.bind_some]
      exact graph.readChild_complete ranked.localRules ⟨slot, rfl, found⟩⟩

theorem Ranked.follow_edge_exact {arity : Fin labels → Nat} {root parent node : Vertex copies size}
    (ranked : graph.Ranked arity root) {parentPath nodePath : List Nat} {position : Nat}
    (hParent : graph.follow root parentPath = some parent) (hNode : graph.follow root nodePath = some node) :
    nodePath = parentPath ++ [position] ↔ graph.structure.child position parent node := by
  have appendStep : graph.follow root (parentPath ++ [position]) = graph.readChild position parent := by
    rw [graph.follow_snoc, hParent, Option.bind_some]
  constructor
  · intro he
    rw [he, appendStep] at hNode
    exact graph.readChild_sound hNode
  · intro edge
    exact Ranked.follow_injective graph ranked hNode (appendStep.trans (graph.readChild_complete ranked.localRules edge))

end RwLog.Optimized.MsoTree.Relations
