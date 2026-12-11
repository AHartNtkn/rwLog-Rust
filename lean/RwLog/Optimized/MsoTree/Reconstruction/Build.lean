import RwLog.Optimized.MsoTree.Reconstruction.Navigation

/-! Reconstruct a checked ordered tree with one child table per node. -/

namespace RwLog.Optimized.MsoTree.Relations

open MacroTree

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

private theorem vector_ofFnM_read {α : Type} {n : Nat} {f : Fin n → Option α}
    {values : Vector α n} (h : Vector.ofFnM f = some values) :
    ∀ i : Fin n, f i = some values[i.val] := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ] at h
    obtain ⟨initial, hInitial, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last, hLast, result⟩ := Option.bind_eq_some_iff.mp rest
    have he : values = initial.push last := (Option.some.inj result).symm
    subst values
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last, Vector.getElem_push_last] using hLast
    · simpa only [Fin.val_castSucc, Vector.getElem_push_lt j.isLt] using ih hInitial j

private theorem vector_ofFnM_exists {α : Type} {n : Nat} {f : Fin n → Option α}
    (h : ∀ i, ∃ value, f i = some value) : ∃ values, Vector.ofFnM f = some values := by
  classical
  choose value exactValue using h
  have he : f = fun i => some (value i) := funext exactValue
  exact ⟨Vector.ofFn value, by rw [he]; exact Vector.ofFnM_pure⟩

/-- Expand at most the given depth, evaluating each child once in slot order. -/
def buildAt (arity : Fin labels → Nat) : Nat → Vertex copies size → Option (Tree arity)
  | 0, _ => none
  | fuel + 1, start => do
    let name ← graph.readLabel start
    if arity name ≤ slots then
      let children ← Vector.ofFnM (fun i : Fin (arity name) => do
        let child ← graph.readChild i.val start
        buildAt arity fuel child)
      some (.node name (fun i => children[i.val]))
    else none

private theorem buildAt_parts (arity : Fin labels → Nat) {fuel : Nat} {start : Vertex copies size}
    {tree : Tree arity} (built : graph.buildAt arity (fuel + 1) start = some tree) :
    ∃ (name : Fin labels) (children : Fin (arity name) → Tree arity),
      tree = .node name children ∧ graph.readLabel start = some name ∧
      ∀ i, ∃ child, graph.readChild i.val start = some child ∧ graph.buildAt arity fuel child = some (children i) := by
  unfold buildAt at built
  obtain ⟨name, hName, hRest⟩ := Option.bind_eq_some_iff.mp built
  split at hRest
  · obtain ⟨children, hChildren, hTree⟩ := Option.bind_eq_some_iff.mp hRest
    refine ⟨name, _, (Option.some.inj hTree).symm, hName, fun i => ?_⟩
    exact Option.bind_eq_some_iff.mp (vector_ofFnM_read hChildren i)
  · contradiction

private theorem path_trace {arity : Fin labels → Nat} {root node : Vertex copies size} {depth : Nat}
    (ranked : graph.Ranked arity root) (path : graph.PathLength root node depth) :
    ∃ nodes : List (Vertex copies size), nodes.length = depth + 1 ∧ nodes.Nodup ∧
      ∀ n ∈ nodes, ∃ length ≤ depth, graph.PathLength root n length := by
  induction path with
  | start =>
    refine ⟨[root], rfl, by simp, ?_⟩
    intro n hn
    have he := List.mem_singleton.mp hn
    subst n
    exact ⟨0, le_rfl, .start⟩
  | @extend parent child length path edge ih =>
    obtain ⟨nodes, hLength, hUnique, hNodes⟩ := ih
    have hNext : graph.PathLength root child (length + 1) := .extend path edge
    have unseen : child ∉ nodes := by
      intro hSeen
      obtain ⟨earlier, hEarlier, hPath⟩ := hNodes child hSeen
      have he := Ranked.path_length_unique graph ranked hPath hNext
      omega
    refine ⟨nodes ++ [child], by simp [hLength], hUnique.append (by simp) (by simpa using unseen), ?_⟩
    intro n hn
    rcases List.mem_append.mp hn with old | last
    · obtain ⟨earlier, hEarlier, hPath⟩ := hNodes n old
      exact ⟨earlier, by omega, hPath⟩
    · have he := List.mem_singleton.mp last
      subst n
      exact ⟨length + 1, le_rfl, hNext⟩

theorem Ranked.pathLength_lt {arity : Fin labels → Nat} {root node : Vertex copies size} {depth : Nat}
    (ranked : graph.Ranked arity root) (path : graph.PathLength root node depth) :
    depth < copies * size := by
  obtain ⟨nodes, hLength, hUnique, _⟩ := graph.path_trace ranked path
  have hCard := Finset.card_le_univ nodes.toFinset
  rw [List.toFinset_card_of_nodup hUnique, hLength] at hCard
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hCard
  omega

theorem Ranked.buildAt_exists {arity : Fin labels → Nat} {root start : Vertex copies size} {fuel depth : Nat}
    (ranked : graph.Ranked arity root) (path : graph.PathLength root start depth)
    (active : graph.Active start) (enough : copies * size ≤ depth + fuel) :
    ∃ tree, graph.buildAt arity fuel start = some tree := by
  induction fuel generalizing start depth with
  | zero =>
    have hBound := Ranked.pathLength_lt graph ranked path
    omega
  | succ fuel ih =>
    obtain ⟨name, present⟩ := active
    obtain ⟨bound, children⟩ := ranked.localRules.2.1 start name present
    have every (i : Fin (arity name)) : ∃ tree,
        (do
          let child ← graph.readChild i.val start
          graph.buildAt arity fuel child) = some tree := by
      let slot : Fin slots := ⟨i.val, i.isLt.trans_le bound⟩
      obtain ⟨child, edge⟩ := children slot i.isLt
      have hActive := (ranked.localRules.2.2.1 slot start child edge).2.1
      obtain ⟨tree, hTree⟩ := ih (.extend path ⟨slot, edge⟩) hActive (by omega)
      have hChild : graph.readChild i.val start = some child :=
        graph.readChild_complete ranked.localRules ⟨slot, rfl, edge⟩
      refine ⟨tree, ?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨child, hChild, hTree⟩
    obtain ⟨chosen, hChosen⟩ := vector_ofFnM_exists every
    refine ⟨.node name (fun i => chosen[i.val]), ?_⟩
    rw [buildAt]
    refine Option.bind_eq_some_iff.mpr ⟨name, graph.readLabel_complete ranked.localRules present, ?_⟩
    rw [ite_eq_left bound]
    exact Option.bind_eq_some_iff.mpr ⟨chosen, hChosen, rfl⟩

theorem buildAt_address {arity : Fin labels → Nat} (rules : graph.Local arity)
    {fuel : Nat} {node : Vertex copies size} {tree : Tree arity} (built : graph.buildAt arity fuel node = some tree)
    (path : List Nat) :
    tree.atAddress path = (graph.follow node path).bind graph.readLabel := by
  induction fuel generalizing node tree path with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨name, children, rfl, label, hChildren⟩ := graph.buildAt_parts arity built
    cases path with
    | nil => simp [Tree.atAddress, Tree.rootLabel, follow, label]
    | cons i rest =>
      by_cases bound : i < arity name
      · obtain ⟨child, hChild, hTree⟩ := hChildren ⟨i, bound⟩
        simp only [Tree.atAddress, dite_eq_left bound, follow, hChild, Option.bind_some]
        exact ih hTree rest
      · have absent : graph.readChild i node = none := by
          cases result : graph.readChild i node with
          | none => rfl
          | some child =>
            obtain ⟨slot, hSlot, edge⟩ := graph.readChild_sound result
            have slotBound := (rules.2.2.1 slot node child edge).2.2 name (graph.readLabel_sound label)
            exact False.elim (bound (hSlot ▸ slotBound))
        simp [Tree.atAddress, follow, bound, absent]

end RwLog.Optimized.MsoTree.Relations
