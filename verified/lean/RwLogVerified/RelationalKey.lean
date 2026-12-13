import RwLogVerified.RelationalTrie

/-! Exact keys for projected rows and separator-restricted demands.
A word is recorded in reverse, so appending a label is a constructor. -/

namespace RwLogVerified.RelationalKey

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational
open RelationalTrie (At addEdge ExtendEffect)
open RelationalIndex (LoopRun)

abbrev Edges := Nat → Nat → Option Usize

structure Tree (arena : trie.Trie) (edges : Edges) : Prop where
  stored : At arena edges
  root : 0 < arena.nodes.val.length
  noParent : ∀ ⦃p l⦄, edges p l ≠ some 0#usize
  unique : ∀ ⦃p q l m c⦄, edges p l = some c → edges q m = some c → p = q ∧ l = m

theorem join_initial :
    ∃ state, join.Join.new = .ok state ∧ Tree state.keys (fun _ _ => none) ∧
      RelationalIndex.At state.by_key (fun _ => none) ∧ state.fibers.val = [] := by
  obtain ⟨empty, made, valid⟩ := RelationalTrie.new_at
  have zero : empty.nodes.val = [] := by
    cases Result.ok_injective (show (ok ({ nodes := alloc.vec.Vec.new _ } : trie.Trie)) =
      .ok empty from made)
    rfl
  obtain ⟨id, arena, branch, rooted, _, listed, _, indexed⟩ :=
    RelationalTrie.root_exact valid (by rw [zero]; change 0 < Usize.max; scalar_tac)
  obtain ⟨map, created, clearMap, _⟩ := RelationalIndex.new_at
  have tree : Tree arena (fun _ _ => none) :=
    ⟨indexed, by simp [listed], fun _ _ h => by contradiction, fun _ _ _ _ _ h => by contradiction⟩
  refine ⟨⟨arena, map, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _⟩, ?_, tree, clearMap, rfl⟩
  simp only [join.Join.new, made, bind_ok, rooted, created]
  rfl

def Keeps (before after : Edges) : Prop :=
  ∀ ⦃p l c⦄, before p l = some c → after p l = some c

inductive Word (edges : Edges) : List Usize → Usize → Prop where
  | root : Word edges [] 0#usize
  | child {word parent label child} (prior : Word edges word parent)
      (edge : edges parent.val label.val = some child) : Word edges (label :: word) child

theorem Word.keep {before after : Edges} {word id}
    (w : Word before word id) (extendsMap : Keeps before after) : Word after word id := by
  induction w with
  | root => exact .root
  | child _ edge ih => exact .child ih (extendsMap edge)

theorem Word.identity {arena edges a b i j}
    (valid : Tree arena edges) (left : Word edges a i) (right : Word edges b j) :
    i = j ↔ a = b := by
  induction left generalizing b j with
  | root =>
    cases right with
    | root => simp
    | child _ edge =>
      exact iff_of_false (fun same => valid.noParent (same.symm ▸ edge)) (by simp)
  | @child word parent label child prior edge ih =>
    cases right with
    | root => exact iff_of_false (fun same => valid.noParent (same ▸ edge)) (by simp)
    | @child other q l c previous found =>
      constructor
      · intro same
        rw [← same] at found
        obtain ⟨hp, hl⟩ := valid.unique edge found
        rw [UScalar.eq_of_val_eq hl, (ih previous).mp (UScalar.eq_of_val_eq hp)]
      · intro same
        obtain ⟨rfl, rest⟩ := List.cons.inj same
        rw [(ih previous).mpr rest] at edge
        exact Option.some.inj (edge.symm.trans found)

private theorem target_bound {arena edges} (valid : Tree arena edges) {p l c}
    (edge : edges p l = some c) : c.val < arena.nodes.val.length := by
  by_cases inside : p < arena.nodes.val.length
  · exact (valid.stored.branches p _ (List.getElem?_eq_getElem inside)).targets_live edge
  · rw [valid.stored.outside p (by omega)] at edge
    contradiction

private theorem grow {arena after edges parent label child}
    (valid : Tree arena edges) (result : ExtendEffect arena after edges parent label child) :
    Tree after (addEdge edges parent.val label.val child) := by
  have root := valid.root
  have mono := result.size_mono
  have classify : ∀ {p l c}, addEdge edges parent.val label.val child p l = some c →
      edges p l = some c ∨
      (p = parent.val ∧ l = label.val ∧ c.val = arena.nodes.val.length) := by
    intro p l c found
    by_cases same : p = parent.val ∧ l = label.val
    · obtain ⟨rfl, rfl⟩ := same
      rw [RelationalTrie.addEdge_self] at found
      obtain rfl := Option.some.inj found
      cases prior : edges parent.val label.val with
      | none => exact .inr ⟨rfl, rfl, result.fresh_index prior⟩
      | some old =>
        have matchId := Option.some.inj ((result.old_preserved prior).symm.trans result.selected)
        exact .inl (by rw [matchId])
    · rw [RelationalTrie.addEdge_other (not_and_or.mp same)] at found
      exact .inl found
  refine ⟨result.represented, by omega, ?_, ?_⟩
  · intro p l found
    rcases classify found with old | ⟨_, _, fresh⟩
    · exact valid.noParent old
    · change 0 = arena.nodes.val.length at fresh
      omega
  · intro p q l m c left right
    rcases classify left with old | ⟨pEq, lEq, fresh⟩ <;>
      rcases classify right with other | ⟨qEq, mEq, last⟩
    · exact valid.unique old other
    · have := target_bound valid old
      omega
    · have := target_bound valid other
      omega
    · exact ⟨pEq.trans qEq.symm, lEq.trans mEq.symm⟩

/-- Physical storage only has to fit fresh edges along the actual call.
The demand does not assume that any lookup or insertion returns successfully. -/
inductive Reached (initial : trie.Trie) : Nat → trie.Trie → Prop where
  | start : Reached initial 0 initial
  | more {n before parent label child after}
      (prior : Reached initial n before)
      (step : before.extend parent label = .ok (child, after)) :
      Reached initial (n+1) after

def Room (initial : trie.Trie) (labels : List Usize) : Prop :=
  ∀ {n arena}, Reached initial n arena → ∀ {label}, labels[n]? = some label →
    ∀ {parent : Usize} {branch}, arena.nodes.val[parent.val]? = some branch →
      arena.nodes.val.length < Usize.max ∧
      branch.edges.nodes.val.length + RelationalIndex.keyWidth label.val ≤ Usize.max ∧
      branch.labels.val.length < Usize.max

private theorem extend {arena edges parent label word} (valid : Tree arena edges)
    (here : Word edges word parent)
    (capacity : ∀ {branch}, arena.nodes.val[parent.val]? = some branch →
      arena.nodes.val.length < Usize.max ∧
      branch.edges.nodes.val.length + RelationalIndex.keyWidth label.val ≤ Usize.max ∧
      branch.labels.val.length < Usize.max) :
    ∃ child after next, arena.extend parent label = .ok (child, after) ∧
      Tree after next ∧ Keeps edges next ∧ Word next (label :: word) child := by
  have inside : parent.val < arena.nodes.val.length := by
    cases here with
    | root => exact valid.root
    | child _ edge => exact target_bound valid edge
  have read := List.getElem?_eq_getElem inside
  cases prior : edges parent.val label.val with
  | some old =>
    exact ⟨old, arena, edges, RelationalTrie.extend_existing valid.stored inside prior,
      valid, fun _ _ _ h => h, .child here prior⟩
  | none =>
    obtain ⟨a, r, l⟩ := capacity read
    obtain ⟨child, after, worked, _⟩ :=
      RelationalTrie.extend_fresh valid.stored read prior a r l
    have effect := RelationalTrie.extend_effect valid.stored inside
      (fun _ _ stored => capacity stored) worked
    exact ⟨child, after, _, worked, grow valid effect, effect.old_preserved,
      .child (here.keep effect.old_preserved) effect.selected⟩

private theorem returned {A : Type} {run : Result A} {post : A → Prop} (checked : WP.spec run post) :
    ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem suffix {initial arena edges word parent} {labels : Slice Usize} {i : Usize}
    (valid : Tree arena edges) (here : Word edges word parent)
    (room : Room initial labels.val) (active : Reached initial i.val arena)
    (inside : i.val ≤ labels.val.length) :
    ∃ child after next, LoopRun (fun (t, p, j) => trie.Trie.path_loop.body labels t p j)
      (arena, parent, i) (labels.val.length - i.val + 1) (child, after) ∧
      Tree after next ∧ Keeps edges next ∧
      Word next ((labels.val.drop i.val).reverse ++ word) child := by
  generalize count : labels.val.length - i.val = remaining
  induction remaining generalizing arena parent word edges i with
  | zero =>
    have last : i.val = labels.val.length := by omega
    refine ⟨parent, arena, edges, .done ?_, valid, fun _ _ _ h => h, by simpa [last]⟩
    simp only [trie.Trie.path_loop.body, ite_eq_right (show ¬i < labels.len from by scalar_tac)]
  | succ n ih =>
    have bound : i.val < labels.val.length := by omega
    have read := List.getElem?_eq_getElem bound
    obtain ⟨child, after, next, worked, tree, kept, wordAt⟩ :=
      extend (label := labels.val[i.val]) valid here (fun h => room active read h)
    have fits : i.val + 1 ≤ Usize.max := bound.trans_le labels.property
    obtain ⟨j, clock, advanced⟩ := returned (Usize.add_spec (x := i) (y := 1#usize) (by simpa using fits))
    have jAt : j.val = i.val + 1 := by simpa using advanced
    obtain ⟨out, final, target, rest, stable, more, result⟩ :=
      ih (i := j) tree wordAt (by rw [jAt]; exact .more active worked) (by omega) (by omega)
    refine ⟨out, final, target, .more ?_ rest, stable, fun _ _ _ h => more (kept h), ?_⟩
    · have get : labels.index_usize i = .ok labels.val[i.val] := by simp [Slice.index_usize, read]
      simp only [trie.Trie.path_loop.body, ite_eq_left (show i < labels.len from by scalar_tac),
        get, bind_ok, worked, clock]
      rfl
    · rw [List.drop_eq_getElem_cons bound, List.reverse_cons, List.append_assoc, ← jAt]
      exact result

theorem path_exact {arena edges word parent} {labels : Slice Usize}
    (valid : Tree arena edges) (here : Word edges word parent) (room : Room arena labels.val) :
    ∃ child after next, arena.path parent labels = .ok (child, after) ∧ Tree after next ∧
      Keeps edges next ∧ Word next (labels.val.reverse ++ word) child := by
  obtain ⟨child, after, next, looped, tree, kept, key⟩ :=
    suffix (i := 0#usize) valid here room .start (by simp)
  exact ⟨child, after, next, looped.result, tree, kept, by simpa using key⟩

theorem intern_exact {arena edges} (valid : Tree arena edges)
    (port : Usize) (prefixes : Slice Usize) (room : Room arena (port :: prefixes.val)) :
    ∃ id after next, join.intern arena port prefixes = .ok (id, after) ∧
      Tree after next ∧ Keeps edges next ∧ Word next (port :: prefixes.val).reverse id := by
  obtain ⟨root, middle, more, stored, atRoot, kept, part⟩ :=
    extend (label := port) valid .root
      (fun h => room .start (by simp) h)
  have suffixRoom : Room middle prefixes.val := by
    intro n t reach label found parent b read
    have full : Reached arena (n + 1) t := by
      clear found read
      induction reach with
      | start => exact .more .start stored
      | more _ run ih => exact .more ih run
    exact room full (by simpa using found) read
  obtain ⟨id, after, next, ran, stable, preserved, key⟩ := path_exact atRoot part suffixRoom
  exact ⟨id, after, next, by simp only [join.intern, stored, bind_ok]; exact ran, stable,
    fun _ _ _ h => preserved (kept h), by simpa using key⟩

/-- Reuse requires the same variable and the same ordered separator. -/
theorem reuse_iff {arena edges left right a b first second}
    (valid : Tree arena edges)
    (before : Word edges (left :: a).reverse first)
    (after : Word edges (right :: b).reverse second) :
    first = second ↔ left = right ∧ a = b := by
  rw [Word.identity valid before after, List.reverse_inj, List.cons.injEq]

end RwLogVerified.RelationalKey
