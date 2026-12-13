import RwLogVerified.RelationalIndex

/-! The extracted multiway join chooses a smallest incident domain. -/

namespace RwLogVerified.RelationalPivot

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational
open alloc.vec (Vec)
open RelationalIndex (LoopRun)

def ValidPrefixes (arena : trie.Trie) (prefixes : List Usize) : Prop :=
  ∀ id ∈ prefixes, id.val < arena.nodes.val.length

def labelCount (arena : trie.Trie) (id : Usize) : Nat :=
  (arena.nodes.val[id.val]?.map fun branch => branch.labels.val.length).getD 0

def Smallest (arena : trie.Trie) (prefixes : List Usize) (pivot : Usize) : Prop :=
  pivot ∈ prefixes ∧ ∀ id ∈ prefixes, labelCount arena pivot ≤ labelCount arena id

private theorem smallest_append {arena : trie.Trie} {prefixes : List Usize} {best : Usize}
    (smallest : Smallest arena prefixes best) (next : Usize) :
    Smallest arena (prefixes ++ [next])
      (if labelCount arena next < labelCount arena best then next else best) := by
  by_cases smaller : labelCount arena next < labelCount arena best
  · rw [ite_eq_left smaller]
    refine ⟨List.mem_append_right _ (by simp), ?_⟩
    intro id found
    rcases List.mem_append.mp found with earlier | added
    · exact smaller.le.trans (smallest.2 id earlier)
    · obtain rfl := List.mem_singleton.mp added
      exact le_rfl
  · rw [ite_eq_right smaller]
    refine ⟨List.mem_append_left _ smallest.1, ?_⟩
    intro id found
    rcases List.mem_append.mp found with earlier | added
    · exact smallest.2 id earlier
    · obtain rfl := List.mem_singleton.mp added
      exact Nat.le_of_not_gt smaller

private theorem read_branch {arena : trie.Trie} {id : Usize}
    (inside : id.val < arena.nodes.val.length) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice _) arena.nodes id =
      .ok arena.nodes.val[id.val] := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, List.getElem?_eq_getElem inside]

private theorem read_labelCount {arena : trie.Trie} {id : Usize}
    (inside : id.val < arena.nodes.val.length) :
    arena.nodes.val[id.val].labels.len.val = labelCount arena id := by
  simp [labelCount, List.getElem?_eq_getElem inside]

private theorem returned {A : Type} {run : Result A} {post : A → Prop} (checked : WP.spec run post) :
    ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem pivot_step {arena : trie.Trie} {prefixes : Slice Usize} {best i : Usize}
    (valid : ValidPrefixes arena prefixes.val) (inside : i.val < prefixes.val.length)
    (smallest : Smallest arena (prefixes.val.take i.val) best) :
    ∃ chosen advanced, join.pivot_loop.body arena prefixes best i = .ok (.cont (chosen, advanced)) ∧
      advanced.val = i.val + 1 ∧ Smallest arena (prefixes.val.take advanced.val) chosen := by
  let next := prefixes.val[i.val]
  have nextIn : next ∈ prefixes.val := List.getElem_mem inside
  have nextBound := valid next nextIn
  have bestBound := valid best (List.mem_of_mem_take smallest.1)
  have entered : i < prefixes.len := (UScalar.lt_equiv _ _).mpr (by simpa [Slice.len_val] using inside)
  have read : prefixes.index_usize i = .ok next := by
    simp [Slice.index_usize, List.getElem?_eq_getElem inside, next]
  have room : i.val + (1#usize).val ≤ Usize.max := by
    have size : prefixes.val.length ≤ Usize.max := prefixes.length_ineq
    change i.val + 1 ≤ Usize.max
    omega
  obtain ⟨advanced, bumped, advancedAt⟩ := returned (Usize.add_spec (x := i) (y := 1#usize) room)
  have moved : advanced.val = i.val + 1 := by simpa using advancedAt
  let chosen := if labelCount arena next < labelCount arena best then next else best
  have compare : (arena.nodes.val[next.val].labels.len < arena.nodes.val[best.val].labels.len) ↔
      labelCount arena next < labelCount arena best := by
    rw [UScalar.lt_equiv, read_labelCount nextBound, read_labelCount bestBound]
  refine ⟨chosen, advanced, ?_, moved, ?_⟩
  · simp only [join.pivot_loop.body, ite_eq_left entered, read, read_branch nextBound,
      read_branch bestBound, bind_ok]
    by_cases smaller : labelCount arena next < labelCount arena best
    · rw [ite_eq_left (compare.mpr smaller)]
      simp [chosen, smaller, bumped]
    · rw [ite_eq_right (fun native => smaller (compare.mp native))]
      simp [chosen, smaller, bumped]
  · rw [moved, List.take_succ_eq_append_getElem inside]
    exact smallest_append smallest next

/-- Each remaining prefix costs one comparison and one continuation. Including
the final stopping test, the loop makes exactly `length - i + 1` body calls. -/
theorem pivot_loop_run {arena : trie.Trie} {prefixes : Slice Usize} {best i : Usize}
    (valid : ValidPrefixes arena prefixes.val) (within : i.val ≤ prefixes.val.length)
    (smallest : Smallest arena (prefixes.val.take i.val) best) :
    ∃ chosen, LoopRun (fun (b, atIndex) => join.pivot_loop.body arena prefixes b atIndex)
      (best, i) (prefixes.val.length - i.val + 1) chosen ∧ Smallest arena prefixes.val chosen := by
  generalize count : prefixes.val.length - i.val = remaining
  induction remaining generalizing best i with
  | zero =>
    have allSeen : prefixes.val.length = i.val := by omega
    have stopped : ¬ i < prefixes.len := by simp [UScalar.lt_equiv, allSeen]
    refine ⟨best, .done ?_, ?_⟩
    · simp [join.pivot_loop.body, stopped]
    · rwa [← allSeen, List.take_length] at smallest
  | succ remaining ih =>
    have inside : i.val < prefixes.val.length := by omega
    obtain ⟨bestNext, advanced, step, moved, nextSmallest⟩ := pivot_step valid inside smallest
    obtain ⟨chosen, ran, found⟩ := ih (by omega) nextSmallest (by omega)
    exact ⟨chosen, .more step ran, found⟩

private theorem first_read (prefixes : Slice Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Usize) prefixes 0#usize =
      .ok prefixes.val.head? := by
  rw [List.head?_eq_getElem?]
  rfl

theorem pivot_empty {arena : trie.Trie} {prefixes : Slice Usize} (empty : prefixes.val = []) :
    join.pivot arena prefixes = .ok none := by
  simp [join.pivot, first_read, empty]

/-- On a nonempty valid frontier, the actual native call succeeds, selects a
member of minimum label count, and scans the frontier with a final stopping test. -/
theorem pivot_from_first {arena : trie.Trie} {prefixes : Slice Usize} {first : Usize}
    (valid : ValidPrefixes arena prefixes.val) (head : prefixes.val.head? = some first) :
    ∃ chosen, join.pivot arena prefixes = .ok (some chosen) ∧ Smallest arena prefixes.val chosen ∧
      LoopRun (fun (b, atIndex) => join.pivot_loop.body arena prefixes b atIndex)
        (first, 1#usize) prefixes.val.length chosen := by
  have nonempty : 1 ≤ prefixes.val.length := by
    have member := List.mem_of_head? head
    cases contents : prefixes.val with
    | nil => simp [contents] at member
    | cons => simp
  have initial : Smallest arena (prefixes.val.take (1#usize).val) first := by
    change Smallest arena (prefixes.val.take 1) first
    rw [List.take_one, head]
    simp [Smallest]
  obtain ⟨chosen, ran, found⟩ := pivot_loop_run valid (by simpa using nonempty) initial
  have loopResult := ran.result
  have steps : prefixes.val.length - (1#usize).val + 1 = prefixes.val.length := by
    change prefixes.val.length - 1 + 1 = prefixes.val.length
    omega
  refine ⟨chosen, ?_, found, steps ▸ ran⟩
  simp only [join.pivot, first_read, head, bind_ok, join.pivot_loop, loopResult]

/-- `none` means the frontier of incident prefixes is empty. A selected prefix
may itself have zero labels, in which case its domain is the smallest. -/
theorem pivot_spec {arena : trie.Trie} {prefixes : Slice Usize}
    (valid : ValidPrefixes arena prefixes.val) :
    join.pivot arena prefixes ⦃ selected =>
      match selected with
      | none => prefixes.val = []
      | some chosen => Smallest arena prefixes.val chosen ⦄ := by
  cases head : prefixes.val.head? with
  | none =>
    have empty := List.head?_eq_none_iff.mp head
    rw [pivot_empty empty, WP.spec_ok]
    exact empty
  | some first =>
    obtain ⟨chosen, observed, found, _⟩ := pivot_from_first valid head
    rw [observed, WP.spec_ok]
    exact found

end RwLogVerified.RelationalPivot
