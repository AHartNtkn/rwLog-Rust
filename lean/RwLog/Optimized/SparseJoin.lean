import RwLog.Optimized.Table

/-! Endpoint rows retain insertion positions. Earlier compatible operands
belong to the new pivot in both operand orders. -/

namespace RwLog.Optimized.SparseJoin

inductive Side
  | start
  | finish

def Side.key {Term : Type} (side : Side) (pair : Term × Term) : Term :=
  match side with
  | .start => pair.1
  | .finish => pair.2

def Side.other {Term : Type} (side : Side) (pair : Term × Term) : Term :=
  match side with
  | .start => pair.2
  | .finish => pair.1

theorem Side.pair_eq {Term : Type} (side : Side) {a b : Term × Term}
    (hKey : side.key a = side.key b) (hOther : side.other a = side.other b) : a = b := by
  cases side
  · exact Prod.ext hKey hOther
  · exact Prod.ext hOther hKey

def indices {Term : Type} [DecidableEq Term] (side : Side) (facts : List (Term × Term))
    (key : Term) : List Nat :=
  (facts.zipIdx.filter (fun entry => decide (side.key entry.1 = key))).map Prod.snd

theorem mem_indices {Term : Type} [DecidableEq Term] (side : Side) (facts : List (Term × Term))
    (key : Term) (i : Nat) :
    i ∈ indices side facts key ↔ ∃ pair, facts[i]? = some pair ∧ side.key pair = key := by
  simp only [indices, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pair, j⟩, ⟨hElem, hKey⟩, rfl⟩
    exact ⟨pair, hElem, hKey⟩
  · rintro ⟨pair, hElem, hKey⟩
    exact ⟨(pair, i), ⟨hElem, hKey⟩, rfl⟩

theorem indices_nodup {Term : Type} [DecidableEq Term] (side : Side) (facts : List (Term × Term))
    (key : Term) : (indices side facts key).Nodup := by
  have hFull : (facts.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact List.Nodup.sublist ((List.filter_sublist
    (p := fun entry : (Term × Term) × Nat => decide (side.key entry.1 = key))).map _) hFull

theorem indices_snoc {Term : Type} [DecidableEq Term] (side : Side) (facts : List (Term × Term))
    (pair : Term × Term) (key : Term) :
    indices side (facts ++ [pair]) key =
      if side.key pair = key then indices side facts key ++ [facts.length] else indices side facts key := by
  by_cases he : side.key pair = key <;>
    simp [indices, List.zipIdx_append, List.zipIdx, he]

theorem indices_length {Term : Type} [DecidableEq Term] (side : Side) (facts : List (Term × Term))
    (key : Term) : (indices side facts key).length =
      (facts.filter (fun pair => decide (side.key pair = key))).length := by
  unfold indices
  rw [List.length_map]
  let test := fun pair : Term × Term => decide (side.key pair = key)
  have hs : ((facts.zipIdx.filter (test ∘ Prod.fst)).map Prod.fst).length =
      (facts.zipIdx.filter (test ∘ Prod.fst)).length := List.length_map _
  change (facts.zipIdx.filter (test ∘ Prod.fst)).length = (facts.filter test).length
  rw [← hs, ← List.filter_map, List.zipIdx_map_fst]

private def countReverse {Term : Type} [DecidableEq Term] (self : Bool) : List (Term × Term) → Nat
  | [] => 0
  | pivot :: earlier =>
    countReverse self earlier + (indices .start earlier pivot.2).length +
      (indices .finish earlier pivot.1).length + (if self && decide (pivot.1 = pivot.2) then 1 else 0)

/-- Each compatible pair is counted at the later insertion, including a
single self join when enabled and compatible. -/
def count {Term : Type} [DecidableEq Term] (self : Bool) (facts : List (Term × Term)) : Nat :=
  countReverse self facts.reverse

@[simp] theorem count_nil {Term : Type} [DecidableEq Term] (self : Bool) :
    count self ([] : List (Term × Term)) = 0 := rfl

theorem count_snoc {Term : Type} [DecidableEq Term] (self : Bool) (facts : List (Term × Term))
    (pivot : Term × Term) :
    count self (facts ++ [pivot]) = count self facts + (indices .start facts pivot.2).length +
      (indices .finish facts pivot.1).length + (if self && decide (pivot.1 = pivot.2) then 1 else 0) := by
  simp [count, List.reverse_append, countReverse, indices_length, List.filter_reverse]


theorem indices_length_le {Term : Type} [DecidableEq Term] (side : Side)
    (facts : List (Term × Term)) (key : Term) : (indices side facts key).length ≤ facts.length := by
  rw [indices_length]
  apply List.length_filter_le

private theorem countReverse_le_square {Term : Type} [DecidableEq Term] (self : Bool)
    (facts : List (Term × Term)) : countReverse self facts ≤ facts.length * facts.length := by
  induction facts with
  | nil => simp [countReverse]
  | cons pivot rest ih =>
    have hStart := indices_length_le Side.start rest pivot.2
    have hEnd := indices_length_le Side.finish rest pivot.1
    have hDiag : (if self && decide (pivot.1 = pivot.2) then 1 else 0 : Nat) ≤ 1 := by
      split <;> omega
    simp only [countReverse, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem count_le_square {Term : Type} [DecidableEq Term] (self : Bool)
    (facts : List (Term × Term)) : count self facts ≤ facts.length * facts.length := by
  simpa only [count, List.length_reverse] using countReverse_le_square self facts.reverse

/-- For a disjoint-edge input, not even a self join has equal middle terms. -/
def Separated {Term : Type} (facts : List (Term × Term)) : Prop :=
  ∀ left ∈ facts, ∀ right ∈ facts, left.2 ≠ right.1

private theorem countReverse_separated {Term : Type} [DecidableEq Term]
    (self : Bool) (facts : List (Term × Term)) (h : Separated facts) : countReverse self facts = 0 := by
  induction facts with
  | nil => rfl
  | cons pivot rest ih =>
    have hRest : Separated rest :=
      fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hSelf := h pivot (List.mem_cons_self ..) pivot (List.mem_cons_self ..)
    have hStart : (rest.filter fun pair => decide (Side.start.key pair = pivot.2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro pair hp
      have hNe := h pivot (List.mem_cons_self ..) pair (List.mem_cons_of_mem _ hp)
      exact fun hTrue => hNe (of_decide_eq_true hTrue).symm
    have hEnd : (rest.filter fun pair => decide (Side.finish.key pair = pivot.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro pair hp
      exact fun hTrue => h pair (List.mem_cons_of_mem _ hp) pivot (List.mem_cons_self ..) (of_decide_eq_true hTrue)
    simp [countReverse, ih hRest, indices_length, hSelf.symm, hStart, hEnd]

theorem count_separated {Term : Type} [DecidableEq Term] (self : Bool) (facts : List (Term × Term))
    (h : Separated facts) : count self facts = 0 :=
  countReverse_separated self facts.reverse fun a ha b hb => h a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb)

def disjointEdges (n : Nat) : List (Nat × Nat) :=
  List.ofFn fun i : Fin n => (i.val + i.val, i.val + i.val + 1)

theorem disjointEdges_separated (n : Nat) : Separated (disjointEdges n) := by
  intro a ha b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  dsimp
  omega

theorem disjointEdges_candidate_work {n : Nat} (h : 0 < n) :
    count true (disjointEdges n) = 0 ∧ count true (disjointEdges n) < n * n := by
  rw [count_separated true _ (disjointEdges_separated _)]
  exact ⟨rfl, Nat.mul_pos h h⟩

end RwLog.Optimized.SparseJoin
