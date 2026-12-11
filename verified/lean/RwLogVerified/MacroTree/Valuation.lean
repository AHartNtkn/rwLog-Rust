import RwLog.Optimized.MacroTreeEmpty

/-! Little-endian ordinals used by the native parameter tables. -/

namespace RwLogVerified.MacroTree.Valuation

def rank (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: tail => digit + base * rank base tail

theorem rank_append (base : Nat) (digits : List Nat) (digit : Nat) :
    rank base (digits ++ [digit]) = rank base digits + digit * base ^ digits.length := by
  induction digits with
  | nil => simp [rank]
  | cons first tail ih =>
    simp only [List.cons_append, List.length_cons, rank, ih, Nat.pow_succ', Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_left_comm base digit]

theorem rank_lt {base : Nat} (digits : List Nat)
    (bounded : ∀ digit ∈ digits, digit < base) : rank base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [rank]
  | cons digit rest ih =>
    have hd := bounded digit (List.mem_cons_self ..)
    have hr := ih (fun d h => bounded d (List.mem_cons_of_mem _ h))
    simp only [rank, List.length_cons, Nat.pow_succ']
    calc
      digit + base * rank base rest < base * (rank base rest + 1) := by rw [Nat.mul_add]; omega
      _ ≤ base * base ^ rest.length := Nat.mul_le_mul_left _ (by omega)

def read (base rank position : Nat) : Nat := (rank / base ^ position) % base

theorem read_rank {base : Nat} (hb : 0 < base) (digits : List Nat)
    (bounded : ∀ digit ∈ digits, digit < base) (position : Nat) (h : position < digits.length) :
    read base (rank base digits) position = digits[position] := by
  induction digits generalizing position with
  | nil => simp at h
  | cons digit tail ih =>
    have hd := bounded digit (List.mem_cons_self ..)
    cases position with
    | zero => simp [read, rank, Nat.mod_eq_of_lt hd]
    | succ remaining =>
      simp only [read, rank, Nat.pow_succ', List.getElem_cons_succ]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, Nat.zero_add]
      exact ih (fun d hd => bounded d (List.mem_cons_of_mem _ hd)) remaining (by simpa using h)

def valuation (base count ordinal : Nat) (hb : 0 < base) : Fin count → Fin base :=
  fun position => ⟨read base ordinal position.val, Nat.mod_lt _ hb⟩

theorem valuation_rank {base count : Nat} (hb : 0 < base) (values : Fin count → Fin base) :
    valuation base count (rank base (List.ofFn fun i => (values i).val)) hb = values := by
  funext i
  apply Fin.ext
  let digits := List.ofFn fun j => (values j).val
  have bd : ∀ digit ∈ digits, digit < base := by
    intro digit h
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp h
    exact (values index).isLt
  have hi : i.val < digits.length := by simp [digits]
  change read base (rank base digits) i.val = (values i).val
  rw [read_rank hb digits bd _ hi]
  simp [digits]

end RwLogVerified.MacroTree.Valuation
