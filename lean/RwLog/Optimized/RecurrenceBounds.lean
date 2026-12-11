import RwLog.Optimized.Recurrence

/-!
# Bounded parity propagation for unary recurrences

A checked source recurrence has one constructor shape and a fixed
numeric stride. Its parity and upper-size restriction normalize to one
progression or an empty report. No derived endpoint is enumerated.
-/

namespace RwLog.Optimized.RecurrenceBounds

open Recurrence (Signature Summary encode decode)

structure Progression where
  first : Nat
  stride : Nat
  upper : Nat
  deriving DecidableEq, Repr

inductive Report where
  | empty
  | progression (part : Progression)
  deriving DecidableEq, Repr

def residue (odd : Bool) : Nat := if odd then 1 else 0

def compileSummary (summary : Summary) (odd : Bool) (upper : Nat) : Report :=
  if summary.stride % 2 = 0 then
    if odd then .empty else .progression ⟨0, summary.stride, upper⟩
  else
    let first := summary.stride * residue odd
    if first ≤ upper then .progression ⟨first, summary.stride * 2, upper⟩ else .empty

def Report.Admitted : Report → Nat → Prop
  | .empty, _ => False
  | .progression part, n => n ≤ part.upper ∧ ∃ k, n = part.first + part.stride * k

def Report.contains : Report → Nat → Bool
  | .empty, _ => false
  | .progression part, n =>
    decide (n ≤ part.upper ∧ part.first ≤ n ∧ part.stride ∣ n - part.first)

theorem Report.contains_exact (report : Report) (n : Nat) :
    report.contains n = true ↔ report.Admitted n := by
  cases report with
  | empty => simp [Report.contains, Report.Admitted]
  | progression part =>
    simp only [Report.contains, decide_eq_true_eq, Report.Admitted]
    constructor
    · rintro ⟨hi, lo, ⟨k, hk⟩⟩
      exact ⟨hi, k, by omega⟩
    · rintro ⟨hi, k, rfl⟩
      exact ⟨hi, Nat.le_add_right _ _, k, by simp⟩

private theorem even_mul (stride k : Nat) (even : stride % 2 = 0) :
    (stride * k) % 2 = 0 := by
  rw [Nat.mul_mod, even, Nat.zero_mul]

private theorem odd_mul (stride k : Nat) (odd : stride % 2 = 1) :
    (stride * k) % 2 = k % 2 := by
  rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod]

private theorem odd_split (stride n : Nat) (bit : Bool) (odd : stride % 2 = 1) :
    (stride ∣ n ∧ n % 2 = residue bit) ↔
      ∃ k, n = stride * residue bit + (stride * 2) * k := by
  constructor
  · rintro ⟨⟨k, rfl⟩, parity⟩
    rw [odd_mul _ _ odd] at parity
    refine ⟨k / 2, ?_⟩
    have hk : k = residue bit + 2 * (k / 2) := by
      have := Nat.mod_add_div k 2
      omega
    conv_lhs => rw [hk]
    rw [Nat.mul_add, Nat.mul_assoc]
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_assoc, ← Nat.mul_add, odd_mul _ _ odd]
    refine ⟨⟨residue bit + 2 * k, rfl⟩, ?_⟩
    cases bit <;> simp [residue]

theorem compileSummary_exact (summary : Summary) (bit : Bool) (upper n : Nat) :
    (compileSummary summary bit upper).Admitted n ↔
      summary.stride ∣ n ∧ n % 2 = residue bit ∧ n ≤ upper := by
  unfold compileSummary
  split
  · rename_i even
    cases bit
    · simp only [Bool.false_eq_true, ite_false, Report.Admitted, Nat.zero_add, residue]
      constructor
      · rintro ⟨hi, k, rfl⟩
        exact ⟨⟨k, rfl⟩, even_mul _ _ even, hi⟩
      · rintro ⟨⟨k, rfl⟩, _, hi⟩
        exact ⟨hi, k, rfl⟩
    · simp only [ite_true, Report.Admitted, residue, false_iff]
      rintro ⟨⟨k, rfl⟩, parity, _⟩
      rw [even_mul _ _ even] at parity
      contradiction
  · rename_i uneven
    have odd : summary.stride % 2 = 1 := by omega
    have same := odd_split summary.stride n bit odd
    dsimp only
    split
    · constructor
      · rintro ⟨hi, hg⟩
        exact ⟨(same.mpr hg).1, (same.mpr hg).2, hi⟩
      · rintro ⟨divisible, parity, hi⟩
        exact ⟨hi, same.mp ⟨divisible, parity⟩⟩
    · rename_i tooLarge
      simp only [Report.Admitted, false_iff]
      rintro ⟨divisible, parity, hi⟩
      obtain ⟨k, h⟩ := same.mp ⟨divisible, parity⟩
      exact tooLarge (by omega)

def Report.isEmpty : Report → Bool
  | .empty => true
  | .progression p => decide (p.upper < p.first)

theorem Report.isEmpty_exact (report : Report) :
    report.isEmpty = true ↔ ∀ n, ¬ report.Admitted n := by
  cases report with
  | empty => simp [Report.isEmpty, Report.Admitted]
  | progression part =>
    simp only [Report.isEmpty, decide_eq_true_eq, Report.Admitted]
    constructor
    · rintro tooLarge _ ⟨hi, k, h⟩
      omega
    · intro absent
      by_contra! allowed
      exact absent part.first ⟨allowed, 0, by simp⟩

def Report.den (sig : Signature) (report : Report) : PRel :=
  {pair | pair.1 = encode sig 0 ∧ ∃ n, report.Admitted n ∧ pair.2 = encode sig n}

def Report.containsPair (report : Report) (sig : Signature) (pair : GTerm × GTerm) : Bool :=
  decide (pair.1 = encode sig 0) && ((decode sig pair.2).map report.contains).getD false

theorem Report.containsPair_exact (report : Report) (sig : Signature) (pair : GTerm × GTerm) :
    report.containsPair sig pair = true ↔ pair ∈ report.den sig := by
  change _ ↔ pair.1 = encode sig 0 ∧ ∃ n, report.Admitted n ∧ pair.2 = encode sig n
  simp only [Report.containsPair, Bool.and_eq_true, decide_eq_true_eq]
  cases decoded : decode sig pair.2 with
  | none =>
    simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, and_false, false_iff, not_and]
    rintro _ ⟨n, _, h⟩
    have hd := (Recurrence.decode_iff sig _ n).mpr h
    rw [decoded] at hd
    contradiction
  | some n =>
    simp only [Option.map_some, Option.getD_some, contains_exact]
    have ht : pair.2 = encode sig n := (Recurrence.decode_iff sig _ n).mp decoded
    constructor
    · rintro ⟨atOrigin, admitted⟩
      exact ⟨atOrigin, n, admitted, ht⟩
    · rintro ⟨atOrigin, k, admitted, hd⟩
      have he := Recurrence.encode_injective sig (hd.symm.trans ht)
      exact ⟨atOrigin, he ▸ admitted⟩

def Report.witness : Report → Option Nat
  | .empty => none
  | .progression part => if part.first ≤ part.upper then some part.first else none

theorem Report.witness_exact (report : Report) :
    match report.witness with
    | none => ∀ n, ¬ report.Admitted n
    | some n => report.Admitted n ∧ ∀ other, report.Admitted other → n ≤ other := by
  cases report with
  | empty => simp [Report.witness, Report.Admitted]
  | progression part =>
    by_cases within : part.first ≤ part.upper
    · simp only [Report.witness, ite_eq_left within]
      refine ⟨⟨within, 0, by simp⟩, ?_⟩
      rintro other ⟨_, k, rfl⟩
      exact Nat.le_add_right _ _
    · simp only [Report.witness, ite_eq_right within]
      rintro n ⟨hi, k, rfl⟩
      exact within ((Nat.le_add_right _ _).trans hi)

def compile (sig : Signature) (P : Program) (q : Rel) (odd : Bool) (upper : Nat) : Option Report :=
  (Recurrence.recognize sig P q).map fun summary => compileSummary summary odd upper

def paritySize (sig : Signature) (odd : Bool) (upper : Nat) : Set GTerm :=
  {term | ∃ n, term = encode sig n ∧ n % 2 = residue odd ∧ n ≤ upper}

theorem compile_exact {sig : Signature} {P : Program} {q : Rel} {odd : Bool} {upper : Nat}
    {report : Report} (compiled : compile sig P q odd upper = some report) :
    report.den sig = P.pairs q ∩ {p | p.2 ∈ paritySize sig odd upper} := by
  obtain ⟨summary, hs, rfl⟩ := Option.map_eq_some_iff.mp compiled
  rw [Recurrence.recognize_pairs hs]
  ext pair
  change (_ ∧ ∃ n, (compileSummary summary odd upper).Admitted n ∧ pair.2 = encode sig n) ↔
    (pair.1 = encode sig 0 ∧ ∃ k, pair.2 = encode sig (summary.stride * k)) ∧
      ∃ n, pair.2 = encode sig n ∧ n % 2 = residue odd ∧ n ≤ upper
  simp only [compileSummary_exact]
  constructor
  · rintro ⟨origin, n, ⟨⟨k, rfl⟩, parity, hi⟩, destination⟩
    exact ⟨⟨origin, k, destination⟩, _, destination, parity, hi⟩
  · rintro ⟨⟨origin, k, destination⟩, n, hn, parity, hi⟩
    have hnum := Recurrence.encode_injective sig (hn.symm.trans destination)
    exact ⟨origin, n, ⟨⟨k, hnum⟩, parity, hi⟩, hn⟩

#guard (compileSummary ⟨3⟩ true 3000001).contains 2999997
#guard !(compileSummary ⟨3⟩ true 3000001).contains 3000000
#guard (compileSummary ⟨4⟩ true 3000000).isEmpty
#guard (compileSummary ⟨3⟩ true 2).isEmpty
#guard (compileSummary ⟨0⟩ false 0).contains 0
#guard (compileSummary ⟨3⟩ true 3000001).witness == some 3

end RwLog.Optimized.RecurrenceBounds
