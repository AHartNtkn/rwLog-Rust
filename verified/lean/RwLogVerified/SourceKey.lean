import RwLogVerified.SourceIndex
import RwLog.Optimized.Recurrence

/-! A proof-only total interpretation of the immutable source ground keys. -/

namespace RwLogVerified.SourceIndex

open RwLog
open SourceCertificate (TermRecord)

private abbrev fallback (height : Nat) : GTerm :=
  Optimized.Recurrence.tower "" height (.sym "")

private theorem fallback_height (n : Nat) : (fallback n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fallback, RwLog.Optimized.Recurrence.tower, Term.height, ih]

/-- Extend the ground readback to an injective key on every index. -/
theorem ground_total_key {records : List TermRecord} {spell : Nat → Sym}
    (unique : records.Nodup) (spellInj : Function.Injective spell) :
    ∃ key : Nat → GTerm, Function.Injective key ∧ ∀ i t, GroundAt records spell i t → key i = t := by
  classical
  let key (i : Nat) : GTerm := if atI : ∃ term, GroundAt records spell i term then atI.choose
    else fallback (records.length + i + 1)
  have reads {i t} (decoded : GroundAt records spell i t) : key i = t := by
    have existsTerm : ∃ term, GroundAt records spell i term := ⟨t, decoded⟩
    simp only [key, dite_eq_left existsTerm]
    exact existsTerm.choose_spec.functional decoded
  have defaults {i} (absent : ¬ ∃ term, GroundAt records spell i term) :
      key i = fallback (records.length + i + 1) := by simp [key, absent]
  have mixed {i j t} (decoded : GroundAt records spell i t)
      (absent : ¬ ∃ term, GroundAt records spell j term) (same : key i = key j) : False := by
    rw [reads decoded, defaults absent] at same
    have height := congrArg Term.height same
    rw [fallback_height] at height
    have small := decoded.height_le
    have inside := decoded.inside
    omega
  refine ⟨key, ?_, fun _ _ => reads⟩
  intro i j same
  by_cases first : ∃ term, GroundAt records spell i term
  · obtain ⟨a, readA⟩ := first
    by_cases second : ∃ term, GroundAt records spell j term
    · obtain ⟨b, readB⟩ := second
      have termEqual : a = b := (reads readA).symm.trans (same.trans (reads readB))
      rw [← termEqual] at readB
      exact ground_injective unique spellInj readA readB
    · exact (mixed readA second same).elim
  · by_cases second : ∃ term, GroundAt records spell j term
    · obtain ⟨b, readB⟩ := second
      exact (mixed readB first same.symm).elim
    · rw [defaults first, defaults second] at same
      have height := congrArg Term.height same
      rw [fallback_height, fallback_height] at height
      omega

end RwLogVerified.SourceIndex
