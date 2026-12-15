import RwLogVerified.DemandScan
import RwLogVerified.ClosureLookup
import RwLogVerified.ComponentBase

/-! Exact local tests used by the extracted dispatch scan. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver
open CombinedService (PlanTape)
open Closure
open alloc.vec (Vec)

private def Matches (op : Result Bool) (p : Prop) := ∃ hit, op = .ok hit ∧ (hit = true ↔ p)

private theorem matches_ok (b : Bool) (p : Prop) : Matches (.ok b) p ↔ (b = true ↔ p) := by
  unfold Matches
  exact ⟨fun ⟨_, eq, h⟩ => Result.ok_injective eq ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem bit_exact (bits : Vec Bool) (i : Usize) :
    ∃ hit, select.marked bits.deref i = .ok hit ∧ (hit = true ↔ bits.val[i.val]? = some true) := by
  exact marked_exact bits i

theorem bounded_exact {input : machine.Input} {r : RelationalSource.Record} {ground : Bool}
    (bits : Vec Bool) (marked : ground = true ↔ admissible input r) :
    ∃ bit, select.bounded bits.deref r ground = .ok bit ∧
      (bit = true ↔ Rule input r (fun j => bits.val[j.val]? = some true)) := by
  obtain ⟨op,x,y,a,b⟩ := r
  obtain ⟨l, lr, lhs⟩ := bit_exact bits x
  obtain ⟨q, qr, rhs⟩ := bit_exact bits y
  change Matches _ _
  simp [select.bounded, Rule, lr, qr, ← lhs, ← rhs, ← marked]
  split
  · simp +decide [matches_ok]
  · simp +decide [matches_ok]
  · cases l <;> simp +decide [matches_ok]
  · cases l <;> simp +decide [matches_ok]
  · cases l <;> simp +decide [matches_ok]
  · simp +decide [matches_ok]
  · simp +decide [matches_ok]
  · rename_i h0 h1 h2 h4 h3 h5 h6
    have nz : op.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    simp only [matches_ok, nz, not_false_eq_true, true_implies,
      ite_eq_right (show op ≠ 1#u8 from h1), ite_eq_right (show op ≠ 2#u8 from h2),
      ite_eq_right (show op ≠ 3#u8 from h3), ite_eq_right (show op ≠ 4#u8 from h4),
      ite_eq_right (show op ≠ 5#u8 from h5), show op ≠ 6#u8 from h6, false_and, Bool.false_eq_true]

theorem right_exact (s : PlanTape) (r : RelationalSource.Record) :
    ∃ yes, select.right_leaf Factor.reader s r = .ok yes ∧
      (yes = true ↔ RightLeaf s.admitted.protected.reference.input r) := by
  obtain ⟨op,x,y,a,b⟩ := r
  change Matches _ _
  by_cases code : op = 4#u8
  · subst op
    simp [select.right_leaf, Factor.reader, RelationalSource.plan_record_exact, RightLeaf, recordAt]
    split
    · rename_i absent
      simp [matches_ok, absent]
    · rename_i child found
      obtain ⟨tag,_,_,_,_⟩ := child
      change Matches (match (generalizing := false) tag with | 1#uscalar => ok true | _ => ok false) _
      split
      · simp +decide [matches_ok, found]
      · rename_i ne
        simp [matches_ok, found, show tag ≠ 1#u8 from ne]
  · have ne : op.val ≠ 4 := fun eq => code (UScalar.eq_of_val_eq eq)
    simp [select.right_leaf, RightLeaf, ne, code, matches_ok]

theorem supported_exact (s : PlanTape) (r : RelationalSource.Record) :
    ∃ yes, select.supported Factor.reader s r = .ok yes ∧
      (yes = true ↔ Supported s.admitted.protected.reference.input r) := by
  obtain ⟨op,x,y,a,b⟩ := r
  change Matches _ _
  by_cases code : op = 1#u8
  · subst op
    obtain ⟨cell, atCell⟩ := Factor.leaf_total s.admitted.protected.reference.input.terms.deref
      s.admitted.protected.reference.input.term_ground.deref x y
    by_cases empty : a = b
    · cases cell <;> simp [select.supported, Factor.reader, atCell, empty, Supported, matches_ok]
    · simp [select.supported, empty, Supported, matches_ok]
  · have ne : op.val ≠ 1 := fun eq => code (UScalar.eq_of_val_eq eq)
    simp [select.supported, Supported, ne, code, matches_ok]

end RwLogVerified.Component
