import RwLogVerified.SparseGuardedService

/-! The disjoint-edge family is complementary to the dense square scan. -/

open Aeneas Aeneas.Std Result
open rwlog_core
open RwLog.Optimized.SparseJoin (Separated)
open RwLogVerified.FiniteClosure (Fact)

namespace RwLogVerified.SparseGuarded

def disjointSeeds (vertices : Usize) (n : Nat) (h : 2 * n ≤ vertices.val) : List Fact :=
  List.ofFn fun i : Fin n =>
    let hBits := vertices.hmax
    let j := 2 * i.val
    (UScalar.ofNatCore j (by have := i.isLt; omega),
      UScalar.ofNatCore (j + 1) (by have := i.isLt; omega))

private theorem disjointSeeds_separated (vertices : Usize) (n : Nat) (h : 2 * n ≤ vertices.val) :
    Separated (disjointSeeds vertices n h) := by
  intro left hl right hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  intro he
  have hv := congrArg UScalar.val he
  simp only [UScalar.ofNatCore_val_eq] at hv
  omega

private theorem disjointSeeds_unique (vertices : Usize) (n : Nat) (h : 2 * n ≤ vertices.val) :
    (disjointSeeds vertices n h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  apply Fin.ext
  have hv := congrArg (fun pair : Fact => pair.1.val) he
  simp only [UScalar.ofNatCore_val_eq] at hv
  omega

/-- With (n) disjoint edges the native sparse cursor completes in (2n)
actions and visits zero candidates. The dense cursor visits (n^2). -/
theorem advance_disjoint {vertices : Usize} {n : Nat} (hCarrier : 2 * n ≤ vertices.val)
    (hn : 0 < n) (before : NativeTable) (limit : Usize) (guards : List Fact)
    (h : TableAt vertices.val (disjointSeeds vertices n hCarrier) guards before)
    (hStart : candidateCharge before = 0 ∧ actionCharge before = 0) (hFuel : 2 * n ≤ limit.val) :
    before.advance limit ⦃ out =>
      ProgressAt vertices.val (disjointSeeds vertices n hCarrier) guards before limit.val out ∧
      out.complete = true ∧ out.candidates.val = 0 ∧ out.actions.val = 2 * n ∧ out.candidates.val < n * n ⦄ := by
  have hLen : (disjointSeeds vertices n hCarrier).length = n := List.length_ofFn
  have hPay : 2 * (disjointSeeds vertices n hCarrier).length ≤ limit.val := hLen.symm ▸ hFuel
  refine WP.spec_mono (advance_separated before limit h (disjointSeeds_separated _ _ hCarrier)
    (disjointSeeds_unique _ _ hCarrier) hStart hPay) fun out ⟨hp, hd, hc, ha⟩ => ?_
  rw [hLen] at ha
  exact ⟨hp, hd, hc, ha, hc.symm ▸ Nat.mul_pos hn hn⟩

end RwLogVerified.SparseGuarded
