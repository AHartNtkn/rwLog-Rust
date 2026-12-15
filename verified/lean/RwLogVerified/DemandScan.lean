import RwLogVerified.DemandSelectModel

/-! Invariant for the verified dispatch scan over a prefix of the instruction tape. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std rwlog_certificate

private def AllAt (input : machine.Input) (stop : Nat) (P : RelationalSource.Record → Prop) :=
  ∀ j : Usize, j.val < stop → ∃ r, recordAt input j = some r ∧ P r

private theorem all_next {input : machine.Input} {i : Usize} {r : RelationalSource.Record}
    (read : recordAt input i = some r) (P : RelationalSource.Record → Prop) :
    AllAt input (i.val + 1) P ↔ AllAt input i.val P ∧ P r := by
  constructor
  · intro all
    obtain ⟨_, same, ok⟩ := all i (Nat.lt_succ_self _)
    cases Option.some.inj (read.symm.trans same)
    exact ⟨fun j before => all j (Nat.lt_succ_of_lt before), ok⟩
  · rintro ⟨prior, ok⟩ j before
    by_cases same : j = i
    · subst j
      exact ⟨r, read, ok⟩
    have diff : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
    exact prior _ (by omega)

structure Scan (input : machine.Input) (stop : Nat) (bits : List Bool) (cycle ground right : Bool) : Prop where
  bound : stop ≤ nodes input
  valid : AllAt input stop (Supported input)
  seen : cycle = true ↔ ∃ (i : Usize) (r : RelationalSource.Record), i.val < stop ∧
      recordAt input i = some r ∧ r.1 = 6#u8 ∧ i ≤ r.2.1
  grounded : ground = true ↔ AllAt input stop (admissible input)
  leaves : right = true ↔ AllAt input stop (RightLeaf input)
  size : bits.length = stop
  marked : ∀ j : Usize, bits[j.val]? = some true ↔ j.val < stop ∧ Bounded input j

theorem Scan.empty (input : machine.Input) : Scan input 0 [] false true true := by
  constructor <;> simp [AllAt]

theorem Scan.extend {input : machine.Input} {i : Usize} {cycle ground right new g l bit : Bool}
    {bits : List Bool} {r : RelationalSource.Record}
    (prior : Scan input i.val bits cycle ground right) (inside : i.val < nodes input)
    (read : recordAt input i = some r) (valid : Supported input r)
    (update : new = true ↔ cycle = true ∨ (r.1 = 6#u8 ∧ i ≤ r.2.1))
    (stepG : g = true ↔ ground = true ∧ admissible input r)
    (stepL : l = true ↔ right = true ∧ RightLeaf input r)
    (value : bit = true ↔ Rule input r (fun j => bits[j.val]? = some true)) :
    Scan input (i.val + 1) (bits ++ [bit]) new g l := by
  refine ⟨inside, (all_next read _).mpr ⟨prior.valid, valid⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update, prior.seen]
    constructor
    · rintro (⟨j,t,earlier,rest⟩ | edge)
      · exact ⟨j,t,Nat.lt_succ_of_lt earlier,rest⟩
      · exact ⟨i,r,Nat.lt_succ_self _,read,edge⟩
    · rintro ⟨j,t,before,stored,edge⟩
      by_cases same : j = i
      · subst j
        cases Option.some.inj (read.symm.trans stored)
        exact .inr edge
      have diff : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
      exact .inl ⟨j,t,by omega,stored,edge⟩
  · rw [stepG, prior.grounded, all_next read]
  · rw [stepL, prior.leaves, all_next read]
  · simp [prior.size]
  · intro j
    by_cases same : j = i
    · subst j
      rw [List.getElem?_append_right prior.size.le, prior.size, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.lt_succ_self, true_and, value]
      have eq : (fun j : Usize => bits[j.val]? = some true) =
          (fun j : Usize => j.val < i.val ∧ Bounded input j) :=
        funext fun j => propext (prior.marked j)
      rw [eq]
      refine ⟨fun p => ?_, fun h => h.unfold read⟩
      rw [Bounded]
      exact ⟨inside, r, read, by simpa only [exists_prop] using p⟩
    have diff : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
    by_cases earlier : j.val < i.val
    · rw [List.getElem?_append_left (by rw [prior.size]; exact earlier), prior.marked]
      simp [earlier, Nat.lt_succ_of_lt earlier]
    have beyond : i.val + 1 ≤ j.val := by omega
    rw [List.getElem?_eq_none (by simpa [prior.size] using beyond)]
    simp [Nat.not_lt.mpr beyond]

theorem Scan.accept {input : machine.Input} {cycle ground right bit : Bool} {bits : List Bool}
    (ok : Scan input (nodes input) bits cycle ground right)
    (root : bit = true ↔ bits[input.root.val]? = some true) :
    (cycle = true ∧ (ground = true ∨ right = true ∧ bit = true)) ↔
      Eligible input ∧ BackEdge input ∧ (AllGround input ∨ RightLeaves input ∧ Bounded input input.root) := by
  have last : bit = true ↔ Bounded input input.root := by
    rw [root, ok.marked]
    exact ⟨And.right, fun h => ⟨by rw [Bounded] at h; exact h.1, h⟩⟩
  rw [ok.seen, ok.grounded, ok.leaves, last]
  exact ⟨fun rest => ⟨ok.valid, rest⟩, And.right⟩

end RwLogVerified.Closure
