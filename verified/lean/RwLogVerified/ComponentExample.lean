import RwLogVerified.ComponentBase
import RwLogVerified.RecursiveExample

/-! Selection of the finite evaluator on the two recursive source layouts. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std RwLog rwlog_certificate
open Factor (Context InputAt)
open SourceCertificate (RawProgram RawExpr ExprAt)
open RecursiveExample (unseeded seeded seed query)
open Closure

variable {ctx : Context} {tape : source.SourceTape} {input : machine.Input}

theorem ground_selected (ground : Fits input ∧ AllGround input ∧ BackEdge input) :
    Selected input := by
  obtain ⟨fits, all, edge⟩ := ground
  refine ⟨fits, ?_, edge, .inl all⟩
  intro i inside
  obtain ⟨⟨op,x,y,a,b⟩, stored, valid⟩ := all i inside
  refine ⟨_, stored, fun span => ?_⟩
  obtain ⟨empty, left, right⟩ := valid span
  exact ⟨empty, .Point x y, by simp [rwlog_driver.family.leaf, StorageRead.read_vec, left, right],
    by simp⟩

private theorem call_record {raw : RawProgram} {i : Usize} {spelling : String}
    (valid : InputAt ctx raw query tape input) (typed : ExprAt tape i (.Call spelling)) :
    ∃ entry ∈ input.bodies.val, recordAt input i = some (6#u8, entry, 0#usize, 0#usize, 0#usize) := by
  cases typed with
  | call inst named spelled =>
    obtain ⟨_, entry, _, here, _⟩ := valid.accepted.resolve_call (.call inst named spelled) inst
    rw [← valid.bodies] at here
    exact ⟨entry, List.mem_of_getElem? here,
      by simp [recordAt, valid.typed.instructions, inst, RelationalSource.encode, here]⟩

theorem unseeded_selected (valid : InputAt ctx unseeded query tape input)
    (size : nodes input = 3) (terms : width input = 1)
    (bodies : input.bodies.val = [0#usize, 1#usize]) (root : input.root = 2#usize) :
    Selected input := by
  apply ground_selected
  obtain ⟨_, p, _, _, pAt, pBody⟩ := valid.accepted.declarations 0 "p" (.Call "q") rfl
  obtain ⟨_, q, _, _, qAt, qBody⟩ := valid.accepted.declarations 1 "q" query rfl
  have rootAt := valid.accepted.queryAt
  rw [← valid.bodies, bodies] at pAt qAt
  rw [← valid.root, root] at rootAt
  obtain rfl : 0#usize = p := Option.some.inj pAt
  obtain rfl : 1#usize = q := Option.some.inj qAt
  obtain ⟨_, _, first⟩ := call_record valid pBody
  obtain ⟨_, _, second⟩ := call_record valid qBody
  obtain ⟨_, _, last⟩ := call_record valid rootAt
  refine ⟨?_, ?_, 0#usize, _, by rw [size]; scalar_tac, first, rfl, by scalar_tac⟩
  · unfold Fits period capacity
    rw [size, terms]
    scalar_tac
  · intro i bound
    rw [size] at bound
    have positions : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
    rcases positions with rfl | rfl | rfl
    · exact ⟨_, first, by simp [admissible]⟩
    · exact ⟨_, second, by simp [admissible]⟩
    · exact ⟨_, last, by simp [admissible]⟩

private theorem seed_record {i : Usize} (valid : InputAt ctx seeded query tape input)
    (typed : ExprAt tape i seed) :
    ∃ r, recordAt input i = some r ∧ admissible input r ∧ r.1 = 1#u8 := by
  cases typed with
  | @span _ _ l r guards inst matched =>
    have empty : guards.first = guards.end := by
      have ordered := matched.window.1
      have len := matched.window.2.2
      change guards.end.val - guards.first.val = 0 at len
      exact UScalar.eq_of_val_eq (by omega)
    refine ⟨(1#u8, l, r, guards.first, guards.end),
      by simp [recordAt, valid.typed.instructions, inst, RelationalSource.encode], ?_, rfl⟩
    refine fun _ => ⟨empty, ?_, ?_⟩
    · apply (SourceIndex.ground_iff valid.layout ctx.spell _).mpr
      rw [valid.same]
      cases matched.lhs with
      | sym stored _ => exact ⟨_, .sym stored⟩
    · apply (SourceIndex.ground_iff valid.layout ctx.spell _).mpr
      rw [valid.same]
      cases matched.rhs with
      | sym stored _ => exact ⟨_, .sym stored⟩

theorem seeded_selected (valid : InputAt ctx seeded query tape input)
    (size : nodes input = 4) (terms : width input = 3)
    (bodies : input.bodies.val = [2#usize]) (root : input.root = 3#usize) :
    Selected input := by
  apply ground_selected
  obtain ⟨_, p, _, _, pAt, pBody⟩ := valid.accepted.declarations 0 "p" (.Or seed query) rfl
  have rootAt := valid.accepted.queryAt
  rw [← valid.bodies, bodies] at pAt
  rw [← valid.root, root] at rootAt
  obtain rfl : 2#usize = p := Option.some.inj pAt
  obtain ⟨_, _, last⟩ := call_record valid rootAt
  cases pBody with
  | @or _ l r _ _ inst lBefore rBefore left right =>
    obtain ⟨entry, member, recur⟩ := call_record valid right
    obtain ⟨recd, fact, ok, tag⟩ := seed_record valid left
    simp [bodies] at member
    subst entry
    have different : l ≠ r := by
      intro same
      subst r
      have equal := Option.some.inj (fact.symm.trans recur)
      rw [equal] at tag
      contradiction
    have union : recordAt input 2#usize = some (2#u8, l, r, 0#usize, 0#usize) := by
      rw [recordAt, valid.typed.instructions, inst]
      rfl
    refine ⟨?_, ?_, r, _, by rw [size]; scalar_tac, recur, rfl, by scalar_tac⟩
    · unfold Fits period capacity
      rw [size, terms]
      scalar_tac
    · intro i bound
      rw [size] at bound
      have positions : i = l ∨ i = r ∨ i = 2#usize ∨ i = 3#usize := by scalar_tac
      rcases positions with rfl | rfl | rfl | rfl
      · exact ⟨_, fact, ok⟩
      · exact ⟨_, recur, by simp [admissible]⟩
      · exact ⟨_, union, by simp [admissible]⟩
      · exact ⟨_, last, by simp [admissible]⟩

end RwLogVerified.Component
