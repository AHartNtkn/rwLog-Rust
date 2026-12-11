import RwLogVerified.MacroTree.Scope

/-! Structural certificates for topologically ordered native macro rules. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.MacroTree

structure ScopedPrefix (states parameters arity : Nat) (code : List macro_tree.Instruction)
    (flags : List Bool) : Prop where
  length : flags.length ≤ code.length
  checked : ∀ i < flags.length, ∃ op restricted, code[i]? = some op ∧ flags[i]? = some restricted ∧
    Scoped states parameters arity (flags.take i) op restricted

structure RuleAt (states parameters arity : Nat) (rule : macro_tree.Rule) : Prop where
  nonempty : rule.code.val ≠ []
  checked : ∃ flags, flags.length = rule.code.val.length ∧ ScopedPrefix states parameters arity rule.code.val flags

private theorem ScopedPrefix.push {states parameters arity : Nat} {code : List macro_tree.Instruction}
    {flags : List Bool} (h : ScopedPrefix states parameters arity code flags) (more : flags.length < code.length)
    {instruction : macro_tree.Instruction} (opcode : code[flags.length]? = some instruction)
    {restricted : Bool} (checked : Scoped states parameters arity flags instruction restricted) :
    ScopedPrefix states parameters arity code (flags ++ [restricted]) := by
  constructor
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro i hi
    have hEnd : i ≤ flags.length := by simpa using hi
    rcases Nat.lt_or_eq_of_le hEnd with early | rfl
    · obtain ⟨op, flag, hop, hf, hscope⟩ := h.checked i early
      refine ⟨op, flag, hop, ?_, ?_⟩
      · rwa [List.getElem?_append_left early]
      · simpa only [List.take_append_of_le_length early.le] using hscope
    · refine ⟨instruction, restricted, opcode, ?_, ?_⟩
      · simp
      · simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using checked

private theorem rule_loop_spec (code : Vec macro_tree.Instruction) (states parameters arity origin fuel : Usize)
    (flags : Vec Bool) (hflags : ScopedPrefix states.val parameters.val arity.val code.val flags.val)
    (hspent : fuel.val ≤ origin.val) : macro_tree.check_rule_loop code states parameters arity fuel flags ⦃ failure left =>
      left.val ≤ origin.val ∧ (failure = none → ∃ found, found.length = code.val.length ∧
        ScopedPrefix states.val parameters.val arity.val code.val found) ⦄ := by
  unfold macro_tree.check_rule_loop
  let invariant (state : Usize × Vec Bool) : Prop := state.1.val ≤ origin.val ∧
    ScopedPrefix states.val parameters.val arity.val code.val state.2.val
  apply loop.spec_decr_nat (fun state : Usize × Vec Bool => code.val.length - state.2.val.length) invariant
  · rintro ⟨fuelHere, recorded⟩ ⟨fuelBound, hscope⟩
    unfold macro_tree.check_rule_loop.body
    dsimp only
    split
    · have hi : recorded.val.length < code.val.length := by scalar_tac
      step with Vec.index_usize_spec code recorded.len hi as ⟨opcode, hop⟩
      step with check_instruction_spec opcode states parameters arity recorded.deref fuelHere as ⟨status, left, hs⟩
      have leftBound : left.val ≤ origin.val := hs.1.trans fuelBound
      cases status with
      | Err _ => exact (WP.spec_ok _).mpr ⟨leftBound, by simp⟩
      | Ok restricted =>
        have scope : Scoped states.val parameters.val arity.val recorded.val opcode restricted := by
          simpa only [Vec.deref, Slice.from_val] using hs.2
        have alloc : recorded.val.length < Usize.max := by scalar_tac
        step with Vec.push_spec recorded restricted alloc as ⟨next, hn⟩
        have hcode : code.val[recorded.val.length]? = some opcode := by
          rw [List.getElem?_eq_getElem hi]
          simpa only [Vec.len_val] using congrArg some hop.symm
        refine ⟨⟨leftBound, hn ▸ hscope.push hi hcode scope⟩, ?_⟩
        have nextLength : next.val.length = recorded.val.length + 1 := by simp [hn]
        omega
    · have hbound := hscope.length
      have length : recorded.val.length = code.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨fuelBound, fun _ => ⟨recorded.val, length, hscope⟩⟩
  · exact ⟨hspent, hflags⟩

theorem check_rule_spec (rule : macro_tree.Rule) (states parameters arity cap fuel : Usize) :
    macro_tree.check_rule rule states parameters arity cap fuel ⦃ failure left =>
      left.val ≤ fuel.val ∧ (failure = none → RuleAt states.val parameters.val arity.val rule) ⦄ := by
  unfold macro_tree.check_rule
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Nat.le_refl _, by simp⟩
  · step with Vec.is_empty.spec rule.code as ⟨empty, hempty⟩
    split
    · exact (WP.spec_ok _).mpr ⟨Nat.le_refl _, by simp⟩
    · have hn : rule.code.val ≠ [] := by simp_all
      have init : ScopedPrefix states.val parameters.val arity.val rule.code.val (Vec.new Bool).val := by
        refine ⟨by simp, ?_⟩
        simp
      refine WP.spec_mono (rule_loop_spec rule.code states parameters arity fuel fuel _ init le_rfl) ?_
      intro (failure, left) h
      exact ⟨h.1, fun ok => ⟨hn, h.2 ok⟩⟩

end RwLogVerified.MacroTree
