import RwLogVerified.MacroTree.Layout

/-! The Rust validator admits only proper-child calls with parameter-only arguments. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.MacroTree

def ArgumentAt (flags : List Bool) (reference : Usize) : Prop :=
  flags[reference.val]? = some true

private structure CheckedArguments (arguments : Slice Usize) (flags : Slice Bool) (index : Usize) : Prop where
  length : index.val ≤ arguments.val.length
  checked : ∀ i : Nat, (before : i < index.val) → ArgumentAt flags.val (arguments.val[i]'(before.trans_le length))

private theorem argument_loop_spec (arguments : Slice Usize) (flags : Slice Bool) (index : Usize)
    (h : CheckedArguments arguments flags index) : macro_tree.parameter_arguments_loop arguments flags index ⦃ final =>
      CheckedArguments arguments flags final ∧
        (∀ rest : final.val < arguments.val.length, ¬ ArgumentAt flags.val (arguments.val[final.val]'rest)) ⦄ := by
  unfold macro_tree.parameter_arguments_loop
  apply loop.spec_decr_nat (fun i : Usize => arguments.val.length - i.val) (CheckedArguments arguments flags)
  · intro current hc
    unfold macro_tree.parameter_arguments_loop.body
    dsimp only
    split
    · have hi : current.val < arguments.val.length := by scalar_tac
      step with Slice.index_usize_spec arguments current hi as ⟨reference, href⟩
      split
      · rw [WP.spec_ok]
        refine ⟨hc, fun _ => ?_⟩
        rw [← href]
        intro included
        have good := (List.getElem?_eq_some_iff.mp included).1
        scalar_tac
      · have hr : reference.val < flags.val.length := by scalar_tac
        step with Slice.index_usize_spec flags reference hr as ⟨flag, hflag⟩
        have refAt : flags.val[reference.val]? = some flag := (List.getElem?_eq_getElem hr).trans (congrArg some hflag.symm)
        split
        · rename_i used
          step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have nextEq : next.val = current.val + 1 := by scalar_tac
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro i hbefore
          rcases Nat.lt_or_eq_of_le (show i ≤ current.val by omega) with hb | rfl
          · exact hc.checked i hb
          · simpa only [← href, ArgumentAt, used] using refAt
        · rename_i denied
          rw [WP.spec_ok]
          refine ⟨hc, fun _ => ?_⟩
          rw [← href, ArgumentAt, refAt]
          simpa using denied
    · exact (WP.spec_ok _).mpr ⟨hc, fun _ => by scalar_tac⟩
  · exact h

theorem parameter_arguments_spec (arguments : Slice Usize) (flags : Slice Bool) :
    macro_tree.parameter_arguments arguments flags ⦃ valid =>
      valid = true ↔ ∀ reference ∈ arguments.val, ArgumentAt flags.val reference ⦄ := by
  unfold macro_tree.parameter_arguments
  have init : CheckedArguments arguments flags 0#usize := by
    refine ⟨by scalar_tac, fun i hi => ?_⟩
    scalar_tac
  step with argument_loop_spec arguments flags 0#usize init as ⟨index, hprefix, hstop⟩
  rw [decide_eq_true_eq]
  constructor
  · intro complete reference mem
    have length : index.val = arguments.val.length := by scalar_tac
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact hprefix.checked i (by omega)
  · intro all
    have length : index.val = arguments.val.length := by
      have hbound := hprefix.length
      by_contra less
      have hi : index.val < arguments.val.length := by omega
      exact hstop hi (all _ (List.getElem_mem hi))
    scalar_tac

/-- The flag records that the emitted term uses only parameters and constructors. -/
def Scoped (states parameters arity : Nat) (flags : List Bool) (instruction : macro_tree.Instruction)
    (restricted : Bool) : Prop :=
  match instruction with
  | .Symbol _ => restricted = true
  | .Application left right => ∃ l r, flags[left.val]? = some l ∧ flags[right.val]? = some r ∧ restricted = (l && r)
  | .Parameter index => index.val < parameters ∧ restricted = true
  | .Child state position arguments => state.val < states ∧ position.val < arity ∧
      arguments.val.length = parameters ∧ (∀ reference ∈ arguments.val, ArgumentAt flags reference) ∧ restricted = false

def ScopeStep (states parameters arity : Nat) (flags : List Bool) (instruction : macro_tree.Instruction)
    (fuel : Usize) (result : core.result.Result Bool macro_tree.Failure) (rest : Usize) : Prop :=
  rest.val ≤ fuel.val ∧ match result with
    | .Err _ => True
    | .Ok restricted => Scoped states parameters arity flags instruction restricted

theorem check_instruction_spec (instruction : macro_tree.Instruction) (states parameters arity : Usize)
    (flags : Slice Bool) (fuel : Usize) : macro_tree.check_instruction instruction states parameters arity flags fuel ⦃ out rest =>
      ScopeStep states.val parameters.val arity.val flags.val instruction fuel out rest ⦄ := by
  unfold macro_tree.check_instruction
  step with spend_spec fuel 1#usize as ⟨paid, remaining, hpaid, hremaining⟩
  have bound : remaining.val ≤ fuel.val := by split at hremaining <;> omega
  split
  · cases instruction <;> dsimp only
    case Symbol code => exact (WP.spec_ok _).mpr ⟨bound, rfl⟩
    case Application left right =>
      split
      · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
      · have hl : left.val < flags.val.length := by scalar_tac
        split
        · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
        · have hr : right.val < flags.val.length := by scalar_tac
          step with Slice.index_usize_spec flags left hl as ⟨l, hleft⟩
          have lAt : flags.val[left.val]? = some l := (List.getElem?_eq_getElem hl).trans (congrArg some hleft.symm)
          split
          · rename_i eq
            step with Slice.index_usize_spec flags right hr as ⟨r, hright⟩
            have rAt : flags.val[right.val]? = some r := (List.getElem?_eq_getElem hr).trans (congrArg some hright.symm)
            exact ⟨bound, l, r, lAt, rAt, by simp [eq]⟩
          · rename_i neq
            refine (WP.spec_ok _).mpr ⟨bound, l, flags.val[right.val], lAt, List.getElem?_eq_getElem hr, ?_⟩
            cases l <;> simp_all
    case Parameter index =>
      split
      · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
      · exact (WP.spec_ok _).mpr ⟨bound, by scalar_tac, rfl⟩
    case Child state position arguments =>
      split
      · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
      · have hs : state.val < states.val := by scalar_tac
        split
        · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
        · have hp : position.val < arity.val := by scalar_tac
          split
          · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
          · have len : arguments.val.length = parameters.val := by scalar_tac
            step with spend_spec remaining arguments.len as ⟨payArgs, left, hpay, hleft⟩
            have leftBound : left.val ≤ fuel.val := by split at hleft <;> omega
            split
            · step with parameter_arguments_spec arguments.deref flags as ⟨valid, hvalid⟩
              split
              · rename_i yes
                have checked : ∀ ref ∈ arguments.val, ArgumentAt flags.val ref := by
                  simpa only [Vec.deref, Slice.from_val] using hvalid.mp yes
                exact (WP.spec_ok _).mpr ⟨leftBound, hs, hp, len, checked, rfl⟩
              · exact (WP.spec_ok _).mpr ⟨leftBound, trivial⟩
            · exact (WP.spec_ok _).mpr ⟨leftBound, trivial⟩
  · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩

end RwLogVerified.MacroTree
