import RwLogVerified.MacroTree.Rules

/-! Validation of all state rules for each ranked constructor. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.MacroTree

def ConstructorAt (states parameters : Nat) (row : macro_tree.Constructor) : Prop :=
  row.rules.val.length = states ∧ ∀ rule ∈ row.rules.val, RuleAt states parameters row.arity.val rule

def ProgramAt (program : macro_tree.Program) : Prop :=
  program.start.val < program.states.val ∧
    ∀ row ∈ program.constructors.val, ConstructorAt program.states.val program.parameters.val row

private theorem extend_prefix {A : Type} {values : List A} {index : Nat} (bound : index < values.length)
    (valid : A → Prop) (prior : ∀ entry ∈ values.take index, valid entry) (new : valid values[index]) :
    ∀ entry ∈ values.take (index + 1), valid entry := by
  rw [List.take_succ_eq_append_getElem bound]
  intro entry member
  rcases List.mem_append.mp member with previous | single
  · exact prior _ previous
  · obtain rfl : entry = values[index] := List.mem_singleton.mp single
    exact new

private theorem constructor_loop_spec (rules : Vec macro_tree.Rule) (states parameters arity cap origin fuel cursor : Usize)
    (scope : ∀ rule ∈ rules.val.take cursor.val, RuleAt states.val parameters.val arity.val rule)
    (hcursor : cursor.val ≤ rules.val.length) (hspent : fuel.val ≤ origin.val) :
    macro_tree.check_constructor_loop arity rules states parameters cap fuel cursor none ⦃ failure rest =>
      rest.val ≤ origin.val ∧ (failure = none → ∀ rule ∈ rules.val, RuleAt states.val parameters.val arity.val rule) ⦄ := by
  unfold macro_tree.check_constructor_loop
  let invariant (state : Usize × Usize × Option macro_tree.Failure) : Prop :=
    state.1.val ≤ origin.val ∧ state.2.2 = none ∧ state.2.1.val ≤ rules.val.length ∧
      ∀ rule ∈ rules.val.take state.2.1.val, RuleAt states.val parameters.val arity.val rule
  apply loop.spec_decr_nat (fun state : Usize × Usize × Option macro_tree.Failure =>
    rules.val.length - state.2.1.val) invariant
  · rintro ⟨currentFuel, position, stopped⟩ ⟨hFuel, hStop, hPosition, checked⟩
    change stopped = none at hStop
    subst stopped
    dsimp only at hFuel hPosition checked
    unfold macro_tree.check_constructor_loop.body
    dsimp only
    split
    · have hi : position.val < rules.val.length := by scalar_tac
      step with Vec.index_usize_spec rules position hi as ⟨rule, hr⟩
      step with check_rule_spec rule states parameters arity cap currentFuel as ⟨error, left, hleft, hcheck⟩
      have leftBound : left.val ≤ origin.val := hleft.trans hFuel
      cases error with
      | some reason => exact (WP.spec_ok _).mpr ⟨leftBound, by simp⟩
      | none =>
        change WP.spec (do
          let next ← position + 1#usize
          ok (.cont (left, next, none) : ControlFlow (Usize × Usize × Option macro_tree.Failure)
            (Option macro_tree.Failure × Usize))) _
        step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have nextEq : next.val = position.val + 1 := by scalar_tac
        have nextBound : next.val ≤ rules.val.length := by omega
        have shorter : rules.val.length - next.val < rules.val.length - position.val := by omega
        have current : RuleAt states.val parameters.val arity.val rules.val[position.val] := by
          rw [← hr]
          exact hcheck rfl
        have newly := extend_prefix hi (RuleAt states.val parameters.val arity.val) checked current
        exact ⟨⟨leftBound, rfl, nextBound, by simpa only [nextEq] using newly⟩, shorter⟩
    · have done : position.val = rules.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hFuel, fun _ => by simpa only [done, List.take_length] using checked⟩
  · exact ⟨hspent, rfl, hcursor, scope⟩

theorem check_constructor_spec (row : macro_tree.Constructor) (states parameters cap fuel : Usize) :
    macro_tree.check_constructor row states parameters cap fuel ⦃ failure left =>
      left.val ≤ fuel.val ∧ (failure = none → ConstructorAt states.val parameters.val row) ⦄ := by
  unfold macro_tree.check_constructor
  step with spend_spec fuel 1#usize as ⟨paid, left, hpaid, hleft⟩
  have bound : left.val ≤ fuel.val := by split at hleft <;> omega
  split
  · split
    · exact (WP.spec_ok _).mpr ⟨bound, by simp⟩
    · split
      · exact (WP.spec_ok _).mpr ⟨bound, by simp⟩
      · have length : row.rules.val.length = states.val := by scalar_tac
        refine WP.spec_mono (constructor_loop_spec row.rules states parameters row.arity cap fuel left
          0#usize (by simp) (by scalar_tac) bound) ?_
        intro (failure, rest) h
        exact ⟨h.1, fun accepted => ⟨length, h.2 accepted⟩⟩
  · exact (WP.spec_ok _).mpr ⟨bound, by simp⟩

private theorem program_loop_spec (rows : Slice macro_tree.Constructor) (states parameters cap origin fuel cursor : Usize)
    (scope : ∀ row ∈ rows.val.take cursor.val, ConstructorAt states.val parameters.val row)
    (hcursor : cursor.val ≤ rows.val.length) (hspent : fuel.val ≤ origin.val) :
    macro_tree.check_program_loop rows states parameters cap fuel cursor none ⦃ failure rest =>
      rest.val ≤ origin.val ∧ (failure = none → ∀ row ∈ rows.val, ConstructorAt states.val parameters.val row) ⦄ := by
  unfold macro_tree.check_program_loop
  let invariant (state : Usize × Usize × Option macro_tree.Failure) : Prop :=
    state.1.val ≤ origin.val ∧ state.2.2 = none ∧ state.2.1.val ≤ rows.val.length ∧
      ∀ row ∈ rows.val.take state.2.1.val, ConstructorAt states.val parameters.val row
  apply loop.spec_decr_nat (fun state : Usize × Usize × Option macro_tree.Failure =>
    rows.val.length - state.2.1.val) invariant
  · rintro ⟨currentFuel, position, stopped⟩ ⟨hFuel, hStop, hPosition, checked⟩
    change stopped = none at hStop
    subst stopped
    dsimp only at hFuel hPosition checked
    unfold macro_tree.check_program_loop.body
    dsimp only
    split
    · have hi : position.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows position hi as ⟨row, hr⟩
      step with check_constructor_spec row states parameters cap currentFuel as ⟨error, left, hleft, hcheck⟩
      have leftBound : left.val ≤ origin.val := hleft.trans hFuel
      cases error with
      | some reason => exact (WP.spec_ok _).mpr ⟨leftBound, by simp⟩
      | none =>
        change WP.spec (do
          let next ← position + 1#usize
          ok (.cont (left, next, none) : ControlFlow (Usize × Usize × Option macro_tree.Failure)
            (Option macro_tree.Failure × Usize))) _
        step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have nextEq : next.val = position.val + 1 := by scalar_tac
        have nextBound : next.val ≤ rows.val.length := by omega
        have shorter : rows.val.length - next.val < rows.val.length - position.val := by omega
        have validRow : ConstructorAt states.val parameters.val rows.val[position.val] := by
          rw [← hr]
          exact hcheck rfl
        have newly := extend_prefix hi (ConstructorAt states.val parameters.val) checked validRow
        exact ⟨⟨leftBound, rfl, nextBound, by simpa only [nextEq] using newly⟩, shorter⟩
    · have done : position.val = rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hFuel, fun _ => by simpa only [done, List.take_length] using checked⟩
  · exact ⟨hspent, rfl, hcursor, scope⟩

theorem check_program_spec (program : macro_tree.Program) (capacity fuel : Usize) :
    macro_tree.check_program program.constructors program.states program.parameters program.start capacity fuel ⦃ failure left =>
      left.val ≤ fuel.val ∧ (failure = none → ProgramAt program) ⦄ := by
  unfold macro_tree.check_program
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Nat.le_refl _, by simp⟩
  · split
    · exact (WP.spec_ok _).mpr ⟨Nat.le_refl _, by simp⟩
    · have start : program.start.val < program.states.val := by scalar_tac
      refine WP.spec_mono (program_loop_spec program.constructors program.states program.parameters
        capacity fuel fuel 0#usize (by simp) (by scalar_tac) le_rfl) ?_
      intro (failure, rest) h
      exact ⟨h.1, fun accepted => ⟨start, h.2 accepted⟩⟩

end RwLogVerified.MacroTree
