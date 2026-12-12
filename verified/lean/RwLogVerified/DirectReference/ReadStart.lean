import RwLogVerified.DirectReference.ReadScope
import RwLogVerified.DirectTerm.Unifier

/-! The actual matching transition starts readback with the bank just solved
and the selected operands' exact ports and guard ranges. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (View DecisionAt EqsSat Model)

structure ReaderStart (reader : readback.Readback) (scope : readback.Scope) (left right : View)
    (first second : readback.GuardRange) (outputAt : Usize) : Prop where
  scopeAt : reader.scope = scope
  leftAt : reader.left = left
  rightAt : reader.right = right
  firstAt : reader.first = first
  secondAt : reader.second = second
  root : reader.root = .Left
  idle : reader.running = false
  pending : reader.append_guard = none
  phase : reader.reifier.phase = .Stack
  stack : reader.reifier.stack.val = []
  values : reader.reifier.values.val = []
  memo : reader.reifier.memo.val = []
  names : reader.reifier.names.val = []
  guardStart : reader.row.first_guard = outputAt
  guardEnd : reader.row.end_guard = outputAt

theorem readback_new_spec (scope : readback.Scope) (left right : View) (first second : readback.GuardRange)
    (outputAt : Usize) :
    readback.Readback.new scope left right first second outputAt ⦃ reader =>
      ReaderStart reader scope left right first second outputAt ⦄ := by
  simp [readback.Readback.new, readback.Reifier.new, ReaderStart.mk, alloc.vec.Vec.new, WP.spec_ok]

def fusionRight (input : machine.MatchInput) : View :=
  match input.pair.operation with
  | .Compose => ⟨input.second.right, input.first.width⟩
  | _ => ⟨input.first.right, 0#usize⟩

/-- A solved match physically transfers the very bank checked by the native
matching theorem, preserving both guard operand ranges and their offsets. -/
theorem match_solved_readback (state : machine.Reference) (job solved : direct.Unifier)
    (input : machine.MatchInput) (operation : input.pair.operation ≠ .Union)
    (taken : job.step state.nodes.deref = .ok (.Solved, solved)) :
    state.match_step job input ⦃ event after =>
      event = .Pending ∧ ∃ reader,
        after = { state with phase := .Reading reader (.Fuse input.pair) } ∧
        ReaderStart reader (.Solved solved.state.bindings) ⟨input.first.left, 0#usize⟩ (fusionRight input)
          ⟨input.first.first_guard, input.first.end_guard, 0#usize⟩
          ⟨input.second.first_guard, input.second.end_guard, input.first.width⟩ state.guards.len ⦄ := by
  simp only [machine.Reference.match_step, taken, bind_ok, Runtime.Term.bindings_exact, machine.port]
  cases selected : input.pair.operation
  case Union => exact (operation selected).elim
  all_goals
    simp only [fusionRight, selected]
    step with readback_new_spec _ _ _ _ _ _ as ⟨reader, installed⟩
    exact ⟨reader, rfl, installed⟩

/-- A successful native solver decision supplies exactly the mathematical
substitution consumed by the reader's solved scope. -/
theorem solved_read_context (symbols : Slice String) (state : machine.Reference) (names : Nat → Sym)
    (solved : direct.Unifier) (width : Usize) (equations : List Runtime.Term.Equation)
    (accepted : DecisionAt state.nodes.deref names width equations solved .Solved)
    (loaded : solved.state.bindings.val.length = width.val) :
    ∃ θ, (⟨symbols, state.input.terms.deref, state.nodes.deref, names, .Solved solved.state.bindings, θ⟩ :
      ReadContext).Well ∧ EqsSat state.nodes.deref names width.val θ equations ∧
      ∀ {W : Type} (σ : Nat → Term W), EqsSat state.nodes.deref names width.val σ equations →
        ∀ x, (θ x).bind σ = σ x := by
  obtain ⟨model, bank, checked, general⟩ := accepted
  refine ⟨model, ?_, checked, general⟩
  change Model state.nodes.deref names solved.state.bindings.val.length solved.state.bindings.val model
  rw [loaded]
  exact bank

end RwLogVerified.DirectReference
