import RwLogVerified.DirectReference.ReadScope
import RwLogVerified.DirectTerm.Unifier

/-! The actual matching transition starts readback with the bank just solved
and the selected operands' exact ports and guard ranges. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View DecisionAt EqsSat Model)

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

def fusionEndpoint (operation : machine.Binary) (first second : machine.Row) : View :=
  match operation with
  | .Compose => ⟨second.right, first.width⟩
  | _ => ⟨first.right, 0#usize⟩

def fusionRight (input : machine.MatchInput) : View :=
  fusionEndpoint input.pair.operation input.first input.second

/-- The shared readback constructor preserves the solver bank and reads
both guard ranges in their original disjoint scopes. -/
theorem fused_readback_spec (operation : machine.Binary) (first second : machine.Row)
    (bindings : alloc.vec.Vec (Option View)) (outputAt : Usize) (supported : operation ≠ .Union) :
    machine.fused_readback operation first second bindings outputAt ⦃ result =>
      ∃ reader, result = some reader ∧
        ReaderStart reader (.Solved bindings) ⟨first.left, 0#usize⟩ (fusionEndpoint operation first second)
          ⟨first.first_guard, first.end_guard, 0#usize⟩
          ⟨second.first_guard, second.end_guard, first.width⟩ outputAt ⦄ := by
  cases operation
  case Union => exact (supported rfl).elim
  all_goals
    simp only [machine.fused_readback, machine.port, fusionEndpoint, bind_ok]
    step with readback_new_spec _ _ _ _ _ _ as ⟨reader, started⟩
    exact ⟨reader, rfl, started⟩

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
  simp only [machine.Reference.match_step, taken, bind_ok, Runtime.Term.bindings_exact]
  step with fused_readback_spec input.pair.operation input.first input.second solved.state.bindings
    state.guards.len operation as ⟨result, reader, selected, installed⟩
  subst result
  simp only [WP.spec_ok]
  exact ⟨rfl, reader, rfl, installed⟩

/-- A successful native solver decision supplies exactly the mathematical
substitution consumed by the reader's solved scope. -/
theorem solved_read_context (symbols : Slice String) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (names : Nat → Sym)
    (solved : direct.Unifier) (width : Usize) (equations : List Runtime.Term.Equation)
    (accepted : DecisionAt nodes.deref names width equations solved .Solved)
    (loaded : solved.state.bindings.val.length = width.val) :
    ∃ θ, (⟨symbols, input.terms.deref, nodes.deref, names, .Solved solved.state.bindings, θ⟩ :
      ReadContext).Well ∧ EqsSat nodes.deref names width.val θ equations ∧
      ∀ {W : Type} (σ : Nat → Term W), EqsSat nodes.deref names width.val σ equations →
        ∀ x, (θ x).bind σ = σ x := by
  obtain ⟨model, bank, checked, general⟩ := accepted
  refine ⟨model, ?_, checked, general⟩
  change Model nodes.deref names solved.state.bindings.val.length solved.state.bindings.val model
  rw [loaded]
  exact bank

end RwLogVerified.DirectReference
