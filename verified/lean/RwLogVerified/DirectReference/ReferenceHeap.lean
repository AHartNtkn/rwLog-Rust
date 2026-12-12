import RwLogVerified.DirectReference.ReferenceStructureHeap
import RwLogVerified.DirectReference.ReadHeap
import RwLogVerified.Gate
import RwLogVerified.DirectReference.LeafRows

/-! Append-only storage and immutable input for arbitrary successful
protected credits and execution prefixes. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

private theorem append_row_storage {before after : machine.Reference} {event : machine.Step}
    {how : machine.ReadFor} {row : machine.Row}
    (executed : before.append_row how row = .ok (event, after)) :
    after.input = before.input ∧ LeafHeapExtends before after := by
  obtain ⟨rows, receipt, input, sameNodes, sameGuards, sameRows⟩ := append_row_heap_receipt executed
  refine ⟨input, ?_, ?_, ?_⟩
  · rw [sameNodes]; exact .refl _
  · rw [sameGuards]; exact .refl _
  · rw [sameRows]; exact ⟨[row], vec_push_result receipt⟩

private theorem read_step_storage {before after : machine.Reference} {event : machine.Step}
    {reader : readback.Readback} {how : machine.ReadFor}
    (executed : before.read_step reader how = .ok (event, after)) :
    after.input = before.input ∧ LeafHeapExtends before after := by
  unfold machine.Reference.read_step at executed
  obtain ⟨⟨observation, nextReader, nodes, guards⟩, read, assembled⟩ :=
    SourceCertificate.returnedBind executed
  have ⟨oldNodes, oldGuards⟩ := reader_appends _ _ _ _ _ _ _ _ read
  cases observation with
  | Pending | Malformed =>
    cases Result.ok_injective assembled
    exact ⟨rfl, oldNodes, oldGuards, .refl _⟩
  | Ready row =>
    have ⟨input, extended⟩ := append_row_storage assembled
    exact ⟨input, oldNodes.trans extended.nodes, oldGuards.trans extended.guards, extended.rows⟩

private theorem dispatch_result {A B : Type} {call : Result (A × B)} {a : A} {b : B}
    (returned : (do
      let (response, state) ← call
      ok (state, response)) = .ok (b, a)) : call = .ok (a, b) := by
  obtain ⟨⟨response, state⟩, executed, same⟩ := SourceCertificate.returnedBind returned
  cases Result.ok_injective same
  exact executed

/-- Every successful extracted reference step retains the input and all
prior node, guard, and row handles. This is independent of round state and
covers an actual Malformed event as well as ordinary transitions. -/
theorem reference_step_heap_extends {before after : machine.Reference} {event : machine.Step}
    (executed : before.step = .ok (event, after)) :
    after.input = before.input ∧ LeafHeapExtends before after := by
  simp only [machine.Reference.step, core.mem.replace] at executed
  obtain ⟨⟨middle, status⟩, dispatched, finished⟩ := SourceCertificate.returnedBind executed
  have from_cold {state : machine.Reference}
      (stable : ReferenceHeapSame { before with phase := .Normalize } state) :
      state.input = before.input ∧ LeafHeapExtends before state :=
    ⟨stable.1, stable.extends.nodes, stable.extends.guards, stable.extends.rows⟩
  have intermediate : middle.input = before.input ∧ LeafHeapExtends before middle := by
    cases phase : before.phase
    all_goals simp only [phase] at dispatched
    case Normalize => exact from_cold (normalize_heap_same (dispatch_result dispatched))
    case Matching => exact from_cold (match_heap_same (dispatch_result dispatched))
    case Emitting => exact from_cold (emit_heap_same (dispatch_result dispatched))
    case Reading =>
      have ⟨input, heap⟩ := read_step_storage (dispatch_result dispatched)
      exact ⟨input, heap.nodes, heap.guards, heap.rows⟩
    case Complete =>
      cases Result.ok_injective dispatched
      exact ⟨rfl, .refl _, .refl _, .refl _⟩
    case Malformed =>
      cases Result.ok_injective dispatched
      exact ⟨rfl, .refl _, .refl _, .refl _⟩
  have final : ReferenceHeapSame middle after := by
    obtain ⟨_, _, latched⟩ := SourceCertificate.returnedBind finished
    split at latched <;> cases Result.ok_injective latched <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨final.1.trans intermediate.1, intermediate.2.trans final.extends⟩

end RwLogVerified.DirectReference

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference

/-- An arbitrary finite native budget prefix preserves the storage behind
every previously decoded row, across emissions and completion. -/
theorem ReferenceRun.heap_extends {before after : machine.Reference} {credits : Nat}
    {rows : List Usize} {status : gate.Status} (run : ReferenceRun before credits rows status after) :
    after.input = before.input ∧ LeafHeapExtends before after := by
  induction run with
  | pause _ => exact ⟨rfl, .refl _⟩
  | complete taken => exact reference_step_heap_extends taken
  | pending taken _ prior | emit taken _ prior =>
    obtain ⟨input, heap⟩ := reference_step_heap_extends taken
    exact ⟨prior.1.trans input, heap.trans prior.2⟩

/-- Earlier answers keep their concrete meaning at the end of any
successful native reference prefix. -/
theorem ReferenceRun.keeps_row {before after : machine.Reference} {credits : Nat}
    {rows : List Usize} {status : gate.Status} {spell : Nat → Sym} {id : Usize} {span : Span}
    (run : ReferenceRun before credits rows status after) (known : ConcreteRowAt spell before id span) :
    ConcreteRowAt spell after id span :=
  known.kept run.heap_extends.2

theorem advance_keeps_input {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (run : before.advance work available = .ok (out, after)) :
    after.reference.input = before.reference.input := by
  obtain ⟨events, service, _, _, _⟩ := advance_trace run
  have stable {first last : State} {schedule : List (Option machine.Step)}
      (trace : Service work available first schedule last) :
      (stateQuery last).reference.input = (stateQuery first).reference.input := by
    induction trace with
    | stop => rfl
    | @more start middle final event events within served time graph next ih =>
      cases served with
      | tick pending choose ran published status =>
        cases event with
        | none => exact ih.trans (congrArg machine.Reference.input ran)
        | some outcome => exact ih.trans (reference_step_heap_extends ran).1
  exact stable service

end RwLogVerified.Gate
