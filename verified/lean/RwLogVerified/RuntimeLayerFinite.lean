import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeSnapshot

/-! A completion layer's producers use the ordinary activation path. After
slot translation and key narrowing, each installed dependency still points
to a smaller finite producer on the same tape. -/

namespace RwLogVerified.RuntimeLayerFinite

open Aeneas Aeneas.Std rwlog_graph
open RwLog RwLog.Optimized RwLog.Runtime
open GraphOpenCalls
open GraphLowering (DecodesTape decodeInstruction)

def Earlier (nodes : List Instruction) (parent child : Nat) : Prop :=
  child < parent ∧ FiniteAt nodes child

private def InstructionWithin (nodes : List Instruction) (pc : Nat) : DecodedInstruction → Prop
  | .empty | .unit | .equation _ _ | .domain _ => True
  | .call _ _ _ => False
  | .choice left right | .both left right => Earlier nodes pc left ∧ Earlier nodes pc right
  | .hide _ body => Earlier nodes pc body

private theorem decoded_operands {nodes : List Instruction} {pc : Nat} {term : Usize → Pat}
    {plan : DecodedPlan} {decoded : DecodedInstruction} (finite : FiniteAt nodes pc)
    (reads : DecodesTape plan term nodes) (read : plan.nodes[pc]? = some decoded) :
    InstructionWithin nodes pc decoded := by
  cases finite with
  | leaf stored terminal =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    rename_i code
    cases code <;> simp_all [InstructionWithin, LeafInstruction, decodeInstruction]
  | choice stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | both stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | hide stored prior inside =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    exact ⟨prior, inside⟩

/-- A successful activation only issues dependencies at strictly smaller
producer addresses. Primitive jobs and certified empty demands issue none. -/
def ActivationWithin (nodes : List Instruction) (pc : Nat) : activation.Activation → Prop
  | .Subscribe first none => Earlier nodes pc first.demand.instruction.val
  | .Subscribe first (some second) =>
    Earlier nodes pc first.demand.instruction.val ∧ Earlier nodes pc second.demand.instruction.val
  | .Join left right => Earlier nodes pc left.instruction.val ∧ Earlier nodes pc right.instruction.val
  | .Empty | .Unit | .Equation _ _ | .Domain _ => True

theorem activation_within {nodes : List Instruction} {pc : Usize} {term : Usize → Pat}
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {key : RuntimeDemand.Key}
    {event : activation.Activation} (finite : FiniteAt nodes pc.val)
    (reads : DecodesTape plan term nodes)
    (active : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event)) :
    ActivationWithin nodes pc.val event := by
  cases event with
  | Empty | Unit | Equation _ _ | Domain _ => trivial
  | Subscribe first other =>
    cases other with
    | none =>
      cases route : first.route with
      | Forward =>
        simp [RuntimeActivation.ActivationAt, route] at active
      | Transport left right =>
        simp only [RuntimeActivation.ActivationAt, route] at active
        exact (decoded_operands finite reads active.1).elim
      | Hide count =>
        simp only [RuntimeActivation.ActivationAt, route] at active
        exact decoded_operands finite reads active.1
    | some second => exact decoded_operands finite reads active.2.2.2.2
  | Join left right => exact decoded_operands finite reads active.1

open RwLogAnswers (ColumnsAt ColumnFunctional)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RwLogAnswers.ScopeAssembly (inputRow)
open Runtime.Term (Node)
open RuntimeRowArena (decode functional_columns)
open RuntimePublication (ObservesRows)

/-- The row's usual scoped meaning under a possibly larger interpretation
of the residual guards. -/
def rowAt (M : Interp) (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (external : Assignment) : Prop :=
  let decoded := inputRow row (decode arena names row.width.val)
  ∃ witness, ColumnsAt decoded.columns witness external ∧
    ∀ guard ∈ decoded.constraints, guard.bind witness ∈ M

theorem rowAt_sorts (sorts : Sorts) (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (external : Assignment) :
    rowAt sorts.interp arena names row external ↔ RuntimeSnapshot.meaning sorts arena names row external := by
  rfl

/-- Each native row with ordered columns has a ground witness in the
universal interpretation, even if its actual guard conjunction is empty. -/
theorem row_has_top_witness (arena : Slice Node) (names : Nat → Sym) (row : NativeAnswer)
    (ordered : row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∃ external, rowAt ⊤ arena names row external := by
  classical
  let decoded := inputRow row (decode arena names row.width.val)
  have functional : ColumnFunctional decoded.columns := functional_columns _ _ ordered
  let witness : Assignment := fun _ => .sym ""
  let external : Assignment := fun slot =>
    if found : ∃ column ∈ decoded.columns, column.1 = slot then
      (Classical.choose found).2.bind witness else .sym ""
  refine ⟨external, witness, ?_, fun _ _ => Set.mem_univ _⟩
  intro column present
  have found : ∃ candidate ∈ decoded.columns, candidate.1 = column.1 := ⟨column, present, rfl⟩
  obtain ⟨member, sameSlot⟩ := Classical.choose_spec found
  change column.2.bind witness = external column.1
  simp only [external, dite_eq_left found]
  rw [functional _ present _ member sameSlot.symm]

/-- A final reference round refutes any physical row in the upper table
whose publication is sound in the universal interpretation. -/
theorem reference_final_upper_empty
    (source : alloc.vec.Vec Instruction) (root : Usize) (roots : GraphSpanDriver.Roots)
    (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : SourceTape term raw source.val)
    (depth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true)
    {nodes : List Instruction} {index : Usize} {count : Nat}
    {before after : open_calls.CompletionLayers} {probe : open_calls.CompletionProbe}
    (ready : GraphCompletionLayers.RecordedLayer term ⊤
      (GraphCompletionLayers.describedLayers source.val order term raw depth) nodes index root count
      before after (.Ready probe))
    (plan : DecodedPlan) (reads : DecodesTape plan term nodes)
    (arena : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer)
    (ordered : ∀ row ∈ rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val))
    (sound : ∀ σ, ObservesRows (rowAt ⊤ arena names) rows σ →
      ∃ stage, plan.DerivesWithin ⊤ stage probe.with_call.val σ) : rows = [] := by
  obtain ⟨_, _, _, partition, _, _, address, exactAt⟩ := ready
  cases rows with
  | nil => rfl
  | cons row rest =>
    have member : row ∈ row :: rest := List.mem_cons_self
    obtain ⟨σ, witness⟩ := row_has_top_witness arena names row (ordered row member)
    obtain ⟨stage, derived⟩ := sound σ ⟨row, member, witness⟩
    rw [address] at derived
    have marked := (exactAt.withCall plan reads stage σ).mp derived
    exact ((GraphCompletionLayers.compiled_layer_final source root roots term raw P q compiled
      order sourceAt ⊤ depth final σ).1 marked).elim

end RwLogVerified.RuntimeLayerFinite
