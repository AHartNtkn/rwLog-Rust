import RwLogVerified.GraphCompletionLayers

namespace RwLogVerified.GraphCompletionStart

open Aeneas Aeneas.Std
open RwLog RwLog.Optimized RwLog.Runtime
open rwlog_graph GraphOpenCalls GraphCompletionLayers

/-- The derived Rust default starts before the first instruction of the
first unfold layer. Startup can already have appended static cuts. -/
theorem default_described_spec (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) (tape : List Instruction)
    (kept : original <+: tape) (empty : original[open_calls.EMPTY.val]? = some .Empty) :
    open_calls.CompletionLayers.Insts.CoreDefaultDefault.default ⦃ cursor =>
      ∀ M, DescribedStateAt original order term raw M 0 tape cursor ⦄ := by
  have nonempty : 0 < original.length := by
    have inside := (List.getElem?_eq_some_iff.mp empty).1
    omega
  simp only [open_calls.CompletionLayers.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    Std.bind_ok, WP.spec_ok]
  intro M
  refine ⟨kept, nonempty, by simp, by simp, ?_, rfl, ?_, ?_, (empty_at empty).extend kept, ?_⟩
  · simp [FlagsAt, alloc.vec.Vec.new]
  · simp [KnownSplits, alloc.vec.Vec.new]
  · simp [KnownSplits, alloc.vec.Vec.new]
  · simp

end RwLogVerified.GraphCompletionStart
