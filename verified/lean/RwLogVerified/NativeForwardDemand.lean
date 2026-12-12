import RwLogVerified.NativeForwardPlan
import RwLogVerified.RuntimeDemandDecoding

open Aeneas Aeneas.Std Result RwLog RwLog.Runtime rwlog_native_graph
open DemandSemantics GroundSummary

namespace RwLogVerified.NativeForward

/-- The canonical tape uses the same directly extracted key-shift operation as
its semantic demand refinement. Check the equality on their actual bodies. -/
private theorem hidden_native_equation (key : demand.GroundKey) (count : Usize) :
    demand.into_hidden_body key count = rwlog_graph.demand.into_hidden_body key count := rfl

private theorem call_native_equation (key : demand.GroundKey) (left right : Usize) :
    demand.into_call key left right = rwlog_graph.demand.into_call key left right := rfl

/-- Each decoded operator carries precisely its own scoping law for the demand
that the actual Rust activation sends to a producer. -/
theorem DecodedRoutesAt.bindings {pc : Usize} {key : demand.GroundKey} {instruction : DecodedInstruction}
    {first : activation.Subscription} {second : Option activation.Subscription}
    (routes : DecodedRoutesAt pc key instruction first second) (identify : Usize → GTerm)
    (normal : RuntimeDemand.Normal key) :
    RuntimeDemand.Normal first.demand.key ∧
      match instruction with
      | .choice _ _ => first.demand.key = key ∧ second.map (fun edge => edge.demand.key) = some key
      | .hide count _ => Shifted count (RuntimeDemand.decodeBindings identify key)
          (RuntimeDemand.decodeBindings identify first.demand.key)
      | .call _ left right => ProjectsCall (RuntimeDemand.decodeBindings identify key)
          (RuntimeDemand.decodeBindings identify first.demand.key) left right
      | _ => False := by
  cases routes with
  | choice => exact ⟨normal, rfl, rfl⟩
  | hidden count body lower translated exactKey =>
    have valid := RuntimeDemand.into_hidden_body_decoded_spec identify key count normal
    rw [← hidden_native_equation, exactKey, WP.spec_ok] at valid
    exact valid
  | call target left right translated exactKey =>
    have valid := RuntimeDemand.into_call_decoded_spec identify key left right normal
    rw [← call_native_equation, exactKey, WP.spec_ok] at valid
    exact valid

end RwLogVerified.NativeForward
