import RwLogVerified.GraphLowering
import RwlogEngine.Entry

open Aeneas Aeneas.Std Result rwlog_native_graph
open rwlog_engine (returnedBind)

namespace RwLogVerified.NativeForward

abbrev RustResult := core.result.Result
abbrev Planned := RustResult activation.Prepared activation.ActivationError
abbrev Activated := RustResult activation.Activation activation.ActivationError

def address (demand : activation.Demand) (resolved : Option Usize) : Usize :=
  resolved.getD demand.instruction

/-- The precise routing recorded by a non-join activation of a tape instruction. -/
inductive RoutesAt (pc : Usize) (key : demand.GroundKey) :
    plan.Instruction → activation.Subscription → Option activation.Subscription → Prop where
  | choice (left right : Usize) (leftEarlier : left < pc) (rightEarlier : right < pc) :
      RoutesAt pc key (.Choice left right) ⟨⟨left, key⟩, .Forward⟩ (some ⟨⟨right, key⟩, .Forward⟩)
  | hidden (count body : Usize) (lower : body < pc) (translated : demand.GroundKey)
      (translation : demand.into_hidden_body key count = .ok (some translated)) :
      RoutesAt pc key (.Hide count body) ⟨⟨body, translated⟩, .Hide count⟩ none
  | call (target left right : Usize) (translated : demand.GroundKey)
      (translation : demand.into_call key left right = .ok translated) :
      RoutesAt pc key (.Call target left right) ⟨⟨target, translated⟩, .Transport left right⟩ none

private theorem activated_routes {nodes : Slice plan.Instruction} {constructorEmpty : Slice Bool}
    {mandatory : Slice (Option demand.GroundKey)} {slots : Slice demand.Slots} {pc : Usize}
    {key : demand.GroundKey} {first : activation.Subscription} {second : Option activation.Subscription}
    (returned : activation.activation_at nodes constructorEmpty mandatory slots pc key =
      .ok (.Ok (.Subscribe first second))) :
    ∃ raw, nodes.val[pc.val]? = some raw ∧ RoutesAt pc key raw first second := by
  unfold activation.activation_at at returned
  by_cases outside : pc ≥ nodes.len
  · simp [outside] at returned
  rw [ite_eq_right outside] at returned
  obtain ⟨refuted, _, rest⟩ := returnedBind returned
  cases refuted with
  | true => simp at rest
  | false =>
    simp only [Bool.false_eq_true, ite_false] at rest
    obtain ⟨eligible, _, selected⟩ := returnedBind rest
    cases eligible with
    | false => simp at selected
    | true =>
      simp only [ite_true] at selected
      obtain ⟨raw, read, routed⟩ := returnedBind selected
      have within : pc.val < nodes.val.length := by scalar_tac
      unfold activation.read_instruction at read
      have exactRead := Slice.index_usize_spec nodes pc within
      rw [read, WP.spec_ok] at exactRead
      have observed : nodes.val[pc.val]? = some raw := by
        rw [List.getElem?_eq_getElem within, exactRead]
      refine ⟨raw, observed, ?_⟩
      cases raw with
      | Empty | Unit | Equation | Domain => simp at routed
      | Call target left right =>
        obtain ⟨translated, exactKey, installed⟩ := returnedBind routed
        cases Result.ok_injective installed
        exact .call target left right translated exactKey
      | Choice left right =>
        by_cases hl : left ≥ pc
        · simp [hl] at routed
        by_cases hr : right ≥ pc
        · simp [hl, hr] at routed
        simp only [ite_eq_right hl, ite_eq_right hr] at routed
        cases Result.ok_injective routed
        exact .choice left right (by scalar_tac) (by scalar_tac)
      | Both left right =>
        by_cases hl : left ≥ pc
        · simp [hl] at routed
        by_cases hr : right ≥ pc
        · simp [hl, hr] at routed
        simp only [ite_eq_right hl, ite_eq_right hr] at routed
        obtain ⟨_, _, rest⟩ := returnedBind routed
        obtain ⟨_, _, rest⟩ := returnedBind rest
        obtain ⟨pair, _, final⟩ := returnedBind rest
        cases pair with
        | none => simp at final
        | some pair => cases pair; simp at final
      | Hide count body =>
        by_cases earlier : body ≥ pc
        · simp [earlier] at routed
        simp only [ite_eq_right earlier] at routed
        obtain ⟨translated, exactKey, installed⟩ := returnedBind routed
        cases translated with
        | none => simp at installed
        | some translated =>
          cases Result.ok_injective installed
          exact .hidden count body (by scalar_tac) translated exactKey

private theorem installed_event {actual event : activation.Activation}
    (returned : (Result.ok (.Ok (.Install actual)) : Result Planned) = .ok (.Ok (.Install event))) :
    actual = event := by
  exact activation.Prepared.Install.inj (core.result.Result.Ok.inj (Result.ok_injective returned))

/-- An installed event is precisely the event returned by the native planner at
its chosen address, also when invoked by a resumed activation. -/
theorem prepared_activated {input : plan.Plan} {demand : activation.Demand} {resolved : Option Usize}
    {event : activation.Activation}
    (returned : input.prepare_activation demand resolved = .ok (.Ok (.Install event))) :
    activation.activation_at input.nodes.deref input.constructor_empty.deref input.mandatory.deref
      input.slots.deref (address demand resolved) demand.key = .ok (.Ok event) := by
  unfold plan.Plan.prepare_activation activation.prepare at returned
  cases resolved with
  | some pc =>
    simp only [Std.bind_ok, core.option.Option.is_none] at returned
    obtain ⟨report, exactReport, trailer⟩ := returnedBind returned
    cases report with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at trailer
    | Ok actual =>
      have same : actual = event := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none] using trailer
      subst actual
      exact exactReport
  | none =>
    simp only [Std.bind_ok, core.option.Option.is_none] at returned
    obtain ⟨report, exactReport, trailer⟩ := returnedBind returned
    cases report with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at trailer
    | Ok actual =>
      cases actual with
      | Join left right =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at trailer
        obtain ⟨probe, _, remaining⟩ := returnedBind trailer
        cases probe with
        | none =>
          have same := installed_event remaining
          subst event
          exact exactReport
        | some probe => simp at remaining
      | Empty | Unit | Equation | Domain | Subscribe =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at trailer
        have same := installed_event trailer
        subst event
        exact exactReport

/-- Successful preparation of a forwarding operation identifies the exact tape
instruction and the native demand projections used to subscribe its producers. -/
theorem prepared_routes {input : plan.Plan} {demand : activation.Demand} {resolved : Option Usize}
    {first : activation.Subscription} {second : Option activation.Subscription}
    (returned : input.prepare_activation demand resolved = .ok (.Ok (.Install (.Subscribe first second)))) :
    ∃ raw, input.nodes.val[(address demand resolved).val]? = some raw ∧
      RoutesAt (address demand resolved) demand.key raw first second := by
  obtain ⟨raw, row, routes⟩ := activated_routes (prepared_activated returned)
  exact ⟨raw, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using row, routes⟩

open RwLog RwLog.Runtime

inductive DecodedRoutesAt (pc : Usize) (key : demand.GroundKey) :
    DecodedInstruction → activation.Subscription → Option activation.Subscription → Prop where
  | choice (left right : Usize) (leftEarlier : left < pc) (rightEarlier : right < pc) :
      DecodedRoutesAt pc key (.choice left.val right.val) ⟨⟨left, key⟩, .Forward⟩ (some ⟨⟨right, key⟩, .Forward⟩)
  | hidden (count body : Usize) (lower : body < pc) (translated : demand.GroundKey)
      (translation : demand.into_hidden_body key count = .ok (some translated)) :
      DecodedRoutesAt pc key (.hide count.val body.val) ⟨⟨body, translated⟩, .Hide count⟩ none
  | call (target left right : Usize) (translated : demand.GroundKey)
      (translation : demand.into_call key left right = .ok translated) :
      DecodedRoutesAt pc key (.call target.val left.val right.val) ⟨⟨target, translated⟩, .Transport left right⟩ none

theorem RoutesAt.decode {pc : Usize} {key : demand.GroundKey} {raw : plan.Instruction}
    {first : activation.Subscription} {second : Option activation.Subscription} (term : Usize → Pat)
    (route : RoutesAt pc key raw first second) :
    DecodedRoutesAt pc key (GraphLowering.decodeInstruction term raw) first second := by
  cases route with
  | choice left right hl hr => exact .choice left right hl hr
  | hidden count body lower translated same => exact .hidden count body lower translated same
  | call target left right translated same => exact .call target left right translated same

theorem prepared_decoded_routes {input : plan.Plan} {model : DecodedPlan} {term : Usize → Pat}
    {demand : activation.Demand} {resolved : Option Usize}
    {first : activation.Subscription} {second : Option activation.Subscription}
    (decoded : GraphLowering.DecodesTape model term input.nodes.val)
    (returned : input.prepare_activation demand resolved = .ok (.Ok (.Install (.Subscribe first second)))) :
    ∃ instruction, model.nodes[(address demand resolved).val]? = some instruction ∧
      DecodedRoutesAt (address demand resolved) demand.key instruction first second := by
  obtain ⟨raw, found, routing⟩ := prepared_routes returned
  exact ⟨_, decoded _ _ found, routing.decode term⟩

end RwLogVerified.NativeForward
