import RwLogVerified.RuntimeRoutes
import RwLogVerified.GraphLowering
import RwLogVerified.NativeGroundKey
import RwLogVerified.NativeForwardPlan

open Aeneas Aeneas.Std Result RwLog RwLog.Runtime rwlog_native_graph

namespace RwLogVerified.NativeBoth

open RuntimeDemand (Normal)
open RuntimeMetadata (FullReadout Grounds KeyCertified)
open RuntimeRoutes (PairAt)
open rwlog_engine (returnedBind)

private def summarySlots : demand.Slots → rwlog_graph.demand.Slots
  | .Unknown => .Unknown
  | .Known slots count => .Known slots count

private theorem keep_fact_eq (slots : demand.Slots) (cell : Option (Usize × Usize)) :
    demand.keep_fact slots cell = rwlog_graph.demand.keep_fact (summarySlots slots) cell := by
  cases slots <;> cases cell <;> rfl

private theorem filter_facts_eq (slots : demand.Slots) (key : demand.GroundKey) :
    demand.Slots.filter_facts slots key = rwlog_graph.demand.Slots.filter_facts (summarySlots slots) key := by
  unfold demand.Slots.filter_facts rwlog_graph.demand.Slots.filter_facts
  rw [keep_fact_eq, keep_fact_eq]
  rfl

private theorem narrow_input_eq (key : demand.GroundKey) (summary : Option demand.GroundKey)
    (slots : Option demand.Slots) :
    plan.narrow_input key summary slots = rwlog_graph.plan.narrow_input key summary (slots.map summarySlots) := by
  cases summary with
  | none => rfl
  | some facts =>
    cases slots with
    | none => rfl
    | some slots =>
      show Std.bind (demand.Slots.filter_facts slots facts) (demand.narrow key) =
        Std.bind (rwlog_graph.demand.Slots.filter_facts (summarySlots slots) facts) (rwlog_graph.demand.narrow key)
      rw [filter_facts_eq]
      rfl

private theorem narrow_pair_eq (key : demand.GroundKey) (left right : Option demand.GroundKey)
    (leftSlots rightSlots : Option demand.Slots) :
    plan.narrow_pair key left right leftSlots rightSlots =
      rwlog_graph.plan.narrow_pair key left right (leftSlots.map summarySlots) (rightSlots.map summarySlots) := by
  unfold plan.narrow_pair rwlog_graph.plan.narrow_pair
  rw [narrow_input_eq, narrow_input_eq]
  rfl

private theorem pair_from_eq (count : Usize) (facts : Slice (Option demand.GroundKey))
    (key : demand.GroundKey) (left right : Usize) (leftSlots rightSlots : Option demand.Slots) :
    plan.pair_from count facts key left right leftSlots rightSlots =
      rwlog_graph.plan.pair_from count facts key left right (leftSlots.map summarySlots) (rightSlots.map summarySlots) := by
  unfold plan.pair_from rwlog_graph.plan.pair_from
  simp only [plan.read_mandatory, rwlog_graph.plan.read_mandatory, demand.GroundKey.EMPTY,
    rwlog_graph.demand.GroundKey.EMPTY, narrow_pair_eq]
  rfl

abbrev pcOf (incoming : activation.Demand) (resolved : Option Usize) : Usize := resolved.getD incoming.instruction

/-- The actual join activation reads two earlier instructions and computes
    both child demands using the two recorded mandatory summaries. -/
structure Selected (input : plan.Plan) (incoming : activation.Demand) (resolved : Option Usize)
    (left right : activation.Demand) : Prop where
  both : input.nodes.val[(pcOf incoming resolved).val]? = some (.Both left.instruction right.instruction)
  leftEarlier : left.instruction < pcOf incoming resolved
  rightEarlier : right.instruction < pcOf incoming resolved
  routed : ∃ leftSlots rightSlots,
    activation.read_slots input.slots.deref left.instruction = .ok leftSlots ∧
    activation.read_slots input.slots.deref right.instruction = .ok rightSlots ∧
    plan.pair_from input.nodes.deref.len input.mandatory.deref incoming.key left.instruction right.instruction
      leftSlots rightSlots = .ok (some (left.key, right.key))

/-- The selected join records the actual slot lookups and narrowing operation. -/
theorem activated_join {input : plan.Plan} {incoming : activation.Demand} {resolved : Option Usize}
    {left right : activation.Demand}
    (returned : activation.activation_at input.nodes.deref input.constructor_empty.deref input.mandatory.deref
      input.slots.deref (pcOf incoming resolved) incoming.key = .ok (.Ok (.Join left right))) :
    Selected input incoming resolved left right := by
  unfold activation.activation_at at returned
  by_cases outside : pcOf incoming resolved ≥ input.nodes.deref.len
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
      have within : (pcOf incoming resolved).val < input.nodes.deref.val.length := by scalar_tac
      unfold activation.read_instruction at read
      have checked := Slice.index_usize_spec input.nodes.deref (pcOf incoming resolved) within
      rw [read, WP.spec_ok] at checked
      have observed : input.nodes.deref.val[(pcOf incoming resolved).val]? = some raw := by
        rw [List.getElem?_eq_getElem within, checked]
      cases raw with
      | Empty | Unit | Equation | Domain => simp at routed
      | Call target l r =>
        obtain ⟨_, _, final⟩ := returnedBind routed
        simp at final
      | Choice l r =>
        by_cases hl : l ≥ pcOf incoming resolved
        · simp [hl] at routed
        by_cases hr : r ≥ pcOf incoming resolved
        · simp [hl, hr] at routed
        simp [hl, hr] at routed
      | Hide count body =>
        by_cases later : body ≥ pcOf incoming resolved
        · simp [later] at routed
        simp only [ite_eq_right later] at routed
        obtain ⟨projected, _, final⟩ := returnedBind routed
        cases projected <;> simp at final
      | Both l r =>
        by_cases leftEarlier : l ≥ pcOf incoming resolved
        · simp [leftEarlier] at routed
        by_cases rightEarlier : r ≥ pcOf incoming resolved
        · simp [leftEarlier, rightEarlier] at routed
        simp only [ite_eq_right leftEarlier, ite_eq_right rightEarlier] at routed
        obtain ⟨leftSlots, first, rest⟩ := returnedBind routed
        obtain ⟨rightSlots, second, rest⟩ := returnedBind rest
        obtain ⟨keys, pair, final⟩ := returnedBind rest
        cases keys with
        | none => simp at final
        | some keys =>
          obtain ⟨leftKey, rightKey⟩ := keys
          obtain ⟨sameLeft, sameRight⟩ := activation.Activation.Join.inj
            (core.result.Result.Ok.inj (Result.ok_injective final))
          subst left right
          refine ⟨?_, by scalar_tac, by scalar_tac, leftSlots, rightSlots, first, second, pair⟩
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using observed

/-- Successful Plan preparation gives the actual routed join, including
    after a completion probe has supplied a replacement instruction. -/
theorem prepared_join {input : plan.Plan} {incoming : activation.Demand} {resolved : Option Usize}
    {left right : activation.Demand}
    (returned : input.prepare_activation incoming resolved = .ok (.Ok (.Install (.Join left right)))) :
    Selected input incoming resolved left right :=
  activated_join (NativeForward.prepared_activated returned)

/-- The retained native routes are exactly the keyed conjunction. The
    additional facts used to narrow a child are justified by the other child. -/
theorem Selected.routes {input : plan.Plan} {incoming : activation.Demand} {resolved : Option Usize}
    {left right : activation.Demand} (selected : Selected input incoming resolved left right)
    {decoded : DecodedPlan} {M : Interp} {term : Usize → Pat} {identify : Usize → GTerm} {valid : Usize → Prop}
    (tape : GraphLowering.DecodesTape decoded term input.nodes.val)
    (summaries : FullReadout (KeyCertified decoded identify valid) input.nodes.deref input.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields incoming.key))
    (ground : Grounds valid (NativeGroundKey.keyFields incoming.key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b) :
    PairAt decoded M identify valid (pcOf incoming resolved).val left.instruction.val right.instruction.val
      incoming.key (some (left.key, right.key)) := by
  obtain ⟨leftSlots, rightSlots, _, _, routed⟩ := selected.routed
  have both := tape _ _ selected.both
  have read : decoded.nodes[(pcOf incoming resolved).val]? =
      some (.both left.instruction.val right.instruction.val) := both
  have inside : (pcOf incoming resolved).val < input.nodes.deref.val.length := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using (List.getElem?_eq_some_iff.mp selected.both).1
  have leftInside : left.instruction.val < input.nodes.deref.val.length := by
    have earlier := selected.leftEarlier
    scalar_tac
  have rightInside : right.instruction.val < input.nodes.deref.val.length := by
    have earlier := selected.rightEarlier
    scalar_tac
  have check := RuntimeRoutes.pair_from_spec decoded M identify valid input.nodes.deref input.mandatory.deref
    input.nodes.deref.len left.instruction right.instruction (pcOf incoming resolved).val incoming.key
    (leftSlots.map summarySlots) (rightSlots.map summarySlots) (Slice.len_val _) leftInside rightInside
    read normal ground (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using summaries) canonical
  rw [pair_from_eq] at routed
  rw [routed, WP.spec_ok] at check
  exact check

end RwLogVerified.NativeBoth
