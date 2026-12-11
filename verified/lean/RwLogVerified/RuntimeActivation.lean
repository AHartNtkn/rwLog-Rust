import RwLogVerified.RuntimeConstructorIndex
import RwLogVerified.RuntimeRoutes

namespace RwLogVerified.RuntimeActivation

open Aeneas Aeneas.Std Result rwlog_graph RwLog
open RwLog.Runtime DemandSemantics ScopedEngineCorrect ConstructorSummary
open RuntimeDemand RuntimeRoutes RuntimeConstructors
open RuntimeMetadata (RawNode SourceTape Grounds FullReadout KeyCertified)

def ActivationAt (plan : DecodedPlan) (M : Interp) (pattern : Nat → Pat)
    (identify : Usize → GTerm) (valid : Usize → Prop) (pc : Usize) (key : Key) :
    core.result.Result activation.Activation activation.ActivationError → Prop
  | .Err .InvalidPlan => False
  | .Err .Capacity => ∃ body count slot term,
      plan.nodes[pc.val]? = some (.hide count body) ∧
      (slot, term) ∈ decodeBindings identify key ∧ Usize.max < slot + count
  | .Ok .Empty => EmptyDemand plan M ⟨pc.val, decodeBindings identify key⟩
  | .Ok .Unit => plan.nodes[pc.val]? = some .unit
  | .Ok (.Equation left right) => plan.nodes[pc.val]? = some (.equation (pattern left.val) (pattern right.val))
  | .Ok (.Domain term) => plan.nodes[pc.val]? = some (.domain (pattern term.val))
  | .Ok (.Subscribe first none) =>
    match first.route with
    | .Forward => False
    | .Transport left right =>
      plan.nodes[pc.val]? = some (.call first.demand.instruction.val left.val right.val) ∧
      Normal first.demand.key ∧ ProjectsCall (decodeBindings identify key)
        (decodeBindings identify first.demand.key) left.val right.val
    | .Hide count =>
      plan.nodes[pc.val]? = some (.hide count.val first.demand.instruction.val) ∧
      Normal first.demand.key ∧ Shifted count.val (decodeBindings identify key)
        (decodeBindings identify first.demand.key)
  | .Ok (.Subscribe first (some second)) =>
    first.route = .Forward ∧ second.route = .Forward ∧ first.demand.key = key ∧ second.demand.key = key ∧
      plan.nodes[pc.val]? = some (.choice first.demand.instruction.val second.demand.instruction.val)
  | .Ok (.Join left right) =>
    plan.nodes[pc.val]? = some (.both left.instruction.val right.instruction.val) ∧
    PairAt plan M identify valid pc.val left.instruction.val right.instruction.val key
      (some (left.key, right.key))

private theorem instruction_spec (nodes : Slice plan.Instruction) (pc : Usize) (inside : pc.val < nodes.val.length) :
    activation.read_instruction nodes pc ⦃ code => nodes.val[pc.val]? = some code ⦄ := by
  unfold activation.read_instruction
  apply WP.spec_mono (Slice.index_usize_spec nodes pc inside)
  intro code read
  exact List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩

private theorem slots_spec (slots : Slice demand.Slots) (pc : Usize) :
    activation.read_slots slots pc ⦃ result => slots.val[pc.val]? = result ⦄ := by
  unfold activation.read_slots
  dsimp only
  split
  · have inside : pc.val < slots.val.length := by scalar_tac
    step with Slice.index_usize_spec slots pc inside as ⟨selected, read⟩
    exact List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩
  · simp only [WP.spec_ok]
    exact List.getElem?_eq_none_iff.mpr (by scalar_tac)

/-- The instruction dispatch used by the live engine either proves its
demand empty, starts the corresponding primitive, or issues exact routes
to the keyed producer tables. Shift overflow stays a capacity error. -/
theorem activation_at_spec (plan : DecodedPlan) (M : Interp) (pattern : Nat → Pat)
    (identify : Usize → GTerm) (valid : Usize → Prop) (terms : Slice RawNode)
    (nodes : Slice rwlog_graph.plan.Instruction) (empty : Slice Bool) (mandatory : Slice (Option Key))
    (slots : Slice demand.Slots) (pc : Usize) (key : Key)
    (inside : pc.val < nodes.val.length) (tape : SourceTape plan pattern terms nodes)
    (normal : Normal key) (ground : Grounds valid key)
    (knowledge : FullReadout (KeyCertified plan identify valid) nodes mandatory.val)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (label : Usize → Shape) (known : Usize → Prop)
    (bounds : EmptyFlagsAt (CertifiedBound plan label known) nodes empty.val) :
    activation.activation_at nodes empty mandatory slots pc key ⦃ result =>
      ActivationAt plan M pattern identify valid pc key result ⦄ := by
  unfold activation.activation_at
  dsimp only
  have present : ¬ pc ≥ Slice.len nodes := by scalar_tac
  simp only [ite_eq_right present]
  refine WP.spec_bind (refutes_empty_demand plan M label known nodes (Slice.len nodes) pc empty
    (decodeBindings identify key) bounds) ?_
  intro conflict excluded
  split
  · exact (WP.spec_ok _).mpr (excluded (by assumption))
  · refine WP.spec_bind (activation_from_spec plan M identify valid nodes mandatory (Slice.len nodes)
      pc key (Slice.len_val nodes) inside normal ground knowledge canonical) ?_
    intro permitted ifDenied
    split
    · refine WP.spec_bind (instruction_spec nodes pc inside) ?_
      intro code read
      have decoded := tape.instruction _ _ read
      have access := tape.bounds _ _ read
      cases code with
      | Empty =>
        exact (WP.spec_ok _).mpr (SpecializedRoutes.empty_of_mandatory_none (.empty decoded))
      | Unit => exact (WP.spec_ok _).mpr decoded
      | Equation _ _ => exact (WP.spec_ok _).mpr decoded
      | Domain _ => exact (WP.spec_ok _).mpr decoded
      | Call target left right =>
        step with into_call_decoded_spec identify key left right normal as ⟨bodyKey, normalized, route⟩
        exact ⟨decoded, normalized, route⟩
      | Choice left right =>
        have firstEarlier : ¬ left ≥ pc := by scalar_tac
        have secondEarlier : ¬ right ≥ pc := by scalar_tac
        simp only [ite_eq_right firstEarlier, ite_eq_right secondEarlier]
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, decoded⟩
      | Both left right =>
        have firstEarlier : ¬ left ≥ pc := by scalar_tac
        have secondEarlier : ¬ right ≥ pc := by scalar_tac
        have leftPresent : left.val < nodes.val.length := by omega
        have rightPresent : right.val < nodes.val.length := by omega
        simp only [ite_eq_right firstEarlier, ite_eq_right secondEarlier]
        step with slots_spec slots left as ⟨leftSlots, _⟩
        step with slots_spec slots right as ⟨rightSlots, _⟩
        refine WP.spec_bind (pair_from_spec plan M identify valid nodes mandatory (Slice.len nodes)
          left right pc.val key leftSlots rightSlots (Slice.len_val nodes) leftPresent rightPresent
          decoded normal ground knowledge canonical) ?_
        intro routes selected
        cases routes with
        | none => exact (WP.spec_ok _).mpr selected
        | some pair =>
          rcases pair with ⟨leftKey, rightKey⟩
          exact (WP.spec_ok _).mpr ⟨decoded, selected⟩
      | Hide count body =>
        have bodyEarlier : ¬ body ≥ pc := by scalar_tac
        simp only [ite_eq_right bodyEarlier]
        refine WP.spec_bind (into_hidden_body_decoded_spec identify key count normal) ?_
        intro routed returned
        cases routed with
        | none =>
          obtain ⟨slot, term, held, exhausted⟩ := returned
          exact (WP.spec_ok _).mpr ⟨body.val, count.val, slot, term, decoded, held, exhausted⟩
        | some bodyKey =>
          exact (WP.spec_ok _).mpr ⟨decoded, returned.1, returned.2⟩
    · have denied : permitted = false := Bool.eq_false_of_not_eq_true (by assumption)
      exact (WP.spec_ok _).mpr (ifDenied denied)

end RwLogVerified.RuntimeActivation
