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

structure Effects (S Reader : Type) where
  unit : S → Usize → Key → S → Prop
  equation : S → Usize → Usize → Usize → S → Prop
  domain : S → Usize → Usize → S → Prop
  subscribe : S → Usize → activation.Subscription → Reader → S → Prop
  joinInput : S → Usize → activation.Demand → Bool → Reader → S → Prop

def WhenOk {Value Error : Type} (result : core.result.Result Value Error) (post : Value → Prop) : Prop :=
  match result with
  | .Ok value => post value
  | .Err _ => True

structure SinkAt {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) : Prop where
  unit : ∀ before target key, native.unit before target key ⦃ (outcome, after) =>
    WhenOk outcome fun _ => effects.unit before target key after ⦄
  equation : ∀ before target left right, native.equation before target left right ⦃ (outcome, after) =>
    WhenOk outcome fun _ => effects.equation before target left right after ⦄
  domain : ∀ before target term, native.domain before target term ⦃ (outcome, after) =>
    WhenOk outcome fun _ => effects.domain before target term after ⦄
  subscribe : ∀ before target edge, native.subscribe before target edge ⦃ (outcome, after) =>
    WhenOk outcome fun reader => effects.subscribe before target edge reader after ⦄
  joinInput : ∀ before target source left, native.join_input before target source left ⦃ (outcome, after) =>
    WhenOk outcome fun reader => effects.joinInput before target source left reader after ⦄

def InstalledAt {S Reader : Type} (effects : Effects S Reader) (before : S) (target : Usize)
    (key : Key) (event : activation.Activation) (issued : activation.Installed Reader) (after : S) : Prop :=
  match event, issued with
  | .Empty, .Independent => after = before
  | .Unit, .Independent => effects.unit before target key after
  | .Equation left right, .Independent => effects.equation before target left right after
  | .Domain term, .Independent => effects.domain before target term after
  | .Subscribe first none, .Forward reader none => effects.subscribe before target first reader after
  | .Subscribe first (some second), .Forward left (some right) =>
    ∃ between, effects.subscribe before target first left between ∧ effects.subscribe between target second right after
  | .Join left right, .Join lhs rhs =>
    ∃ between, effects.joinInput before target left true lhs between ∧ effects.joinInput between target right false rhs after
  | _, _ => False

/-- Successful native installation starts exactly the selected primitive
or registers the advertised readers in order. An empty activation has
no effect on the sink. -/
theorem install_spec {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (laws : SinkAt native effects) (before : S) (target : Usize)
    (key : Key) (event : activation.Activation) :
    activation.install native before target key event ⦃ (outcome, after) =>
      WhenOk outcome fun issued => InstalledAt effects before target key event issued after ⦄ := by
  unfold activation.install
  cases event with
  | Empty => exact (WP.spec_ok _).mpr rfl
  | Unit =>
    step with laws.unit before target key as ⟨outcome, after, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Equation left right =>
    step with laws.equation before target left right as ⟨outcome, after, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Domain term =>
    step with laws.domain before target term as ⟨outcome, after, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Subscribe first second =>
    step with laws.subscribe before target first as ⟨outcome, between, installedFirst⟩
    cases outcome with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
    | Ok left =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases second with
      | none => exact (WP.spec_ok _).mpr installedFirst
      | some dependency =>
        step with laws.subscribe between target dependency as ⟨secondResult, after, installedSecond⟩
        cases secondResult with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
        | Ok right =>
          simp [WhenOk, InstalledAt, WP.spec_ok]
          exact ⟨between, installedFirst, installedSecond⟩
  | Join left right =>
    step with laws.joinInput before target left true as ⟨outcome, between, installedLeft⟩
    cases outcome with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
    | Ok lhs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with laws.joinInput between target right false as ⟨secondResult, after, installedRight⟩
      cases secondResult with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
      | Ok rhs =>
        simp [WhenOk, InstalledAt, WP.spec_ok]
        exact ⟨between, installedLeft, installedRight⟩

/-- Connect the two actual steps of a successful graph activation. The
installed readers refer to the exact scoped source demands certified by
the checked compiler and routing proofs. -/
theorem checked_install_spec {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (laws : SinkAt native effects) (before : S) (target : Usize)
    (plan : DecodedPlan) (M : Interp) (pattern : Nat → Pat)
    (identify : Usize → GTerm) (valid : Usize → Prop) (terms : Slice RawNode)
    (nodes : Slice rwlog_graph.plan.Instruction) (empty : Slice Bool) (mandatory : Slice (Option Key))
    (slots : Slice demand.Slots) (pc : Usize) (key : Key)
    (inside : pc.val < nodes.val.length) (tape : SourceTape plan pattern terms nodes)
    (normal : Normal key) (ground : Grounds valid key)
    (knowledge : FullReadout (KeyCertified plan identify valid) nodes mandatory.val)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (label : Usize → Shape) (known : Usize → Prop)
    (bounds : EmptyFlagsAt (CertifiedBound plan label known) nodes empty.val) :
    (do
      let resolved ← activation.activation_at nodes empty mandatory slots pc key
      match resolved with
      | .Err _ => ok none
      | .Ok event =>
        let receipt ← activation.install native before target key event
        ok (some receipt)) ⦃ out =>
      match out with
      | some (.Ok issued, after) =>
        ∃ event, ActivationAt plan M pattern identify valid pc key (.Ok event) ∧
          InstalledAt effects before target key event issued after
      | _ => True ⦄ := by
  step with activation_at_spec plan M pattern identify valid terms nodes empty mandatory slots pc key
    inside tape normal ground knowledge canonical label known bounds as ⟨resolved, justified⟩
  cases resolved with
  | Err => exact (WP.spec_ok _).mpr trivial
  | Ok event =>
    refine WP.spec_bind (install_spec native effects laws before target key event) ?_
    rintro ⟨outcome, after⟩ receipt
    cases outcome with
    | Err => exact (WP.spec_ok _).mpr trivial
    | Ok installed => exact (WP.spec_ok _).mpr ⟨event, justified, receipt⟩

end RwLogVerified.RuntimeActivation
