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
      Normal first.demand.key ∧ Grounds valid first.demand.key ∧ ProjectsCall (decodeBindings identify key)
        (decodeBindings identify first.demand.key) left.val right.val
    | .Hide count =>
      plan.nodes[pc.val]? = some (.hide count.val first.demand.instruction.val) ∧
      Normal first.demand.key ∧ Grounds valid first.demand.key ∧ Shifted count.val (decodeBindings identify key)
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
        step with call_route_spec identify valid key left right normal ground as ⟨bodyKey, normalized, grounded, route⟩
        exact ⟨decoded, normalized, grounded, route⟩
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
        refine WP.spec_bind (hide_route_spec identify valid key count normal ground) ?_
        intro routed returned
        cases routed with
        | none =>
          obtain ⟨slot, term, held, exhausted⟩ := returned
          have decodedHeld : (slot.val, identify term) ∈ decodeBindings identify key :=
            List.mem_map.mpr ⟨(slot, term), held, rfl⟩
          exact (WP.spec_ok _).mpr ⟨body.val, count.val, slot.val, identify term, decoded, decodedHeld, exhausted⟩
        | some bodyKey => exact (WP.spec_ok _).mpr ⟨decoded, returned⟩
    · have denied : permitted = false := Bool.eq_false_of_not_eq_true (by assumption)
      exact (WP.spec_ok _).mpr (ifDenied denied)

private theorem read_probe_spec (probes : Slice (Option open_calls.CompletionProbe)) (pc : Usize) :
    activation.read_probe probes pc ⦃ probe => probe = probes.val[pc.val]?.join ⦄ := by
  unfold activation.read_probe
  dsimp only
  split
  · have inside : pc.val < probes.val.length := by scalar_tac
    step with Slice.index_usize_spec probes pc inside as ⟨selected, read⟩
    rw [List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩]
    rfl
  · have outside : probes.val[pc.val]? = none := List.getElem?_eq_none_iff.mpr (by scalar_tac)
    simp [WP.spec_ok, outside]

/-- The selected instruction uses the stored key. Only a fresh join may
use the optional probe at the original instruction. -/
def PreparedAt (plan : DecodedPlan) (M : Interp) (pattern : Nat → Pat)
    (identify : Usize → GTerm) (valid : Usize → Prop) (demand : activation.Demand)
    (resolved : Option Usize) (probe : Option open_calls.CompletionProbe) :
    core.result.Result activation.Prepared activation.ActivationError → Prop
  | .Err error =>
    ActivationAt plan M pattern identify valid (resolved.getD demand.instruction) demand.key (.Err error)
  | .Ok (.Install event) =>
    ActivationAt plan M pattern identify valid (resolved.getD demand.instruction) demand.key (.Ok event) ∧
      (∀ left right, event = .Join left right → resolved = none → probe = none)
  | .Ok (.Probe selected) =>
    resolved = none ∧ probe = some selected ∧ ∃ left right,
      ActivationAt plan M pattern identify valid demand.instruction demand.key (.Ok (.Join left right))

theorem prepare_spec (plan : DecodedPlan) (M : Interp) (pattern : Nat → Pat)
    (identify : Usize → GTerm) (valid : Usize → Prop) (terms : Slice RawNode)
    (nodes : Slice rwlog_graph.plan.Instruction) (empty : Slice Bool) (mandatory : Slice (Option Key))
    (slots : Slice demand.Slots) (probes : Slice (Option open_calls.CompletionProbe))
    (demand : activation.Demand) (resolved : Option Usize)
    (inside : (resolved.getD demand.instruction).val < nodes.val.length)
    (tape : SourceTape plan pattern terms nodes) (normal : Normal demand.key) (ground : Grounds valid demand.key)
    (knowledge : FullReadout (KeyCertified plan identify valid) nodes mandatory.val)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (label : Usize → Shape) (known : Usize → Prop)
    (bounds : EmptyFlagsAt (CertifiedBound plan label known) nodes empty.val) :
    activation.prepare nodes empty mandatory slots probes demand resolved ⦃ result =>
      PreparedAt plan M pattern identify valid demand resolved probes.val[demand.instruction.val]?.join result ⦄ := by
  unfold activation.prepare
  cases resolved with
  | none =>
    simp only [Option.getD_none] at inside
    simp only [bind_ok]
    refine WP.spec_bind (activation_at_spec plan M pattern identify valid terms nodes empty mandatory slots
      demand.instruction demand.key inside tape normal ground knowledge canonical label known bounds) ?_
    intro result justified
    cases result with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        WP.spec_ok, PreparedAt] using justified
    | Ok event =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.option.Option.is_none]
      cases event with
      | Join left right =>
        simp only [bind_ok, ite_true]
        refine WP.spec_bind (read_probe_spec probes demand.instruction) ?_
        rintro (_ | found) exactProbe
        · exact (WP.spec_ok _).mpr ⟨justified, fun _ _ _ _ => exactProbe.symm⟩
        · exact (WP.spec_ok _).mpr ⟨rfl, exactProbe.symm, left, right, justified⟩
      | Empty | Unit | Equation _ _ | Domain _ | Subscribe _ _ =>
        simpa [bind_ok, WP.spec_ok, PreparedAt] using justified
  | some instruction =>
    simp only [Option.getD_some] at inside
    simp only [bind_ok]
    refine WP.spec_bind (activation_at_spec plan M pattern identify valid terms nodes empty mandatory slots
      instruction demand.key inside tape normal ground knowledge canonical label known bounds) ?_
    intro result justified
    cases result with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        WP.spec_ok, PreparedAt] using justified
    | Ok event =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.option.Option.is_none,
        WP.spec_ok, PreparedAt] using justified

/-- Physical arrays and their certified contents immediately before the
host calls graph preparation. -/
structure PrepareReadout (plan : DecodedPlan) (identify : Usize → GTerm) where
  pattern : Nat → Pat
  valid : Usize → Prop
  terms : Slice RawNode
  nodes : Slice rwlog_graph.plan.Instruction
  empty : Slice Bool
  mandatory : Slice (Option Key)
  slots : Slice demand.Slots
  probes : Slice (Option open_calls.CompletionProbe)
  label : Usize → Shape
  known : Usize → Prop
  tape : SourceTape plan pattern terms nodes
  knowledge : FullReadout (KeyCertified plan identify valid) nodes mandatory.val
  canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b
  bounds : EmptyFlagsAt (CertifiedBound plan label known) nodes empty.val

/-- Recover the selected instruction or route from the actual successful
graph preparation call. -/
theorem PrepareReadout.selected {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    (readout : PrepareReadout plan identify) {demand : activation.Demand} {resolved : Option Usize}
    (inside : (resolved.getD demand.instruction).val < readout.nodes.val.length)
    (normal : Normal demand.key) (ground : Grounds readout.valid demand.key)
    {prepared : activation.Prepared}
    (ran : activation.prepare readout.nodes readout.empty readout.mandatory readout.slots readout.probes
      demand resolved = .ok (.Ok prepared)) :
    PreparedAt plan M readout.pattern identify readout.valid demand resolved
      readout.probes.val[demand.instruction.val]?.join (.Ok prepared) := by
  have checked := prepare_spec plan M readout.pattern identify readout.valid readout.terms
    readout.nodes readout.empty readout.mandatory readout.slots readout.probes demand resolved
    inside readout.tape normal ground readout.knowledge readout.canonical readout.label readout.known readout.bounds
  rw [ran, WP.spec_ok] at checked
  exact checked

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

structure FramedSinkAt {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (frame : S → S → Prop) : Prop where
  unit : ∀ before target key, native.unit before target key ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.unit before target key after) ⦄
  equation : ∀ before target left right, native.equation before target left right ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.equation before target left right after) ⦄
  domain : ∀ before target term, native.domain before target term ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.domain before target term after) ⦄
  subscribe : ∀ before target edge, native.subscribe before target edge ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun reader => effects.subscribe before target edge reader after) ⦄
  joinInput : ∀ before target source left, native.join_input before target source left ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun reader => effects.joinInput before target source left reader after) ⦄

def Subscribes (event : activation.Activation) (edge : activation.Subscription) : Prop :=
  match event with
  | .Subscribe first second => edge = first ∨ second = some edge
  | _ => False

-- Only registration can invoke another callback from an intermediate state.
structure FramedSinkFor {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (frame : S → S → Prop) (before : S) (target : Usize)
    (key : Key) (event : activation.Activation) : Prop where
  unit : event = .Unit → native.unit before target key ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.unit before target key after) ⦄
  equation : ∀ left right, event = .Equation left right → native.equation before target left right ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.equation before target left right after) ⦄
  domain : ∀ term, event = .Domain term → native.domain before target term ⦃ (outcome, after) =>
    frame before after ∧ WhenOk outcome (fun _ => effects.domain before target term after) ⦄
  subscribe : ∀ state edge, Subscribes event edge → native.subscribe state target edge ⦃ (outcome, after) =>
    frame state after ∧ WhenOk outcome (fun reader => effects.subscribe state target edge reader after) ⦄
  joinInput : ∀ state source left, native.join_input state target source left ⦃ (outcome, after) =>
    frame state after ∧ WhenOk outcome (fun reader => effects.joinInput state target source left reader after) ⦄

/-- An installation that stops after an error still preserves the effects
already made by the callbacks it ran, including a first registration. -/
theorem install_framed_for_spec {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (frame : S → S → Prop)
    (refl : ∀ state, frame state state) (trans : ∀ {a b c}, frame a b → frame b c → frame a c)
    (before : S) (target : Usize) (key : Key) (event : activation.Activation)
    (laws : FramedSinkFor native effects frame before target key event) :
    activation.install native before target key event ⦃ (outcome, after) =>
      frame before after ∧ WhenOk outcome (fun issued => InstalledAt effects before target key event issued after) ⦄ := by
  unfold activation.install
  cases event with
  | Empty => exact (WP.spec_ok _).mpr ⟨refl _, rfl⟩
  | Unit =>
    step with laws.unit rfl as ⟨outcome, after, framed, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Equation left right =>
    step with laws.equation left right rfl as ⟨outcome, after, framed, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Domain term =>
    step with laws.domain term rfl as ⟨outcome, after, framed, done⟩
    cases outcome <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, InstalledAt, WP.spec_ok]
  | Subscribe first second =>
    step with laws.subscribe before first (.inl rfl) as ⟨outcome, between, early, installedFirst⟩
    cases outcome with
    | Err =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok] using early
    | Ok left =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases second with
      | none => exact (WP.spec_ok _).mpr ⟨early, installedFirst⟩
      | some dependency =>
        step with laws.subscribe between dependency (.inr rfl) as ⟨secondResult, after, late, installedSecond⟩
        cases secondResult with
        | Err =>
          simpa [core.convert.FromSame.from,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
            using trans early late
        | Ok right =>
          simp only [Std.bind_ok, WP.spec_ok, WhenOk, InstalledAt]
          exact ⟨trans early late, between, installedFirst, installedSecond⟩
  | Join left right =>
    step with laws.joinInput before left true as ⟨outcome, between, early, installedLeft⟩
    cases outcome with
    | Err =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok] using early
    | Ok lhs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with laws.joinInput between right false as ⟨secondResult, after, late, installedRight⟩
      cases secondResult with
      | Err =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WhenOk, WP.spec_ok]
          using trans early late
      | Ok rhs =>
        simp only [Std.bind_ok, WP.spec_ok, WhenOk, InstalledAt]
        exact ⟨trans early late, between, installedLeft, installedRight⟩

theorem install_framed_spec {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (frame : S → S → Prop)
    (refl : ∀ state, frame state state) (trans : ∀ {a b c}, frame a b → frame b c → frame a c)
    (laws : FramedSinkAt native effects frame)
    (before : S) (target : Usize) (key : Key) (event : activation.Activation) :
    activation.install native before target key event ⦃ (outcome, after) =>
      frame before after ∧ WhenOk outcome (fun issued => InstalledAt effects before target key event issued after) ⦄ :=
  install_framed_for_spec native effects frame refl trans before target key event
    ⟨fun _ => laws.unit before target key, fun left right _ => laws.equation before target left right,
      fun term _ => laws.domain before target term,
      fun state edge _ => laws.subscribe state target edge, fun state => laws.joinInput state target⟩

/-- Successful native installation starts exactly the selected primitive
or registers the advertised readers in order. An empty activation has
no effect on the sink. -/
theorem install_spec {S Reader Error : Type} (native : activation.ActivationSink S Reader Error)
    (effects : Effects S Reader) (laws : SinkAt native effects) (before : S) (target : Usize)
    (key : Key) (event : activation.Activation) :
    activation.install native before target key event ⦃ (outcome, after) =>
      WhenOk outcome fun issued => InstalledAt effects before target key event issued after ⦄ := by
  let frame : S → S → Prop := fun _ _ => True
  have framed : FramedSinkAt native effects frame :=
    ⟨fun _ _ _ => WP.spec_mono (laws.unit _ _ _) (fun _ done => ⟨trivial, done⟩),
     fun _ _ _ _ => WP.spec_mono (laws.equation _ _ _ _) (fun _ done => ⟨trivial, done⟩),
     fun _ _ _ => WP.spec_mono (laws.domain _ _ _) (fun _ done => ⟨trivial, done⟩),
     fun _ _ _ => WP.spec_mono (laws.subscribe _ _ _) (fun _ done => ⟨trivial, done⟩),
     fun _ _ _ _ => WP.spec_mono (laws.joinInput _ _ _ _) (fun _ done => ⟨trivial, done⟩)⟩
  exact WP.spec_mono (install_framed_spec native effects frame (fun _ => trivial) (fun _ _ => trivial)
    framed before target key event) (fun _ done => done.2)

end RwLogVerified.RuntimeActivation
