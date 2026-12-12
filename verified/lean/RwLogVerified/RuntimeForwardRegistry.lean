import RwLogVerified.RuntimeAdvance
import RwLogVerified.RuntimeOpenCalls
import RwLogVerified.RuntimeScopedRegistry

/-! Track the provenance of immutable Forward reader slots across the
native activation callbacks and the query pump. -/

namespace RwLogVerified.RuntimeForwardRegistry

open Aeneas Aeneas.Std RwLog RwLog.Runtime
open rwlog_agenda
open RuntimeProducer (ServiceView)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RuntimeActivation (Subscribes)
open RuntimeActivationDispatch (AdmittedFrame)
open rwlog_graph.activation (Activation Demand Subscription)

structure ChoiceAt (plan : DecodedPlan) (M : Interp) (source owner : Demand) : Prop where
  key : source.key = owner.key
  instruction : ∃ (effective : Usize) (left right : Nat),
    plan.nodes[effective.val]? = some (.choice left right) ∧
    (source.instruction.val = left ∨ source.instruction.val = right) ∧
    (effective = owner.instruction ∨ Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective))

theorem ChoiceAt.extend {before after : DecodedPlan} {M : Interp} {source owner : Demand}
    (choice : ChoiceAt before M source owner) (kept : before.nodes.toList <+: after.nodes.toList) :
    ChoiceAt after M source owner := by
  obtain ⟨effective, left, right, atChoice, child, resolved⟩ := choice.instruction
  refine ⟨choice.key, effective, left, right, ?_, child, ?_⟩
  · obtain ⟨tail, appended⟩ := kept
    have stored : before.nodes.toList[effective.val]? = some (.choice left right) := by simpa using atChoice
    have found : after.nodes.toList[effective.val]? = some (.choice left right) := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
    simpa using found
  · rcases resolved with same | resumed
    · exact .inl same
    · obtain ⟨proof⟩ := resumed
      exact .inr ⟨proof.extend kept⟩

theorem ChoiceAt.of_subscription {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {owner : Demand} {resolved : Option Usize}
    {event : Activation} {edge : Subscription}
    (selected : RuntimeActivation.ActivationAt plan M pattern identify valid
      (resolved.getD owner.instruction) owner.key (.Ok event))
    (part : Subscribes event edge) (forward : edge.route = .Forward)
    (backed : ∀ effective, resolved = some effective →
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective)) :
    ChoiceAt plan M edge.demand owner := by
  cases event <;> try contradiction
  case Subscribe first second =>
    cases second with
    | none =>
      have same : edge = first := by simpa [Subscribes] using part
      subst edge
      simp [RuntimeActivation.ActivationAt, forward] at selected
    | some second =>
      obtain ⟨_, _, firstKey, secondKey, choice⟩ := selected
      let effective := resolved.getD owner.instruction
      have resolution : effective = owner.instruction ∨
          Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective) := by
        cases chosen : resolved with
        | none => exact .inl (by simp [effective, chosen])
        | some address => exact .inr (by simpa [effective, chosen] using backed address chosen)
      rcases (show edge = first ∨ some second = some edge from part) with rfl | eq
      · exact ⟨firstKey, effective, _, _, choice, .inl rfl, resolution⟩
      · obtain rfl := Option.some.inj eq
        exact ⟨secondKey, effective, _, _, choice, .inr rfl, resolution⟩

section Registry

variable {S Job ReductionState Key Effect Error : Type}
variable {service : ServiceView S (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key) Effect Error}
variable {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List NativeAnswer}
  {storage : RuntimeConsume.StorageAt service pending}

variable (root : RuntimeRootDispatch.Readout storage first allocated rows)

def demand (state : S) (slot : Usize) : Option Demand :=
  ((root.subscription.tables state).val[slot.val]?).map root.subscription.demandOf

def forwardTarget (consumer : Option delivery.Consumer) : Option Usize :=
  consumer.bind fun route => match route with | .Forward target => some target | _ => none

def route (state : S) (source reader : Usize) : Option Usize :=
  RuntimeRegistry.forwardSlot root.subscription.readersOf (root.subscription.tables state).val source.val reader.val

inductive ReaderTag where
  | forward
  | scoped (operation : rwlog_answers.assemble.PortMap)

def projectConsumer : delivery.Consumer → Option (Usize × ReaderTag)
  | .Forward target => some (target, .forward)
  | .Transport target left right => some (target, .scoped (.Transport left right))
  | .Hide target count => some (target, .scoped (.Hide count))
  | .JoinLeft _ | .JoinRight _ | .Probe _ => none

def trackedSlot (state : S) (source reader : Usize) : Option (Usize × ReaderTag) :=
  RuntimeRegistry.projectedSlot projectConsumer root.subscription.readersOf
    (root.subscription.tables state).val source.val reader.val

def CertifiedRoute (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (tag : ReaderTag) (source owner : Demand) : Prop :=
  match tag with
  | .forward => ChoiceAt plan M source owner
  | .scoped operation => RuntimeScopedRegistry.RouteAt plan M identify source owner operation

private theorem CertifiedRoute.extend {before after : DecodedPlan} {M : Interp}
    {identify : Usize → GTerm} {tag : ReaderTag} {source owner : Demand}
    (certified : CertifiedRoute before M identify tag source owner)
    (kept : before.nodes.toList <+: after.nodes.toList) : CertifiedRoute after M identify tag source owner := by
  cases tag with
  | forward => exact ChoiceAt.extend certified kept
  | «scoped» operation => exact RuntimeScopedRegistry.RouteAt.extend certified kept

def Supported (plan : DecodedPlan) (M : Interp) (state : S) : Prop :=
  ∀ source reader target, route root state source reader = some target →
    ∃ src dst, demand root state source = some src ∧ demand root state target = some dst ∧ ChoiceAt plan M src dst

def SupportedFor (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (includes : ReaderTag → Prop) (state : S) : Prop :=
  ∀ source reader target tag, trackedSlot root state source reader = some (target, tag) →
    includes tag → ∃ src dst, demand root state source = some src ∧ demand root state target = some dst ∧
      CertifiedRoute plan M identify tag src dst

abbrev SupportedRoutes (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm) (state : S) : Prop :=
  SupportedFor root plan M identify (fun _ => True) state

private theorem tracks_forward (state : S) (source reader target : Usize) :
    route root state source reader = some target ↔ trackedSlot root state source reader = some (target, .forward) := by
  unfold route trackedSlot RuntimeRegistry.forwardSlot RuntimeRegistry.projectedSlot
  cases cell : (RuntimeRegistry.readerList root.subscription.readersOf
      (root.subscription.tables state).val source.val)[reader.val]? with
  | none => simp
  | some found => cases hr : found.route <;> simp [hr, projectConsumer]

theorem SupportedRoutes.forward {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {state : S}
    (supported : SupportedRoutes root plan M identify state) : Supported root plan M state := by
  intro source reader target found
  exact supported source reader target .forward ((tracks_forward root state source reader target).mp found) trivial

theorem SupportedRoutes.installed {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {state : S}
    (supported : SupportedRoutes root plan M identify state) {source cursor target : Usize}
    {operation : rwlog_answers.assemble.PortMap}
    (found : ((RuntimeRegistry.readerList root.subscription.readersOf
      (root.subscription.tables state).val source.val)[cursor.val]?).map delivery.Reader.route =
        some (RuntimePublication.scopedConsumer target operation)) :
    RuntimeScopedRegistry.InstalledAt root.subscription.demandOf root.subscription.readersOf
      (root.subscription.tables state).val plan M identify source cursor target operation := by
  have projected : trackedSlot root state source cursor = some (target, .scoped operation) := by
    unfold trackedSlot RuntimeRegistry.projectedSlot
    cases cell : (RuntimeRegistry.readerList root.subscription.readersOf
      (root.subscription.tables state).val source.val)[cursor.val]? with
    | none => simp [cell] at found
    | some reader =>
      have exactRoute : reader.route = RuntimePublication.scopedConsumer target operation := by
        simpa [cell] using found
      rw [Option.bind_some, exactRoute]
      cases operation <;> rfl
  obtain ⟨child, owner, childAt, ownerAt, checked⟩ := supported source cursor target (.scoped operation) projected trivial
  exact ⟨child, owner, childAt, ownerAt, found, checked⟩

def KeepsDemands (before after : S) : Prop :=
  ∀ slot key, demand root before slot = some key → demand root after slot = some key

/-- A tracked reader already existed or the callback identifies its
origin and both table demands. Prior demand addresses stay fixed. -/
structure Delta (before after : S) (born : ReaderTag → Demand → Demand → Prop) : Prop where
  keeps : KeepsDemands root before after
  origin : ∀ source reader target tag, trackedSlot root after source reader = some (target, tag) →
    trackedSlot root before source reader = some (target, tag) ∨
      ∃ src dst, demand root after source = some src ∧ demand root after target = some dst ∧ born tag src dst

abbrev Unchanged (before after : S) : Prop := Delta root before after (fun _ _ _ => False)

theorem Delta.refl (state : S) (born : ReaderTag → Demand → Demand → Prop) : Delta root state state born :=
  ⟨fun _ _ named => named, fun _ _ _ _ routeAt => .inl routeAt⟩

theorem Delta.trans {a b c : S} {born : ReaderTag → Demand → Demand → Prop}
    (early : Delta root a b born) (late : Delta root b c born) : Delta root a c born := by
  refine ⟨fun slot key kept => late.keeps slot key (early.keeps slot key kept), ?_⟩
  intro source reader target tag routeAt
  rcases late.origin source reader target tag routeAt with prior | added
  · rcases early.origin source reader target tag prior with original | ⟨src, dst, sourceAt, targetAt, bornAt⟩
    · exact .inl original
    · exact .inr ⟨src, dst, late.keeps _ _ sourceAt, late.keeps _ _ targetAt, bornAt⟩
  · exact .inr added

theorem Delta.mono {before after : S} {born other : ReaderTag → Demand → Demand → Prop}
    (delta : Delta root before after born) (includeBirth : ∀ tag src dst, born tag src dst → other tag src dst) :
    Delta root before after other := by
  refine ⟨delta.keeps, ?_⟩
  intro source reader target tag routeAt
  rcases delta.origin source reader target tag routeAt with kept | ⟨src, dst, sourceAt, targetAt, bornAt⟩
  · exact .inl kept
  · exact .inr ⟨src, dst, sourceAt, targetAt, includeBirth tag src dst bornAt⟩

theorem SupportedFor.step {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {includes : ReaderTag → Prop} {before after : S}
    (supported : SupportedFor root plan M identify includes before)
    (delta : Delta root before after (CertifiedRoute plan M identify)) :
    SupportedFor root plan M identify includes after := by
  intro source reader target tag routeAt included
  rcases delta.origin source reader target tag routeAt with kept | born
  · obtain ⟨src, dst, sourceAt, targetAt, checked⟩ := supported source reader target tag kept included
    exact ⟨src, dst, delta.keeps _ _ sourceAt, delta.keeps _ _ targetAt, checked⟩
  · exact born

theorem SupportedFor.extend {before after : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {includes : ReaderTag → Prop} {state : S}
    (supported : SupportedFor root before M identify includes state) (kept : before.nodes.toList <+: after.nodes.toList) :
    SupportedFor root after M identify includes state := by
  intro source reader target tag routeAt included
  obtain ⟨src, dst, sourceAt, targetAt, checked⟩ := supported source reader target tag routeAt included
  exact ⟨src, dst, sourceAt, targetAt, checked.extend kept⟩

variable (activation : RuntimeActivationDispatch.Readout service pending first allocated rows storage
  (RuntimeActivationDispatch.RegistryPort.ofNative root.subscription root.watchError))

local notation "Ports" => RuntimeActivationDispatch.RegistryPort.ofNative root.subscription root.watchError

/-- Physical registry projections of the host callbacks. A subscription's
only possible new reader is the cursor in its returned native receipt. -/
structure ActivationWrites : Prop where
  unit : ∀ state target key, activation.host.ActivationSinkInst.unit state target key ⦃ out =>
    Unchanged root state out.2 ⦄
  equation : ∀ state target left right, activation.host.ActivationSinkInst.equation state target left right ⦃ out =>
    Unchanged root state out.2 ⦄
  domain : ∀ state target term, activation.host.ActivationSinkInst.domain state target term ⦃ out =>
    Unchanged root state out.2 ⦄
  pristine : ∀ table, root.subscription.initialized table → (root.subscription.readersOf table).val = []
  record : ∀ state target installed, activation.host.record_inputs state target installed ⦃ Unchanged root state ⦄
  retire : ∀ state, activation.host.retire_activation state ⦃ out => Unchanged root state out.2 ⦄

private theorem demands_kept {before after : S}
    (kept : (root.subscription.tables before).val.map root.subscription.demandOf <+:
      (root.subscription.tables after).val.map root.subscription.demandOf) :
    KeepsDemands root before after := by
  intro slot key old
  rw [demand, ← List.getElem?_map] at old ⊢
  obtain ⟨tail, appended⟩ := kept
  rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1, old]

private theorem ActivationWrites.subscription (writes : ActivationWrites root activation)
    {before after : S} {key : Demand} {consumer : delivery.Consumer}
    {result : core.result.Result registry.Registration Error}
    (called : (Ports).subscribed before after key consumer result) :
    KeepsDemands root before after ∧
      ∀ source reader target tag, trackedSlot root after source reader = some (target, tag) →
        trackedSlot root before source reader = some (target, tag) ∨
          projectConsumer consumer = some (target, tag) ∧ demand root after source = some key := by
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, outcome, registered, rfl⟩
  · exact ⟨fun _ _ named => named, fun _ _ _ _ found => .inl found⟩
  · let native := root.subscription
    obtain ⟨delta, keeps⟩ := native.subscribe_readers fields.known writes.pristine registered
    refine ⟨demands_kept root keeps, ?_⟩
    intro source cursor target tag found
    rcases delta.projected_split projectConsumer found with prior | ⟨receipt, rfl, address, _, projected⟩
    · exact .inl prior
    · have selected := (native.subscribe_steps fields.known fields.first fields.rows registered).2.2
      have same : source = receipt.source := UScalar.eq_of_val_eq address
      obtain ⟨entry, stored, named, _, _⟩ := selected.selected
      refine .inr ⟨by simpa only [selected.route] using projected, ?_⟩
      change ((native.tables after).val[source.val]?).map native.demandOf = some key
      rw [same, stored, Option.map_some, named]

private theorem ActivationWrites.probe (writes : ActivationWrites root activation)
    {before after : S} {key : Demand} {target : Usize} {result : core.result.Result registry.Registration Error}
    (called : (Ports).probed before after key target result) : Unchanged root before after := by
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, outcome, registered, rfl⟩
  · exact Delta.refl root _ _
  · obtain ⟨routes, keeps⟩ := root.subscription.probe_projected_slots projectConsumer fields.known
      writes.pristine rfl registered
    exact ⟨demands_kept root keeps, fun source reader _ _ found => .inl
      ((routes source.val reader.val).symm.trans found)⟩

private theorem ActivationWrites.install (writes : ActivationWrites root activation)
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat} {identify : Usize → GTerm} {valid : Usize → Prop}
    {start : S} {target : Usize} {owner : Demand} {resolved : Option Usize} {event : Activation}
    (ownerAt : demand root start target = some owner)
    (selected : RuntimeActivation.ActivationAt plan M pattern identify valid
      (resolved.getD owner.instruction) owner.key (.Ok event))
    (backed : ∀ effective, resolved = some effective →
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective)) :
    rwlog_graph.activation.install activation.host.ActivationSinkInst start target owner.key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows start after ∧
      RuntimeActivation.WhenOk outcome (fun installed =>
        RuntimeActivation.InstalledAt activation.effects start target owner.key event installed after) ∧
      Delta root start after (CertifiedRoute plan M identify) ⦄ := by
  let evidence := fun a b => demand root a target = some owner →
    demand root b target = some owner ∧ Delta root a b (CertifiedRoute plan M identify)
  have unchanged {a b} (frame : Unchanged root a b) : evidence a b :=
    fun old => ⟨frame.keeps _ _ old, frame.mono root (fun _ _ _ impossible => impossible.elim)⟩
  have refl (state) : evidence state state := fun named => ⟨named, Delta.refl root _ _⟩
  have trans {a b c} (first : evidence a b) (last : evidence b c) : evidence a c := by
    intro named
    have middle := first named
    have final := last middle.1
    exact ⟨final.1, middle.2.trans root final.2⟩
  let frame := fun a b => AdmittedFrame storage first allocated rows a b ∧ evidence a b
  let laws := activation.install_laws
  have physical : RuntimeActivation.FramedSinkFor activation.host.ActivationSinkInst activation.effects
      frame start target owner.key event := by
    constructor
    · intro _
      apply WP.spec_mono (WP.spec_and (writes.unit start target owner.key) (laws.unit start target owner.key))
      rintro _ ⟨frames, accounted, made⟩
      exact ⟨⟨accounted, unchanged frames⟩, made⟩
    · intro left right _
      apply WP.spec_mono (WP.spec_and (writes.equation start target left right) (laws.equation start target left right))
      rintro _ ⟨frames, accounted, made⟩
      exact ⟨⟨accounted, unchanged frames⟩, made⟩
    · intro term _
      apply WP.spec_mono (WP.spec_and (writes.domain start target term) (laws.domain start target term))
      rintro _ ⟨frames, accounted, made⟩
      exact ⟨⟨accounted, unchanged frames⟩, made⟩
    · intro before edge part
      apply WP.spec_mono (WP.spec_and (activation.subscribe before target edge) (laws.subscribe before target edge))
      rintro ⟨result, after⟩ ⟨call, accounted, eventAt⟩
      obtain ⟨kept, readers⟩ := writes.subscription root activation call
      refine ⟨⟨accounted, fun ownerBefore => ⟨kept _ _ ownerBefore, kept, ?_⟩⟩, eventAt⟩
      intro source cursor into tag routeAt
      rcases readers source cursor into tag routeAt with old | ⟨observed, sourceAt⟩
      · exact .inl old
      · have physical : (target, match edge.route with
            | .Forward => ReaderTag.forward
            | .Transport left right => .scoped (.Transport left right)
            | .Hide count => .scoped (.Hide count)) = (into, tag) := by
          cases route : edge.route <;>
            simpa [RuntimeActivationDispatch.consumerFor, route, projectConsumer] using observed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj physical
        refine .inr ⟨edge.demand, owner, sourceAt, kept _ _ ownerBefore, ?_⟩
        cases native : edge.route with
        | Forward =>
          simpa [native, CertifiedRoute] using ChoiceAt.of_subscription selected part native backed
        | Transport left right =>
          simpa [native, CertifiedRoute] using
            RuntimeScopedRegistry.RouteAt.of_subscription (route := .Transport left right)
              selected part (by simp [RuntimeScopedRegistry.portMap, native]) backed
        | Hide count =>
          simpa [native, CertifiedRoute] using
            RuntimeScopedRegistry.RouteAt.of_subscription (route := .Hide count)
              selected part (by simp [RuntimeScopedRegistry.portMap, native]) backed
    · intro before source left
      apply WP.spec_mono (WP.spec_and (activation.joinInput before target source left)
        (laws.joinInput before target source left))
      rintro ⟨result, after⟩ ⟨call, accounted, installed⟩
      obtain ⟨kept, readers⟩ := writes.subscription root activation call
      refine ⟨⟨accounted, unchanged ⟨kept, ?_⟩⟩, installed⟩
      intro producer cursor into tag routeAt
      rcases readers producer cursor into tag routeAt with old | ⟨bad, _⟩
      · exact .inl old
      · cases left <;> cases bad
  have precise := RuntimeActivation.install_framed_for_spec activation.host.ActivationSinkInst activation.effects
    frame (fun state => ⟨RuntimeActivationDispatch.admitted_refl state, refl state⟩)
    (fun early late => ⟨RuntimeActivationDispatch.admitted_trans early.1 late.1, trans early.2 late.2⟩)
    start target owner.key event physical
  exact WP.spec_mono precise fun _ found => ⟨found.1.1, found.2, (found.1.2 ownerAt).2⟩

/-- Every tracked slot first written during a native activation is
supported by its selected instruction, including an activation that returns
an error after its first subscriber was installed. -/
theorem ActivationWrites.dispatch (writes : ActivationWrites root activation)
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (selected : ∀ owner event, activation.demandOf before target = some owner →
      activation.selected before owner resolved (.Install event) →
      demand root before target = some owner ∧
      (∃ pattern valid, RuntimeActivation.ActivationAt plan M pattern identify valid
        (resolved.getD owner.instruction) owner.key (.Ok event)) ∧
      (∀ effective, resolved = some effective →
        Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective)))
    (called : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    Delta root before after (CertifiedRoute plan M identify) := by
  have invoked : ∃ observed,
      rwlog_graph.activation.service_activation activation.host before target resolved = .ok (observed, after) := by
    cases resolved with
    | none =>
      obtain ⟨observed, native, _⟩ := activation.dispatched before target none result after called
      exact ⟨observed, native⟩
    | some instruction =>
      obtain ⟨observed, native, _⟩ := activation.dispatched before target (some instruction) result after called
      exact ⟨observed, native⟩
  obtain ⟨_, native⟩ := invoked
  let extra := fun a b => Delta root a b (CertifiedRoute plan M identify)
  have unchanged {a b} (same : Unchanged root a b) : extra a b :=
    same.mono root (fun _ _ _ impossible => impossible.elim)
  have traced := activation.service_framed_spec extra (fun state => Delta.refl root state _)
    (fun early late => Delta.trans root early late) before target resolved
    (fun owner event read selection => by
      obtain ⟨named, ⟨_, _, active⟩, backed⟩ := selected owner event read selection
      exact writes.install root activation named active backed)
    (fun call => unchanged (writes.probe root activation call))
    (fun state installed => WP.spec_mono (writes.record state target installed) (fun _ => unchanged))
    (fun state => WP.spec_mono (writes.retire state) (fun _ => unchanged))
  rw [native, WP.spec_ok] at traced
  exact traced.2.2

end Registry

section Pump

variable {S Job ReductionState Key Effect Error : Type}

variable {pump : queue.Pump S (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key) Effect Error} {service : ServiceView S (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64} {rows : S → List NativeAnswer}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

/-- Only activation installs Forward, Transport, and Hide readers.
Other callbacks preserve those routes while stepping their cursors. -/
structure PumpWrites : Prop where
  offer : ∀ state updated next, Unchanged readout.rootDispatch state (readout.offer.install state updated next)
  activation : ActivationWrites readout.rootDispatch readout.activation
  dispatch : ∀ before work result after, (match work with | .Activate _ | .ResumeActivation _ _ => False | _ => True) →
    service.dispatched before work result after → Unchanged readout.rootDispatch before after
  retire : ∀ before owner remaining after, service.installed before owner remaining after →
    Unchanged readout.rootDispatch before after
  close : ∀ before owner result after, service.checked before owner result after →
    Unchanged readout.rootDispatch before after
  fail : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    Unchanged readout.rootDispatch before after

def Selection {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    (before : S) : Prop :=
  ∀ running target (resolved : Option Usize),
    pump.offer before = .ok (.Ready (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction), running) →
    ∀ owner event, readout.activation.demandOf running target = some owner →
      readout.activation.selected running owner resolved (.Install event) →
      demand readout.rootDispatch running target = some owner ∧
      (∃ pattern valid, RuntimeActivation.ActivationAt plan M pattern identify valid
        (resolved.getD owner.instruction) owner.key (.Ok event)) ∧
      (∀ effective, resolved = some effective →
        Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective))

private theorem SupportedFor.stable {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {includes : ReaderTag → Prop} {a b : S}
    (supported : SupportedFor readout.rootDispatch plan M identify includes a)
    (same : Unchanged readout.rootDispatch a b) :
    SupportedFor readout.rootDispatch plan M identify includes b :=
  supported.step _ (same.mono _ (fun _ _ _ impossible => impossible.elim))

private theorem PumpWrites.running_for (writes : PumpWrites readout)
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {includes : ReaderTag → Prop}
    {before running : S} {work : RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key}
    (offered : pump.offer before = .ok (.Ready work, running))
    (supported : SupportedFor readout.rootDispatch plan M identify includes before) :
    SupportedFor readout.rootDispatch plan M identify includes running := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  rw [installed]
  exact supported.stable readout (writes.offer before updated next)

theorem PumpWrites.running_routes (writes : PumpWrites readout)
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {before running : S}
    {work : RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key}
    (offered : pump.offer before = .ok (.Ready work, running))
    (supported : SupportedRoutes readout.rootDispatch plan M identify before) :
    SupportedRoutes readout.rootDispatch plan M identify running :=
  writes.running_for readout offered supported

private theorem PumpWrites.preserve_for (writes : PumpWrites readout)
    {before after : S} {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {includes : ReaderTag → Prop}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (supported : SupportedFor readout.rootDispatch plan M identify includes before)
    (keptTape : plan.nodes.toList <+: later.nodes.toList)
    (selected : Selection readout (plan := plan) (M := M) (identify := identify) before) :
    SupportedFor readout.rootDispatch later M identify includes after := by
  obtain ⟨_, head, running, result, serviced, _, offered, _, ran, returned, _, _⟩ := step
  let root := readout.rootDispatch
  have active := writes.running_for readout offered supported
  have dispatch {sent : S} {reply : core.result.Result Effect Error}
      (called : service.dispatched running head.work reply sent) : SupportedFor root plan M identify includes sent := by
    cases work : head.work with
    | Activate target =>
      exact active.step root (writes.activation.dispatch root readout.activation none
        (selected running target none (work ▸ offered)) (work ▸ called))
    | ResumeActivation target instruction =>
      exact active.step root (writes.activation.dispatch root readout.activation (some instruction)
        (selected running target (some instruction) (by simpa only [work] using offered))
        (by simpa only [work] using called))
    | _ =>
      exact active.stable readout (writes.dispatch _ _ _ _ (by simp [work]) called)
  have servicedSupport : SupportedFor root plan M identify includes serviced := by
    cases ran with
    | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
      exact dispatch called
    | retired _ called _ _ installed _ checked =>
      exact ((dispatch called).stable readout (writes.retire _ _ _ _ installed)).stable readout
        (writes.close _ _ _ _ checked)
  apply SupportedFor.extend root (before := plan) (kept := keptTape)
  cases result with
  | Ok _ => exact returned ▸ servicedSupport
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    exact servicedSupport.stable readout (writes.fail serviced error effect after latched)

theorem PumpWrites.preserve_routes (writes : PumpWrites readout)
    {before after : S} {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (supported : SupportedRoutes readout.rootDispatch plan M identify before)
    (keptTape : plan.nodes.toList <+: later.nodes.toList)
    (selected : Selection readout (plan := plan) (M := M) (identify := identify) before) :
    SupportedRoutes readout.rootDispatch later M identify after :=
  writes.preserve_for readout step supported keptTape selected

theorem PumpWrites.preserve (writes : PumpWrites readout)
    {before after : S} {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (supported : Supported readout.rootDispatch plan M before)
    (keptTape : plan.nodes.toList <+: later.nodes.toList)
    (selected : Selection readout (plan := plan) (M := M) (identify := identify) before) :
    Supported readout.rootDispatch later M after := by
  have prior : SupportedFor readout.rootDispatch plan M identify (· = .forward) before := by
    intro source reader target tag found included
    subst tag
    exact supported source reader target ((tracks_forward _ _ _ _ _).mpr found)
  have current := writes.preserve_for readout step prior keptTape selected
  intro source reader target found
  exact current source reader target .forward ((tracks_forward _ _ _ _ _).mp found) rfl

end Pump

end RwLogVerified.RuntimeForwardRegistry
