import RwLogVerified.RuntimeForwardRegistry
import RwLogVerified.RuntimePublication

/-! The native pair cursor reads the two installed conjunction sources.
A successful kernel admission carries those retained rows and preserves
the effective graph instruction chosen at activation. -/

namespace RwLogVerified.RuntimePairRegistry

open Aeneas Aeneas.Std RwLog RwLog.Runtime rwlog_agenda
open ScopedEngineCorrect (Publication)
open RwLog.Optimized (Assignment)
open RuntimeForwardRegistry (demand KeepsDemands)
open RuntimeDemand (decodeBindings)
open RuntimeJoinService (JoinOrigin nativeRows)
open RuntimeActivationDispatch (inputOf)
open RuntimeProducer (ServiceView)
open rwlog_graph.activation (Demand)

abbrev decoded (identify : Usize → GTerm) (raw : Demand) : ScopedEngineCorrect.Demand :=
  ⟨raw.instruction.val, decodeBindings identify raw.key⟩

/-- Keep the routing evidence of the installed graph instruction. The
narrowing certificates survive later appends to the instruction tape. -/
structure BothAt (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (owner left right : Demand) : Prop where
  operator : ∃ effective : Usize,
    plan.nodes[effective.val]? = some (.both left.instruction.val right.instruction.val) ∧
    (effective = owner.instruction ∨ Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective))
  narrowed : ∃ leftFacts rightFacts,
    DemandSemantics.Narrowed (decodeBindings identify owner.key) rightFacts (decodeBindings identify left.key) ∧
    DemandSemantics.Narrowed (decodeBindings identify owner.key) leftFacts (decodeBindings identify right.key)

theorem BothAt.of_activation {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {ground : Usize → Prop} {owner left right : Demand} {resolved : Option Usize}
    (active : RuntimeActivation.ActivationAt plan M pattern identify ground
      (resolved.getD owner.instruction) owner.key (.Ok (.Join left right)))
    (backed : ∀ effective, resolved = some effective →
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective)) :
    BothAt plan M identify owner left right := by
  obtain ⟨instruction, route⟩ := active
  obtain ⟨leftFacts, rightFacts, leftKey, rightKey, _, _⟩ := route.2.2.2.2.1
  refine ⟨⟨resolved.getD owner.instruction, instruction, ?_⟩, ⟨leftFacts, rightFacts, leftKey, rightKey⟩⟩
  cases resolution : resolved with
  | none => exact .inl rfl
  | some effective => exact .inr (by simpa [resolution] using backed effective resolution)

theorem BothAt.extend {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {owner left right : Demand} (installed : BothAt plan M identify owner left right)
    (kept : plan.nodes.toList <+: later.nodes.toList) : BothAt later M identify owner left right := by
  obtain ⟨effective, instruction, resolution⟩ := installed.operator
  refine ⟨⟨effective, ?_, ?_⟩, installed.narrowed⟩
  · obtain ⟨suffix, appended⟩ := kept
    have selected : plan.nodes.toList[effective.val]? = some (.both left.instruction.val right.instruction.val) := by
      simpa using instruction
    have current : later.nodes.toList[effective.val]? = some (.both left.instruction.val right.instruction.val) := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp selected).1, selected]
    simpa using current
  · exact resolution.imp id (fun ⟨proof⟩ => ⟨proof.extend kept⟩)

theorem BothAt.publication {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {owner left right : Demand} (installed : BothAt plan M identify owner left right)
    {before : ScopedEngineCorrect.Demand → Assignment → Prop} {σ : Assignment}
    (lhs : before (decoded identify left) σ) (rhs : before (decoded identify right) σ) :
    Publication plan M before (decoded identify owner) σ := by
  obtain ⟨effective, instruction, resolution⟩ := installed.operator
  obtain ⟨_, _, narrowed, _⟩ := installed.narrowed
  have produced : Publication plan M before ⟨effective.val, decodeBindings identify owner.key⟩ σ :=
    .both instruction narrowed lhs rhs
  rcases resolution with same | backed
  · rw [same] at produced
    exact produced
  · obtain ⟨resume⟩ := backed
    exact .substitute (resume.backing _ σ) produced

theorem sources_of_native_rows {Key : Type} {work : candidates.JoinWork Key}
    {left right opposite : Usize}
    (installed : RuntimePair.SourcesAt (some (left, right)) work.arrival) :
    (nativeRows work opposite).1.node = left ∧ (nativeRows work opposite).2.node = right := by
  cases orientation : work.arrival.left with
  | false =>
    have ⟨incoming, prior⟩ : work.arrival.source = right ∧ work.arrival.opposite = left := by
      simpa [RuntimePair.SourcesAt, orientation] using installed
    simp [nativeRows, JoinOrigin.rows, JoinOrigin.of_native, orientation, incoming, prior]
  | true =>
    have ⟨incoming, prior⟩ : work.arrival.source = left ∧ work.arrival.opposite = right := by
      simpa [RuntimePair.SourcesAt, orientation] using installed
    simp [nativeRows, JoinOrigin.rows, JoinOrigin.of_native, orientation, incoming, prior]

section Native

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => RwLogAnswers.JoinAssembly.NativeAnswer

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

def retained (state : S) (table index : Usize) : Option Row :=
  ((readout.rootDispatch.subscription.tables state).val[table.val]?).bind fun entry =>
    (readout.rootDispatch.subscription.rowsOf entry)[index.val]?

/-- The Engine pair guard projects source IDs from the same Join layout
installed by activation. Its row callback uses the retained table and row IDs. -/
structure Physical : Prop where
  inputs : ∀ state target, readout.pair.inputs state target =
    match readout.activation.inputs state target with
    | .join left right => some (left.source, right.source)
    | _ => none
  row : ∀ state address, readout.pair.view.row state address =
    retained readout state address.node address.index

def RegisteredPair (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (state : S) (target : Usize) (left right : completion.Input) : Prop :=
  ∃ owner lhs rhs,
    demand readout.rootDispatch state target = some owner ∧
    demand readout.rootDispatch state left.source = some lhs ∧
    demand readout.rootDispatch state right.source = some rhs ∧
    BothAt plan M identify owner lhs rhs

def Supported (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm) (state : S) : Prop :=
  ∀ target left right, readout.activation.inputs state target = .join left right →
    RegisteredPair readout plan M identify state target left right

theorem Supported.extend {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {state : S}
    (supported : Supported readout plan M identify state) (kept : plan.nodes.toList <+: later.nodes.toList) :
    Supported readout later M identify state := by
  rintro target left right installed
  obtain ⟨owner, lhs, rhs, atOwner, atLeft, atRight, both⟩ := supported target left right installed
  exact ⟨owner, lhs, rhs, atOwner, atLeft, atRight, both.extend kept⟩

theorem RegisteredPair.keep {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S} {target : Usize} {left right : completion.Input}
    (registered : RegisteredPair readout plan M identify before target left right)
    (kept : KeepsDemands readout.rootDispatch before after) :
    RegisteredPair readout plan M identify after target left right := by
  obtain ⟨owner, lhs, rhs, atOwner, atLeft, atRight, both⟩ := registered
  exact ⟨owner, lhs, rhs, kept _ _ atOwner, kept _ _ atLeft, kept _ _ atRight, both⟩

private theorem subscribed_at
    {before after : S} {key : Demand} {consumer : delivery.Consumer} {registration : registry.Registration}
    (called : (RuntimeActivationDispatch.RegistryPort.ofNative readout.rootDispatch.subscription
      readout.rootDispatch.watchError).subscribed before after key consumer (.Ok registration)) :
    RuntimeRegistry.SubscribedAt readout.rootDispatch.subscription.demandOf readout.rootDispatch.subscription.rowsOf
      readout.rootDispatch.subscription.closedOf readout.rootDispatch.subscription.readersOf
      (readout.rootDispatch.subscription.tables before).val (readout.rootDispatch.subscription.tables after).val
      key consumer registration := by
  rcases called with ⟨_, _, impossible⟩ | ⟨fields, result, registered, returned⟩
  · contradiction
  · cases result with
    | Err _ => contradiction
    | Ok selected =>
      have same : registration = selected := core.result.Result.Ok.inj returned
      subst selected
      exact (readout.rootDispatch.subscription.subscribe_steps fields.known fields.first fields.rows registered).2.2

private theorem subscription_demands
    {before after : S} {key : Demand} {consumer : delivery.Consumer} {registration : registry.Registration}
    (receipt : RuntimeRegistry.SubscribedAt readout.rootDispatch.subscription.demandOf
      readout.rootDispatch.subscription.rowsOf readout.rootDispatch.subscription.closedOf
      readout.rootDispatch.subscription.readersOf (readout.rootDispatch.subscription.tables before).val
      (readout.rootDispatch.subscription.tables after).val key consumer registration) :
    demand readout.rootDispatch after registration.source = some key ∧
      KeepsDemands readout.rootDispatch before after := by
  obtain ⟨entry, stored, named, _, _⟩ := receipt.selected
  constructor
  · simp [demand, stored, named]
  · intro slot key old
    unfold demand at old ⊢
    obtain ⟨prior, shown, same⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨current, retained, sameDemand, _, _, _⟩ := receipt.retained slot.val prior shown
    simp [retained, sameDemand, same]

/-- The exact successful native installation calls identify the two
physical registration slots. Recording those inputs and retiring the
activation preserve the installed registry demands. -/
theorem registered_of_install
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before issued after : S} {target : Usize} {owner left right : Demand}
    {lhs rhs : registry.Registration}
    (ownerAt : demand readout.rootDispatch before target = some owner)
    (both : BothAt plan M identify owner left right)
    (installed : RuntimeActivation.InstalledAt readout.activation.effects before target owner.key
      (.Join left right) (.Join lhs rhs) issued)
    (kept : KeepsDemands readout.rootDispatch issued after) :
    RegisteredPair readout plan M identify after target (inputOf lhs) (inputOf rhs) := by
  obtain ⟨between, leftCalled, rightCalled⟩ := installed
  obtain ⟨atLeft, leftKept⟩ := subscription_demands readout (subscribed_at readout leftCalled)
  obtain ⟨atRight, rightKept⟩ := subscription_demands readout (subscribed_at readout rightCalled)
  exact ⟨owner, left, right, kept _ _ (rightKept _ _ (leftKept _ _ ownerAt)),
    kept _ _ (rightKept _ _ atLeft), kept _ _ atRight, both⟩

/-- The matcher input rows have exact retained addresses and both demands
are the operands of the conjunction that installed the ports. -/
theorem retained_of_kernel_origin
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {running : S} {work : candidates.JoinWork Key} {ticket : queue.Ticketed _}
    (physical : Physical readout) (supported : Supported readout plan M identify running)
    (origin : readout.pair.JoinKernelOrigin running work ticket) :
    ∃ left right : completion.Input, ∃ opposite : Usize, ∃ lhs rhs : Row,
      readout.activation.inputs running work.arrival.target = .join left right ∧
      RegisteredPair readout plan M identify running work.arrival.target left right ∧
      retained readout running left.source (nativeRows work opposite).1.index = some lhs ∧
      retained readout running right.source (nativeRows work opposite).2.index = some rhs ∧
      ticket = ⟨allocated running,
        .Kernel work.arrival.target (allocated running) (readout.pair.joinJob lhs rhs) false⟩ := by
  obtain ⟨sources, lhs, rhs, matched, admitted⟩ := origin
  rw [physical.inputs] at sources
  cases layout : readout.activation.inputs running work.arrival.target with
  | independent | forward _ _ | probe _ _ => simp [layout, RuntimePair.SourcesAt] at sources
  | join left right =>
    rw [layout] at sources
    obtain ⟨opposite, _, _, _, _, _, _, _, readL, readR⟩ := matched
    obtain ⟨atLeft, atRight⟩ := sources_of_native_rows sources
    rw [physical.row, atLeft] at readL
    rw [physical.row, atRight] at readR
    exact ⟨left, right, opposite, lhs, rhs, rfl, supported _ _ _ layout, readL, readR, admitted⟩

/-- A callback may keep an installed pair or create it with a checked
native registration. Every previous table demand remains unchanged. -/
structure Delta (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm) (before after : S) : Prop where
  demands : KeepsDemands readout.rootDispatch before after
  layout : ∀ target left right, readout.activation.inputs after target = .join left right →
    readout.activation.inputs before target = .join left right ∨
      RegisteredPair readout plan M identify after target left right

def NoNewPorts (before after : S) : Prop :=
  ∀ target left right, readout.activation.inputs after target = .join left right →
    readout.activation.inputs before target = .join left right

def Stable (before after : S) : Prop := KeepsDemands readout.rootDispatch before after ∧ NoNewPorts readout before after

theorem Delta.of_stable {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S} (same : Stable readout before after) : Delta readout plan M identify before after :=
  ⟨same.1, fun _ _ _ found => .inl (same.2 _ _ _ found)⟩

theorem Delta.refl (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm) (state : S) :
    Delta readout plan M identify state state :=
  .of_stable readout ⟨fun _ _ read => read, fun _ _ _ found => found⟩

theorem Delta.trans {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {a b c : S} (early : Delta readout plan M identify a b) (late : Delta readout plan M identify b c) :
    Delta readout plan M identify a c := by
  refine ⟨fun _ _ read => late.demands _ _ (early.demands _ _ read), ?_⟩
  intro target left right found
  rcases late.layout _ _ _ found with old | newly
  · exact (early.layout _ _ _ old).imp id (fun installed => installed.keep readout late.demands)
  · exact .inr newly

theorem Supported.step {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S} (old : Supported readout plan M identify before)
    (delta : Delta readout plan M identify before after) : Supported readout plan M identify after := by
  intro target left right found
  rcases delta.layout _ _ _ found with known | newly
  · exact (old _ _ _ known).keep readout delta.demands
  · exact newly

local notation "Registry" => readout.rootDispatch.subscription
local notation "Ports" => RuntimeActivationDispatch.RegistryPort.ofNative Registry readout.rootDispatch.watchError
local notation "Activation" => readout.activation

/-- Registry callbacks can append a table with independent inputs. Writes
of existing input layouts occur only after the native install receipt. -/
structure ActivationWrites : Prop where
  unit : ∀ before target key, (Activation).host.ActivationSinkInst.unit before target key ⦃ out =>
    Stable readout before out.2 ⦄
  equation : ∀ before target left right, (Activation).host.ActivationSinkInst.equation before target left right ⦃ out =>
    Stable readout before out.2 ⦄
  domain : ∀ before target term, (Activation).host.ActivationSinkInst.domain before target term ⦃ out =>
    Stable readout before out.2 ⦄
  pristine : ∀ table, (Registry).initialized table → ((Registry).readersOf table).val = []
  subscribe : ∀ before after key consumer outcome, (Ports).subscribed before after key consumer outcome →
    NoNewPorts readout before after
  probe : ∀ before after key target outcome, (Ports).probed before after key target outcome →
    NoNewPorts readout before after
  record : ∀ before target installed, (Activation).host.record_inputs before target installed ⦃ after =>
    KeepsDemands readout.rootDispatch before after ∧
      ∀ other, other ≠ target → (Activation).inputs after other = (Activation).inputs before other ⦄
  retire : ∀ before, (Activation).host.retire_activation before ⦃ out =>
    KeepsDemands readout.rootDispatch before out.2 ⦄

private theorem demands_of_prefix {before after : S}
    (kept : ((Registry).tables before).val.map (Registry).demandOf <+: ((Registry).tables after).val.map (Registry).demandOf) :
    KeepsDemands readout.rootDispatch before after := by
  intro slot raw beforeAt
  rw [demand, ← List.getElem?_map] at beforeAt ⊢
  obtain ⟨suffix, appended⟩ := kept
  rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp beforeAt).1, beforeAt]

private theorem ActivationWrites.subscription (writes : ActivationWrites readout)
    {before after : S} {key : Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration Error}
    (called : (Ports).subscribed before after key consumer outcome) : Stable readout before after := by
  refine ⟨?_, writes.subscribe _ _ _ _ _ called⟩
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, _, registered, _⟩
  · exact fun _ _ found => found
  · exact demands_of_prefix readout ((Registry).subscribe_readers fields.known writes.pristine registered).2

private theorem ActivationWrites.watcher (writes : ActivationWrites readout)
    {before after : S} {key : Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration Error}
    (called : (Ports).probed before after key target outcome) : Stable readout before after := by
  refine ⟨?_, writes.probe _ _ _ _ _ called⟩
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, _, attached, _⟩
  · exact fun _ _ found => found
  · exact demands_of_prefix readout ((Registry).probe_forward_slots fields.known writes.pristine attached).2

private theorem ActivationWrites.install (writes : ActivationWrites readout)
    (before : S) (target : Usize) (owner : Demand) (event : rwlog_graph.activation.Activation) :
    rwlog_graph.activation.install (Activation).host.ActivationSinkInst before target owner.key event ⦃ (outcome, after) =>
      RuntimeActivationDispatch.AdmittedFrame readout.consume.storage first allocated rows before after ∧
        RuntimeActivation.WhenOk outcome (fun installed =>
          RuntimeActivation.InstalledAt (Activation).effects before target owner.key event installed after) ∧
        Stable readout before after ⦄ := by
  let frame := fun a b => RuntimeActivationDispatch.AdmittedFrame readout.consume.storage first allocated rows a b ∧
    Stable readout a b
  let old := (Activation).install_laws
  have laws : RuntimeActivation.FramedSinkAt (Activation).host.ActivationSinkInst (Activation).effects frame := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro state target key
      exact WP.spec_mono (WP.spec_and (old.unit state target key) (writes.unit state target key))
        (fun _ ⟨⟨agenda, result⟩, same⟩ => ⟨⟨agenda, same⟩, result⟩)
    · intro state target left right
      exact WP.spec_mono (WP.spec_and (old.equation state target left right) (writes.equation state target left right))
        (fun _ ⟨⟨agenda, result⟩, same⟩ => ⟨⟨agenda, same⟩, result⟩)
    · intro state target term
      exact WP.spec_mono (WP.spec_and (old.domain state target term) (writes.domain state target term))
        (fun _ ⟨⟨agenda, result⟩, same⟩ => ⟨⟨agenda, same⟩, result⟩)
    · intro state target edge
      exact WP.spec_mono (WP.spec_and (old.subscribe state target edge) ((Activation).subscribe state target edge))
        (fun _ ⟨⟨agenda, result⟩, called⟩ => ⟨⟨agenda, writes.subscription readout called⟩, result⟩)
    · intro state target source left
      exact WP.spec_mono (WP.spec_and (old.joinInput state target source left) ((Activation).joinInput state target source left))
        (fun _ ⟨⟨agenda, result⟩, called⟩ => ⟨⟨agenda, writes.subscription readout called⟩, result⟩)
  apply WP.spec_mono (RuntimeActivation.install_framed_spec (Activation).host.ActivationSinkInst (Activation).effects frame
    (fun state => ⟨RuntimeActivationDispatch.admitted_refl state, fun _ _ h => h, fun _ _ _ h => h⟩)
    (fun early late => ⟨RuntimeActivationDispatch.admitted_trans early.1 late.1,
      fun _ _ found => late.2.1 _ _ (early.2.1 _ _ found),
      fun _ _ _ found => early.2.2 _ _ _ (late.2.2 _ _ _ found)⟩)
    laws before target owner.key event)
  rintro _ ⟨⟨framed, stable⟩, installed⟩
  exact ⟨framed, installed, stable⟩

def Selection (plan : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (before : S) (target : Usize) (resolved : Option Usize) : Prop :=
  ∀ owner left right, (Activation).demandOf before target = some owner →
    (Activation).selected before owner resolved (.Install (.Join left right)) →
    demand readout.rootDispatch before target = some owner ∧ BothAt plan M identify owner left right

theorem Selection.of_activation {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before : S} {target : Usize} {resolved : Option Usize}
    (verified : ∀ owner left right, (Activation).demandOf before target = some owner →
      (Activation).selected before owner resolved (.Install (.Join left right)) →
      demand readout.rootDispatch before target = some owner ∧
      (∃ pattern valid, RuntimeActivation.ActivationAt plan M pattern identify valid
        (resolved.getD owner.instruction) owner.key (.Ok (.Join left right))) ∧
      ∀ effective, resolved = some effective →
        Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction effective)) :
    Selection readout plan M identify before target resolved := by
  intro owner left right read selected
  obtain ⟨named, ⟨_, _, activation⟩, backed⟩ := verified owner left right read selected
  exact ⟨named, BothAt.of_activation activation backed⟩

/-- Native activation registers the exact routed pair even when retiring
the activation fails after recording both input ports. -/
theorem ActivationWrites.dispatch (writes : ActivationWrites readout)
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (selected : Selection readout plan M identify before target resolved)
    (dispatched : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    Delta readout plan M identify before after := by
  have invoked : ∃ outcome,
      rwlog_graph.activation.service_activation (Activation).host before target resolved = .ok (outcome, after) := by
    cases resolved with
    | none =>
      obtain ⟨outcome, called, _⟩ := (Activation).dispatched before target none result after dispatched
      exact ⟨outcome, called⟩
    | some instruction =>
      obtain ⟨outcome, called, _⟩ := (Activation).dispatched before target (some instruction) result after dispatched
      exact ⟨outcome, called⟩
  obtain ⟨_, called⟩ := invoked
  have exactLayout := (Activation).service_framed_install_spec (Delta readout plan M identify)
    (Delta.refl readout plan M identify) (Delta.trans readout) before target resolved
    (fun owner event _ _ => WP.spec_mono (writes.install readout before target owner event)
      (fun _ ⟨framed, installed, stable⟩ => ⟨framed, installed, .of_stable readout stable⟩))
    (fun attached => .of_stable readout (writes.watcher readout attached))
    (fun owner event installed issued ownerAt chosen installation => by
      apply WP.spec_mono (WP.spec_and ((Activation).record issued target installed) (writes.record issued target installed))
      rintro recorded ⟨⟨_, _, layout⟩, keeps, other⟩
      refine ⟨keeps, ?_⟩
      intro node leftPort rightPort installedHere
      by_cases same : node = target
      · subst node
        rw [layout] at installedHere
        cases installed with
        | Independent => exact .inl installedHere
        | Forward _ _ => cases installedHere
        | Join leftReg rightReg =>
          obtain ⟨rfl, rfl⟩ := RuntimeActivationDispatch.Inputs.join.inj installedHere
          cases event with
          | Join lhs rhs =>
            obtain ⟨named, both⟩ := selected owner lhs rhs ownerAt chosen
            exact .inr (registered_of_install readout named both installation keeps)
          | Subscribe _ second => cases second <;> exact installation.elim
          | _ => exact installation.elim
      · exact .inl ((other node same).symm ▸ installedHere))
    (fun issued => WP.spec_mono (WP.spec_and ((Activation).retire issued) (writes.retire issued))
      (fun _ ⟨⟨_, stable, _⟩, remains⟩ => .of_stable readout
        ⟨remains, fun target left right found => by simpa only [stable] using found⟩))
  rw [called, WP.spec_ok] at exactLayout
  exact exactLayout.2.2

/-- All other native callbacks preserve the installed join layouts. Their
demand stability is shared with the Forward reader registry. -/
structure PumpWrites : Prop where
  forward : RuntimeForwardRegistry.PumpWrites readout
  activation : ActivationWrites readout
  offer : ∀ before updated next, NoNewPorts readout before (readout.offer.install before updated next)
  dispatch : ∀ before work result after, (match work with | .Activate _ | .ResumeActivation _ _ => False | _ => True) →
    service.dispatched before work result after → NoNewPorts readout before after
  retire : ∀ before owner remaining after, service.installed before owner remaining after →
    NoNewPorts readout before after
  close : ∀ before owner result after, service.checked before owner result after →
    NoNewPorts readout before after
  fail : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    NoNewPorts readout before after

theorem PumpWrites.running (writes : PumpWrites readout)
    {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {before running : S}
    {work : RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key}
    (offered : pump.offer before = .ok (.Ready work, running))
    (supported : Supported readout plan M identify before) :
    Supported readout plan M identify running := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  rw [installed]
  exact supported.step readout (.of_stable readout
    ⟨(writes.forward.offer before updated next).keeps, writes.offer before updated next⟩)

theorem PumpWrites.preserve (writes : PumpWrites readout)
    {plan later : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {before after : S}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (supported : Supported readout plan M identify before)
    (keptTape : plan.nodes.toList <+: later.nodes.toList)
    (selected : ∀ running target (resolved : Option Usize),
      pump.offer before = .ok (.Ready (match resolved with
        | none => .Activate target
        | some instruction => .ResumeActivation target instruction), running) →
      Selection readout plan M identify running target resolved) :
    Supported readout later M identify after := by
  obtain ⟨_, head, running, result, serviced, _, offered, _, ran, returned, _, _⟩ := step
  have stable {a b} (old : Supported readout plan M identify a)
      (same : RuntimeForwardRegistry.Unchanged readout.rootDispatch a b)
      (ports : NoNewPorts readout a b) : Supported readout plan M identify b :=
    old.step readout (.of_stable readout ⟨same.keeps, ports⟩)
  have active := writes.running readout offered supported
  have dispatch {sent : S} {reply : core.result.Result Effect Error}
      (called : service.dispatched running head.work reply sent) : Supported readout plan M identify sent := by
    cases work : head.work with
    | Activate target =>
      exact active.step readout (writes.activation.dispatch readout none
        (selected running target none (work ▸ offered)) (work ▸ called))
    | ResumeActivation target instruction =>
      exact active.step readout (writes.activation.dispatch readout (some instruction)
        (selected running target (some instruction) (by simpa only [work] using offered))
        (by simpa only [work] using called))
    | _ =>
      exact stable active (writes.forward.dispatch _ _ _ _ (by simp [work]) called)
        (writes.dispatch _ _ _ _ (by simp [work]) called)
  have servicedSupport : Supported readout plan M identify serviced := by
    cases ran with
    | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
      exact dispatch called
    | retired _ called _ _ installed _ checked =>
      exact stable (stable (dispatch called) (writes.forward.retire _ _ _ _ installed)
        (writes.retire _ _ _ _ installed)) (writes.forward.close _ _ _ _ checked) (writes.close _ _ _ _ checked)
  apply Supported.extend readout (plan := plan) (kept := keptTape)
  cases result with
  | Ok _ => exact returned ▸ servicedSupport
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    exact stable servicedSupport (writes.forward.fail serviced error effect after latched)
      (writes.fail serviced error effect after latched)

theorem Supported.of_no_joins {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm} {state : S}
    (vacant : ∀ target left right, readout.activation.inputs state target ≠ .join left right) :
    Supported readout plan M identify state :=
  fun target left right installed => (vacant target left right installed).elim

end Native

end RwLogVerified.RuntimePairRegistry
