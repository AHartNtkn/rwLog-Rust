import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeReduction
import RwLogVerified.RuntimeSubscription

namespace RwLogVerified.RuntimeActivationDispatch

open Aeneas Aeneas.Std Result rwlog_graph rwlog_agenda
open RuntimeActivation (Effects FramedSinkAt FramedSinkFor InstalledAt WhenOk)
open RuntimeConsume (Frame OwnedFields PublishDelta StableFields StorageAt Work)
open RuntimeProducer (ServiceView)
open RuntimeQueue (NewTickets)
open RuntimeConsume (IsKernelTicket NoKernel)
open queue (Ticketed)
open registry (Registration)
open delivery (Consumer)

abbrev Task (Job Row State Head : Type) := Work Job Row (reduction.ReductionJob State) Head
abbrev Registrations := Option Registration × Option Registration

inductive Inputs where
  | independent
  | forward (first : completion.Input) (second : Option completion.Input)
  | join (left right : completion.Input)
  | probe (input : completion.Input) (withoutCalls : Usize)

def inputOf (registration : Registration) : completion.Input :=
  ⟨registration.source, registration.reader⟩

def installedInputs (before : Inputs) : activation.Installed Registration → Inputs
  | .Independent => before
  | .Forward first second => .forward (inputOf first) (second.map inputOf)
  | .Join left right => .join (inputOf left) (inputOf right)

def installedReaders : activation.Installed Registration → Registrations
  | .Independent => (none, none)
  | .Forward first second => (some first, second)
  | .Join left right => (some left, some right)

def consumerFor (target : Usize) : activation.Route → Consumer
  | .Forward => .Forward target
  | .Transport left right => .Transport target left right
  | .Hide count => .Hide target count

def joinConsumer (target : Usize) (left : Bool) : Consumer :=
  if left then .JoinLeft target else .JoinRight target

section Storage

variable {S Job Row State Head Effect Error : Type}
variable {service : ServiceView S (Task Job Row State Head) Effect Error}
variable {pending : S → List (Ticketed (Task Job Row State Head))}
variable {first allocated : S → U64} {rows : S → List Row}

private theorem frame_trans {a b c : S} (early : Frame service pending first allocated rows a b)
    (late : Frame service pending first allocated rows b c) : Frame service pending first allocated rows a c :=
  ⟨early.1.trans late.1, late.2.trans early.2⟩

abbrev Activations (storage : StorageAt service pending) (state : S) := (storage.debt state).activations.val

def AdmittedFrame (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row)
    (before after : S) : Prop :=
  Frame service pending first allocated rows before after ∧ Activations storage before ≤ Activations storage after

def KernelAt (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row)
    (before after : S) (target : Usize) (job : Job) (enforce : Bool)
    (outcome : core.result.Result Unit Error) : Prop :=
  OwnedFields service first rows before after target ∧
  ∃ native, producer.start_kernel storage.fifo target job enforce (storage.cell before target)
    (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (native, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ∧
    WhenOk outcome (fun _ => native = .Ok ())

def PublishAt (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row)
    (before after : S) (target : Usize) (row : Row) (outcome : core.result.Result Unit Error) : Prop :=
  OwnedFields service first rows before after target ∧
  ∃ native, producer.start_publication storage.fifo target row (storage.cell before target)
    (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (native, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ∧
    WhenOk outcome (fun _ => native = .Ok ())

def ReduceAt (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row)
    (before after : S) (target : Usize) (state : State) (outcome : core.result.Result Unit Error) : Prop :=
  OwnedFields service first rows before after target ∧
  ∃ native, producer.start_reduction storage.fifo target state (storage.cell before target)
    (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (native, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ∧
    WhenOk outcome (fun _ => native = .Ok ())

theorem KernelAt.frame {storage : StorageAt service pending} {before after : S} {target : Usize}
    {job : Job} {enforce : Bool} {outcome : core.result.Result Unit Error}
    (receipt : KernelAt storage first allocated rows before after target job enforce outcome) :
    AdmittedFrame storage first allocated rows before after := by
  obtain ⟨fields, native, called, _⟩ := receipt
  refine ⟨storage.started_kernel fields called, ?_⟩
  have debt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at debt
  cases native with
  | Err _ => rw [show Activations storage after = Activations storage before by exact congrArg (fun x : Outstanding => x.activations.val) debt.2.1]
  | Ok done =>
    cases done
    rw [show Activations storage after = Activations storage before by
      have read := congrArg (fun x : Outstanding => x.activations.val) debt.1
      exact read]

theorem PublishAt.frame {storage : StorageAt service pending} {before after : S} {target : Usize}
    {row : Row} {outcome : core.result.Result Unit Error}
    (receipt : PublishAt storage first allocated rows before after target row outcome) :
    AdmittedFrame storage first allocated rows before after := by
  obtain ⟨fields, native, called, _⟩ := receipt
  refine ⟨storage.started_publication fields called, ?_⟩
  have debt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at debt
  cases native with
  | Err _ => rw [show Activations storage after = Activations storage before by exact congrArg (fun x : Outstanding => x.activations.val) debt.2.1]
  | Ok done =>
    cases done
    rw [show Activations storage after = Activations storage before by
      have read := congrArg (fun x : Outstanding => x.activations.val) debt.1
      exact read]

theorem ReduceAt.frame {storage : StorageAt service pending} {before after : S} {target : Usize}
    {state : State} {outcome : core.result.Result Unit Error}
    (receipt : ReduceAt storage first allocated rows before after target state outcome) :
    AdmittedFrame storage first allocated rows before after := by
  obtain ⟨fields, native, called, _⟩ := receipt
  refine ⟨storage.started_reduction fields called, ?_⟩
  have debt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at debt
  cases native with
  | Err _ => rw [show Activations storage after = Activations storage before by exact congrArg (fun x : Outstanding => x.activations.val) debt.2.1]
  | Ok done =>
    cases done
    rw [show Activations storage after = Activations storage before by
      have read := congrArg (fun x : Outstanding => x.activations.val) debt.1
      exact read]

/-- The subscription ports expose the checked registration receipts,
including the durable changes if a later native call fails. -/
structure RegistryPort (service : ServiceView S (Task Job Row State Head) Effect Error)
    (pending : S → List (Ticketed (Task Job Row State Head))) (first allocated : S → U64)
    (rows : S → List Row) (storage : StorageAt service pending) where
  subscribed : S → S → activation.Demand → Consumer → core.result.Result Registration Error → Prop
  probed : S → S → activation.Demand → Usize → core.result.Result Registration Error → Prop
  subscribe_steps : ∀ {before after source consumer outcome}, subscribed before after source consumer outcome →
    AdmittedFrame storage first allocated rows before after ∧
    Activations storage after ≤ Activations storage before + 1 ∧
    WhenOk outcome (fun registration => registration.consumer = consumer)
  probe_steps : ∀ {before after source target outcome}, probed before after source target outcome →
    AdmittedFrame storage first allocated rows before after ∧
    Activations storage after ≤ Activations storage before + 1 ∧
    WhenOk outcome (fun registration => registration.consumer = .Probe target)

/-- The live host validates the requested instruction before calling the
registry. After successful validation, the error mapping and physical
field writes identify the exact native registry transition. -/
structure RegistryCall {storage : StorageAt service pending}
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (before after : S) : Prop where
  known : RuntimeRegistry.At (native.mapping (native.ids before)) ((native.tables before).val.map native.demandOf)
  first : first after = first before
  rows : rows after = rows before

def RegistryPort.ofNative {storage : StorageAt service pending}
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (mapError : delivery.DeliveryError → Error) : RegistryPort service pending first allocated rows storage where
  subscribed before after demand consumer outcome :=
    (after = before ∧ ∃ error, outcome = .Err error) ∨
    RegistryCall native before after ∧ ∃ result, native.SubscribeAt before after demand consumer result ∧
      outcome = (match result with | .Err error => .Err (mapError error) | .Ok registration => .Ok registration)
  probed before after demand target outcome :=
    (after = before ∧ ∃ error, outcome = .Err error) ∨
    RegistryCall native before after ∧ ∃ result, native.ProbeAt before after demand target result ∧
      outcome = (match result with | .Err error => .Err (mapError error) | .Ok registration => .Ok registration)
  subscribe_steps := by
    intro before after source consumer outcome received
    rcases received with ⟨rfl, _, rfl⟩ | ⟨fields, result, called, rfl⟩
    · exact ⟨⟨⟨.refl, rfl⟩, le_rfl⟩, Nat.le_succ _, trivial⟩
    · obtain ⟨frame, changed, attached⟩ := native.subscribe_steps fields.known fields.first fields.rows called
      obtain ⟨lower, upper⟩ := RuntimeSubscription.Readout.ActivationDelta.bounds native changed
      refine ⟨⟨frame, lower⟩, upper, ?_⟩
      cases result with
      | Err _ => trivial
      | Ok _ => exact attached.route
  probe_steps := by
    intro before after source target outcome received
    rcases received with ⟨rfl, _, rfl⟩ | ⟨fields, result, called, rfl⟩
    · exact ⟨⟨⟨.refl, rfl⟩, le_rfl⟩, Nat.le_succ _, trivial⟩
    · obtain ⟨frame, changed, attached⟩ := native.probe_steps fields.known fields.first fields.rows called
      obtain ⟨lower, upper⟩ := RuntimeSubscription.Readout.ActivationDelta.bounds native changed
      refine ⟨⟨frame, lower⟩, upper, ?_⟩
      cases result with
      | Err _ => trivial
      | Ok _ => exact attached.1.route

/-- Field, native call, and result readouts at the live activation host. -/
structure Readout (service : ServiceView S (Task Job Row State Head) Effect Error)
    (pending : S → List (Ticketed (Task Job Row State Head))) (first allocated : S → U64)
    (rows : S → List Row) (storage : StorageAt service pending)
    (registryPort : RegistryPort service pending first allocated rows storage) where
  host : activation.ActivationHost S Registration Error
  demandOf : S → Usize → Option activation.Demand
  inputs : S → Usize → Inputs
  selected : S → activation.Demand → Option Usize → activation.Prepared → Prop
  activated : Usize → Registrations → Effect
  unitRow : S → demand.GroundKey → Row → Prop
  reductionState : Row → Option State
  equationJob : Usize → Usize → Job
  domainJob : Usize → Job
  enforce : S → Usize → Bool
  prepare : ∀ before target resolved, host.prepare_activation before target resolved ⦃ outcome =>
    WhenOk outcome fun (demand, prepared) => demandOf before target = some demand ∧
      selected before demand resolved prepared ∧ (∀ probe, prepared = .Probe probe → resolved = none) ⦄
  unit : ∀ before target key, host.ActivationSinkInst.unit before target key ⦃ (outcome, after) =>
    (after = before ∧ ∃ error, outcome = .Err error) ∨
    ∃ row, unitRow before key row ∧ match reductionState row with
      | none => PublishAt storage first allocated rows before after target row outcome
      | some state => ReduceAt storage first allocated rows before after target state outcome ⦄
  equation : ∀ before target left right, host.ActivationSinkInst.equation before target left right ⦃ (outcome, after) =>
    KernelAt storage first allocated rows before after target (equationJob left right) (enforce before target) outcome ⦄
  domain : ∀ before target term, host.ActivationSinkInst.domain before target term ⦃ (outcome, after) =>
    KernelAt storage first allocated rows before after target (domainJob term) (enforce before target) outcome ⦄
  subscribe : ∀ before target (edge : activation.Subscription), host.ActivationSinkInst.subscribe before target edge ⦃ (outcome, after) =>
    registryPort.subscribed before after edge.demand (consumerFor target edge.route) outcome ⦄
  joinInput : ∀ before target source left, host.ActivationSinkInst.join_input before target source left ⦃ (outcome, after) =>
    registryPort.subscribed before after source (joinConsumer target left) outcome ⦄
  probe : ∀ before target key selected, host.install_probe before target key selected ⦃ (outcome, after) =>
    registryPort.probed before after ⟨selected.with_call, key⟩ target outcome ∧
    WhenOk outcome (fun registration => inputs after target = .probe (inputOf registration) selected.without_calls) ⦄
  record : ∀ before target installed, host.record_inputs before target installed ⦃ after =>
    StableFields service pending first allocated rows before after ∧
    Activations storage after = Activations storage before ∧
    inputs after target = installedInputs (inputs before target) installed ⦄
  retire : ∀ before, host.retire_activation before ⦃ (outcome, after) =>
    StableFields service pending first allocated rows before after ∧ inputs after = inputs before ∧
    ∃ native, producer.retire (storage.debt before).activations = .ok (native, (storage.debt after).activations) ∧
      WhenOk outcome (fun _ => native = .Ok ()) ⦄
  dispatched : ∀ before target resolved result after,
    service.dispatched before (match resolved with | none => .Activate target | some instruction => .ResumeActivation target instruction) result after →
    ∃ observed, activation.service_activation host before target resolved = .ok (observed, after) ∧
      result = match observed with | .Ok registrations => .Ok (activated target registrations) | .Err error => .Err error


variable {storage : StorageAt service pending}
  {registryPort : RegistryPort service pending first allocated rows storage}

def Readout.UnitAt (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (key : demand.GroundKey) (after : S) (outcome : core.result.Result Unit Error) : Prop :=
  ∃ row, readout.unitRow before key row ∧ match readout.reductionState row with
    | none => PublishAt storage first allocated rows before after target row outcome
    | some state => ReduceAt storage first allocated rows before after target state outcome

def Readout.effects (readout : Readout service pending first allocated rows storage registryPort) : Effects S Registration where
  unit before target key after := readout.UnitAt before target key after (.Ok ())
  equation before target left right after :=
    KernelAt storage first allocated rows before after target (readout.equationJob left right)
      (readout.enforce before target) (.Ok ())
  domain before target term after :=
    KernelAt storage first allocated rows before after target (readout.domainJob term)
      (readout.enforce before target) (.Ok ())
  subscribe before target edge registration after :=
    registryPort.subscribed before after edge.demand (consumerFor target edge.route) (.Ok registration)
  joinInput before target source left registration after :=
    registryPort.subscribed before after source (joinConsumer target left) (.Ok registration)

theorem admitted_refl (state : S) : AdmittedFrame storage first allocated rows state state :=
  ⟨⟨.refl, rfl⟩, le_rfl⟩

theorem admitted_trans {a b c : S} (early : AdmittedFrame storage first allocated rows a b)
    (late : AdmittedFrame storage first allocated rows b c) : AdmittedFrame storage first allocated rows a c :=
  ⟨frame_trans early.1 late.1, early.2.trans late.2⟩

theorem Readout.install_laws (readout : Readout service pending first allocated rows storage registryPort) :
    FramedSinkAt readout.host.ActivationSinkInst readout.effects (AdmittedFrame storage first allocated rows) := by
  constructor
  · intro before target key
    refine WP.spec_mono (readout.unit before target key) ?_
    rintro ⟨outcome, after⟩ (⟨rfl, error, rfl⟩ | good)
    · exact ⟨admitted_refl _, trivial⟩
    · have receipt : readout.UnitAt before target key after outcome := good
      obtain ⟨row, _, submitted⟩ := good
      have framed : AdmittedFrame storage first allocated rows before after := by
        cases selected : readout.reductionState row with
        | none => exact PublishAt.frame (by simpa only [selected] using submitted)
        | some state => exact ReduceAt.frame (state := state) (by simpa only [selected] using submitted)
      refine ⟨framed, ?_⟩
      cases outcome with
      | Err _ => trivial
      | Ok done => cases done; exact receipt
  · intro before target left right
    apply WP.spec_mono (readout.equation before target left right)
    rintro ⟨outcome, after⟩ receipt
    refine ⟨KernelAt.frame receipt, ?_⟩
    cases outcome with
    | Err _ => trivial
    | Ok done => cases done; exact receipt
  · intro before target term
    apply WP.spec_mono (readout.domain before target term)
    rintro ⟨outcome, after⟩ receipt
    refine ⟨KernelAt.frame receipt, ?_⟩
    cases outcome with
    | Err _ => trivial
    | Ok done => cases done; exact receipt
  · intro before target edge
    apply WP.spec_mono (readout.subscribe before target edge)
    rintro ⟨outcome, after⟩ receipt
    refine ⟨(registryPort.subscribe_steps receipt).1, ?_⟩
    cases outcome with
    | Err _ => trivial
    | Ok _ => exact receipt
  · intro before target source left
    apply WP.spec_mono (readout.joinInput before target source left)
    rintro ⟨outcome, after⟩ receipt
    refine ⟨(registryPort.subscribe_steps receipt).1, ?_⟩
    cases outcome with
    | Err _ => trivial
    | Ok _ => exact receipt

private theorem Readout.install_unit_framed_spec (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (key : demand.GroundKey) (event : activation.Activation)
    (extra : S → S → Prop) (refl : ∀ state, extra state state)
    (trans : ∀ {prior middle final}, extra prior middle → extra middle final → extra prior final)
    (unit : ∀ {after outcome}, event = .Unit → readout.UnitAt before target key after outcome → extra before after)
    (kernel : ∀ {after job outcome},
      KernelAt storage first allocated rows before after target job (readout.enforce before target) outcome →
        extra before after)
    (subscribed : ∀ {prior after source consumer outcome},
      registryPort.subscribed prior after source consumer outcome → extra prior after) :
    activation.install readout.host.ActivationSinkInst before target key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows before after ∧
      WhenOk outcome (fun installed => InstalledAt readout.effects before target key event installed after) ∧
      extra before after ⦄ := by
  let frame := fun a b => AdmittedFrame storage first allocated rows a b ∧ extra a b
  have old := readout.install_laws
  have laws : FramedSinkFor readout.host.ActivationSinkInst readout.effects frame before target key event := by
    constructor
    · intro chosen
      refine WP.spec_mono (WP.spec_and (old.unit before target key) (readout.unit before target key)) ?_
      rintro ⟨outcome, after⟩ ⟨⟨framed, installed⟩, failure | sent⟩
      · rw [failure.1]
        exact ⟨⟨failure.1 ▸ framed, refl before⟩, failure.1 ▸ installed⟩
      · exact ⟨⟨framed, unit chosen sent⟩, installed⟩
    · intro left right _
      refine WP.spec_mono (WP.spec_and (old.equation before target left right) (readout.equation before target left right)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, kernel sent⟩, installed⟩
    · intro term _
      refine WP.spec_mono (WP.spec_and (old.domain before target term) (readout.domain before target term)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, kernel sent⟩, installed⟩
    · intro state edge _
      refine WP.spec_mono (WP.spec_and (old.subscribe state target edge) (readout.subscribe state target edge)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, subscribed sent⟩, installed⟩
    · intro state source left
      refine WP.spec_mono (WP.spec_and (old.joinInput state target source left)
        (readout.joinInput state target source left)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, subscribed sent⟩, installed⟩
  refine WP.spec_mono (RuntimeActivation.install_framed_for_spec readout.host.ActivationSinkInst readout.effects frame
    (fun state => ⟨admitted_refl state, refl state⟩)
    (fun first last => ⟨admitted_trans first.1 last.1, trans first.2 last.2⟩)
    before target key event laws) ?_
  rintro _ ⟨⟨framed, queued⟩, installed⟩
  exact ⟨framed, installed, queued⟩

private theorem Readout.install_publications_spec (readout : Readout service pending first allocated rows storage registryPort)
    (subscribePublications : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome →
        PublishDelta (pending before) (pending after) (fun _ _ => False))
    (before : S) (target : Usize) (key : demand.GroundKey) (event : activation.Activation)
    (permits : Usize → Row → Prop)
    (unitPermits : ∀ row, event = .Unit → readout.unitRow before key row →
      readout.reductionState row = none → permits target row) :
    activation.install readout.host.ActivationSinkInst before target key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows before after ∧
      WhenOk outcome (fun installed => InstalledAt readout.effects before target key event installed after) ∧
      PublishDelta (pending before) (pending after) permits ⦄ := by
  refine readout.install_unit_framed_spec before target key event
    (fun a b => PublishDelta (pending a) (pending b) permits)
    (fun _ => .stable rfl) PublishDelta.trans ?_ ?_
    (fun sent => (subscribePublications sent).mono (fun _ _ impossible => impossible.elim))
  · intro after outcome selected sent
    obtain ⟨row, made, submitted⟩ := sent
    cases chosen : readout.reductionState row with
    | none =>
      simp only [chosen] at submitted
      obtain ⟨_, _, called, _⟩ := submitted
      exact storage.publication_delta called (unitPermits row selected made chosen)
    | some state =>
      simp only [chosen] at submitted
      obtain ⟨_, _, called, _⟩ := submitted
      exact storage.reduction_publish_delta called
  · rintro _ _ _ ⟨_, _, called, _⟩
    exact storage.kernel_publish_delta called

/-- Successful effects include the selected demand and exact registration
layout. Ordinary installations pay one activation at retirement. Opening
a probe leaves that activation's charge in place. -/
def Readout.ServiceAt (readout : Readout service pending first allocated rows storage registryPort)
    (before after : S) (target : Usize) (resolved : Option Usize) (registrations : Registrations) : Prop :=
  ∃ demand prepared, readout.demandOf before target = some demand ∧ readout.selected before demand resolved prepared ∧
    match prepared with
    | .Probe probe => resolved = none ∧ Activations storage before ≤ Activations storage after ∧
      Activations storage after ≤ Activations storage before + 1 ∧ ∃ registration, registrations = (some registration, none) ∧
        registryPort.probed before after ⟨probe.with_call, demand.key⟩ target (.Ok registration) ∧
        readout.inputs after target = .probe (inputOf registration) probe.without_calls
    | .Install event => ∃ installed issued recorded,
      registrations = installedReaders installed ∧
      InstalledAt readout.effects before target demand.key event installed issued ∧
      Activations storage before ≤ Activations storage issued ∧
      Activations storage recorded = Activations storage issued ∧
      Activations storage after + 1 = Activations storage recorded ∧
      readout.inputs after target = installedInputs (readout.inputs issued target) installed ∧
      pending after = pending issued

theorem Readout.service_framed_install_spec (readout : Readout service pending first allocated rows storage registryPort)
    (extra : S → S → Prop)
    (refl : ∀ a, extra a a)
    (trans : ∀ {a b c}, extra a b → extra b c → extra a c)
    (before : S) (target : Usize) (resolved : Option Usize)
    (installFrame : ∀ demand event,
      readout.demandOf before target = some demand →
      readout.selected before demand resolved (.Install event) →
      activation.install readout.host.ActivationSinkInst before target demand.key event ⦃ (outcome, after) =>
        AdmittedFrame storage first allocated rows before after ∧
        WhenOk outcome (fun installed => InstalledAt readout.effects before target demand.key event installed after) ∧
        extra before after ⦄)
    (probeFrame : ∀ {after} {demand : activation.Demand} {probe : open_calls.CompletionProbe} {outcome},
      registryPort.probed before after ⟨probe.with_call, demand.key⟩ target outcome → extra before after)
    (recordFrame : ∀ demand event installed issued,
      readout.demandOf before target = some demand →
      readout.selected before demand resolved (.Install event) →
      InstalledAt readout.effects before target demand.key event installed issued →
      readout.host.record_inputs issued target installed ⦃ extra issued ⦄)
    (retireFrame : ∀ state, readout.host.retire_activation state ⦃ out => extra state out.2 ⦄) :
    activation.service_activation readout.host before target resolved ⦃ (outcome, after) =>
      Frame service pending first allocated rows before after ∧
        WhenOk outcome (readout.ServiceAt before after target resolved) ∧ extra before after ⦄ := by
  unfold activation.service_activation
  step with readout.prepare before target resolved as ⟨prepared, selected⟩
  cases prepared with
  | Err _ =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, WhenOk]
      using And.intro (admitted_refl (storage := storage) (first := first) (allocated := allocated) (rows := rows) before).1.1
        (refl before)
  | Ok selection =>
    obtain ⟨demand, prepared⟩ := selection
    obtain ⟨readDemand, exactSelection, freshOnly⟩ := selected
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases prepared with
    | Probe selected =>
      step with readout.probe before target demand.key selected as ⟨outcome, after, receipt, layout⟩
      obtain ⟨framed, newDebt, _⟩ := registryPort.probe_steps receipt
      cases outcome with
      | Err _ =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, WhenOk] using And.intro framed.1 (probeFrame (demand := demand) receipt)
      | Ok registration =>
        simp only [Std.bind_ok, WP.spec_ok, WhenOk]
        have correct : readout.ServiceAt before after target resolved (some registration, none) :=
          ⟨demand, .Probe selected, readDemand, exactSelection, freshOnly selected rfl,
            framed.2, newDebt, registration, rfl, receipt, layout⟩
        exact ⟨framed.1.1, framed.1.2, correct, probeFrame (demand := demand) receipt⟩
    | Install event =>
      step with installFrame demand event readDemand exactSelection as ⟨outcome, issued, framed, exactInstall, queued⟩
      cases outcome with
      | Err _ =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, WhenOk] using And.intro framed.1 queued
      | Ok installed =>
        simp only [Std.bind_ok]
        step with WP.spec_and (readout.record issued target installed) (recordFrame demand event installed issued readDemand exactSelection exactInstall)
          as ⟨recorded, sameFields, sameDebt, layout, recordExtra⟩
        step with WP.spec_and (readout.retire recorded) (retireFrame recorded)
          as ⟨outcome, after, retiredFields, stableInputs, native, retired, sameResult, retireExtra⟩
        have carried := frame_trans (frame_trans framed.1 sameFields.frame) retiredFields.frame
        have queuedAfter := trans (trans queued recordExtra) retireExtra
        cases outcome with
        | Err _ =>
          simpa [core.convert.FromSame.from,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, WhenOk] using And.intro carried queuedAfter
        | Ok done =>
          cases done
          have paid := RuntimeProducer.retire_spec (storage.debt recorded).activations
          have ok : native = .Ok () := sameResult
          rw [retired, ok, WP.spec_ok] at paid
          have correct : readout.ServiceAt before after target resolved (installedReaders installed) :=
            ⟨demand, .Install event, readDemand, exactSelection, installed, issued, recorded,
              rfl, exactInstall, framed.2, sameDebt, paid, by rw [stableInputs, layout],
              retiredFields.pending.trans sameFields.pending⟩
          cases installed <;> simpa [Std.bind_ok, WP.spec_ok, WhenOk, installedReaders] using And.intro carried (And.intro correct queuedAfter)

theorem Readout.service_framed_spec (readout : Readout service pending first allocated rows storage registryPort)
    (extra : S → S → Prop)
    (refl : ∀ a, extra a a)
    (trans : ∀ {a b c}, extra a b → extra b c → extra a c)
    (before : S) (target : Usize) (resolved : Option Usize)
    (installFrame : ∀ demand event,
      readout.demandOf before target = some demand →
      readout.selected before demand resolved (.Install event) →
      activation.install readout.host.ActivationSinkInst before target demand.key event ⦃ (outcome, after) =>
        AdmittedFrame storage first allocated rows before after ∧
        WhenOk outcome (fun installed => InstalledAt readout.effects before target demand.key event installed after) ∧
        extra before after ⦄)
    (probeFrame : ∀ {after} {demand : activation.Demand} {probe : open_calls.CompletionProbe} {outcome},
      registryPort.probed before after ⟨probe.with_call, demand.key⟩ target outcome → extra before after)
    (recordFrame : ∀ state installed, readout.host.record_inputs state target installed ⦃ extra state ⦄)
    (retireFrame : ∀ state, readout.host.retire_activation state ⦃ out => extra state out.2 ⦄) :
    activation.service_activation readout.host before target resolved ⦃ (outcome, after) =>
      Frame service pending first allocated rows before after ∧
        WhenOk outcome (readout.ServiceAt before after target resolved) ∧ extra before after ⦄ :=
  readout.service_framed_install_spec extra refl trans before target resolved installFrame probeFrame
    (fun _ _ installed state _ _ _ => recordFrame state installed) retireFrame

theorem Readout.service_spec (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (resolved : Option Usize) :
    activation.service_activation readout.host before target resolved ⦃ (outcome, after) =>
      Frame service pending first allocated rows before after ∧
      WhenOk outcome (readout.ServiceAt before after target resolved) ⦄ := by
  refine WP.spec_mono (readout.service_framed_spec (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
    before target resolved ?_ (fun _ => trivial)
    (fun state installed => WP.spec_mono (readout.record state target installed) (fun _ _ => trivial))
    (fun state => WP.spec_mono (readout.retire state) (fun _ _ => trivial))) ?_
  · intro demand event _ _
    exact WP.spec_mono (RuntimeActivation.install_framed_spec readout.host.ActivationSinkInst readout.effects
      (AdmittedFrame storage first allocated rows) admitted_refl admitted_trans readout.install_laws
      before target demand.key event) (fun _ receipt => ⟨receipt.1, receipt.2, trivial⟩)
  · exact fun _ receipt => ⟨receipt.1, receipt.2.1⟩

/-- The two activation tickets use the same native controller. Its actual
dispatcher result retains the registration list for the selected table. -/
theorem Readout.dispatch_spec (readout : Readout service pending first allocated rows storage registryPort)
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (ran : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    Frame service pending first allocated rows before after ∧
    WhenOk result (fun effect => ∃ registrations, effect = readout.activated target registrations ∧
      readout.ServiceAt before after target resolved registrations) := by
  obtain ⟨observed, called, reported⟩ := readout.dispatched before target resolved result after ran
  have receipt := readout.service_spec before target resolved
  rw [called, WP.spec_ok] at receipt
  refine ⟨receipt.1, ?_⟩
  cases observed with
  | Err error => rw [reported]; trivial
  | Ok registrations =>
    rw [reported]
    exact ⟨registrations, rfl, receipt.2⟩

theorem Readout.activation_steps (readout : Readout service pending first allocated rows storage registryPort)
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (ran : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    Frame service pending first allocated rows before after :=
  (readout.dispatch_spec resolved ran).1


/-- A new publication from activation comes from the selected unit and
uses the row constructed for the current demand's key. -/
def Readout.PublicationOrigin (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (resolved : Option Usize) (table : Usize) (row : Row) : Prop :=
  table = target ∧ ∃ demand, readout.demandOf before target = some demand ∧
    readout.selected before demand resolved (.Install .Unit) ∧ readout.unitRow before demand.key row ∧
    readout.reductionState row = none

/-- The publication stays queued even if a later step of activation fails. -/
theorem Readout.activation_publications (readout : Readout service pending first allocated rows storage registryPort)
    (subscribePublications : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome →
        PublishDelta (pending before) (pending after) (fun _ _ => False))
    (probePublications : ∀ {before after source target outcome},
      registryPort.probed before after source target outcome →
        PublishDelta (pending before) (pending after) (fun _ _ => False))
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (ran : service.dispatched before (match resolved with
      | none => .Activate target | some instruction => .ResumeActivation target instruction) result after) :
    PublishDelta (pending before) (pending after) (readout.PublicationOrigin before target resolved) := by
  obtain ⟨_, called, _⟩ := readout.dispatched before target resolved result after ran
  have exactOutcome := readout.service_framed_spec
    (fun a b => PublishDelta (pending a) (pending b) (readout.PublicationOrigin before target resolved))
    (fun _ => PublishDelta.stable rfl) PublishDelta.trans before target resolved
    (fun demand event found chosen =>
      readout.install_publications_spec subscribePublications before target demand.key event
        (readout.PublicationOrigin before target resolved) (fun row unit made direct =>
          ⟨rfl, demand, found, unit ▸ chosen, made, direct⟩))
    (fun receipt => (probePublications receipt).mono (fun _ _ impossible => False.elim impossible))
    (fun state installed => WP.spec_mono (readout.record state target installed)
      (fun _ fields => PublishDelta.stable fields.1.pending))
    (fun state => WP.spec_mono (readout.retire state) (fun _ fields => PublishDelta.stable fields.1.pending))
  rw [called, WP.spec_ok] at exactOutcome
  exact exactOutcome.2.2

/-- Direct admission uses the current allocation frontier both as the
ticket number and as the new kernel job's identity. -/
theorem KernelAt.tickets {storage : StorageAt service pending} {before after : S} {target : Usize}
    {job : Job} {enforce : Bool} {outcome : core.result.Result Unit Error}
    (receipt : KernelAt storage first allocated rows before after target job enforce outcome) :
    NewTickets (pending before) (pending after)
      (· = ⟨allocated before, .Kernel target (allocated before) job enforce⟩) := by
  obtain ⟨_, result, called, _⟩ := receipt
  have effect := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at effect
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using effect.2.2.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using effect.2.2.1.2.1) rfl

private theorem PublishAt.no_kernels {storage : StorageAt service pending} {before after : S} {target : Usize}
    {row : Row} {outcome : core.result.Result Unit Error}
    (receipt : PublishAt storage first allocated rows before after target row outcome) :
    NoKernel (pending before) (pending after) := by
  obtain ⟨_, result, called, _⟩ := receipt
  have effect := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at effect
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using effect.2.2.1)
  | Ok done =>
    cases done
    refine .append (by simpa only [storage.aligned] using effect.2.2.1.2.1) ?_
    rintro ⟨_, _, _, _, impossible⟩
    cases impossible

private theorem ReduceAt.no_kernels {storage : StorageAt service pending} {before after : S} {target : Usize}
    {state : State} {outcome : core.result.Result Unit Error}
    (receipt : ReduceAt storage first allocated rows before after target state outcome) :
    NoKernel (pending before) (pending after) := by
  obtain ⟨_, result, called, _⟩ := receipt
  have effect := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at effect
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using effect.2.2.1)
  | Ok done =>
    cases done
    refine .append (by simpa only [storage.aligned] using effect.2.2.1.2.1) ?_
    rintro ⟨_, _, _, _, impossible⟩
    cases impossible

theorem RegistryPort.ofNative_subscribe_no_kernels
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (mapError : delivery.DeliveryError → Error) {before after : S} {source : activation.Demand}
    {consumer : Consumer} {outcome : core.result.Result Registration Error}
    (received : (RegistryPort.ofNative native mapError).subscribed before after source consumer outcome) :
    NoKernel (pending before) (pending after) := by
  rcases received with ⟨rfl, _, _⟩ | ⟨fields, result, called, _⟩
  · exact .stable rfl
  · exact native.subscribe_no_kernels fields.known fields.first fields.rows called

theorem RegistryPort.ofNative_probe_no_kernels
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (mapError : delivery.DeliveryError → Error) {before after : S} {source : activation.Demand}
    {target : Usize} {outcome : core.result.Result Registration Error}
    (received : (RegistryPort.ofNative native mapError).probed before after source target outcome) :
    NoKernel (pending before) (pending after) := by
  rcases received with ⟨rfl, _, _⟩ | ⟨fields, result, called, _⟩
  · exact .stable rfl
  · exact native.probe_no_kernels fields.known fields.first fields.rows called

def Readout.PrimitiveKernelAt (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (event : activation.Activation)
    (ticket : Ticketed (Task Job Row State Head)) : Prop :=
  match event with
  | .Equation left right => ticket = ⟨allocated before,
      .Kernel target (allocated before) (readout.equationJob left right) (readout.enforce before target)⟩
  | .Domain term => ticket = ⟨allocated before,
      .Kernel target (allocated before) (readout.domainJob term) (readout.enforce before target)⟩
  | _ => False

private theorem Readout.install_primitive_kernel_tickets
    (readout : Readout service pending first allocated rows storage registryPort)
    (subscribeNoKernels : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome → NoKernel (pending before) (pending after))
    (before : S) (target : Usize) (key : demand.GroundKey) (event : activation.Activation)
    (permits : Ticketed (Task Job Row State Head) → Prop)
    (selected : ∀ ticket, readout.PrimitiveKernelAt before target event ticket → permits ticket) :
    activation.install readout.host.ActivationSinkInst before target key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows before after ∧
      WhenOk outcome (fun installed => InstalledAt readout.effects before target key event installed after) ∧
      NewTickets (pending before) (pending after) (fun ticket => IsKernelTicket ticket → permits ticket) ⦄ := by
  let frame := fun a b => AdmittedFrame storage first allocated rows a b ∧
    NewTickets (pending a) (pending b) (fun ticket => IsKernelTicket ticket → permits ticket)
  have old := readout.install_laws
  have laws : FramedSinkFor readout.host.ActivationSinkInst readout.effects frame before target key event := by
    constructor
    · intro _
      refine WP.spec_mono (WP.spec_and (old.unit before target key) (readout.unit before target key)) ?_
      rintro ⟨outcome, after⟩ ⟨⟨framed, installed⟩, failure | sent⟩
      · exact ⟨⟨framed, .stable (congrArg pending failure.1)⟩, installed⟩
      · obtain ⟨row, _, submitted⟩ := sent
        have noKernel : NoKernel (pending before) (pending after) := by
          cases chosen : readout.reductionState row with
          | none => exact PublishAt.no_kernels (row := row) (by simpa only [chosen] using submitted)
          | some state => exact ReduceAt.no_kernels (state := state) (by simpa only [chosen] using submitted)
        exact ⟨⟨framed, noKernel.mono (fun _ no fresh => (no fresh).elim)⟩, installed⟩
    · intro left right eventAt
      refine WP.spec_mono (WP.spec_and (old.equation before target left right) (readout.equation before target left right)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      refine ⟨⟨framed, sent.tickets.mono (fun ticket actual _ => selected ticket ?_)⟩, installed⟩
      rw [eventAt]
      exact actual
    · intro term eventAt
      refine WP.spec_mono (WP.spec_and (old.domain before target term) (readout.domain before target term)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      refine ⟨⟨framed, sent.tickets.mono (fun ticket actual _ => selected ticket ?_)⟩, installed⟩
      rw [eventAt]
      exact actual
    · intro state edge _
      refine WP.spec_mono (WP.spec_and (old.subscribe state target edge) (readout.subscribe state target edge)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, (subscribeNoKernels sent).mono (fun _ no fresh => (no fresh).elim)⟩, installed⟩
    · intro state source left
      refine WP.spec_mono (WP.spec_and (old.joinInput state target source left)
        (readout.joinInput state target source left)) ?_
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, (subscribeNoKernels sent).mono (fun _ no fresh => (no fresh).elim)⟩, installed⟩
  refine WP.spec_mono (RuntimeActivation.install_framed_for_spec readout.host.ActivationSinkInst readout.effects frame
    (fun state => ⟨admitted_refl state, .stable rfl⟩)
    (fun first last => ⟨admitted_trans first.1 last.1, first.2.trans last.2⟩)
    before target key event laws) ?_
  rintro _ ⟨⟨framed, queued⟩, installed⟩
  exact ⟨framed, installed, queued⟩

/-- An activation's new kernel ticket carries the job built for the
actual selected equation or domain event. -/
def Readout.PrimitiveKernelOrigin (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (resolved : Option Usize) (ticket : Ticketed (Task Job Row State Head)) : Prop :=
  ∃ demand event, readout.demandOf before target = some demand ∧
    readout.selected before demand resolved (.Install event) ∧ readout.PrimitiveKernelAt before target event ticket

/-- A native activation admits only the selected primitive kernel ticket,
including on an error after the admission. -/
theorem Readout.activation_kernel_tickets (readout : Readout service pending first allocated rows storage registryPort)
    (subscribeNoKernels : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome → NoKernel (pending before) (pending after))
    (probeNoKernels : ∀ {before after source target outcome},
      registryPort.probed before after source target outcome → NoKernel (pending before) (pending after))
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (ran : service.dispatched before (match resolved with
      | none => .Activate target | some instruction => .ResumeActivation target instruction) result after) :
    NewTickets (pending before) (pending after)
      (fun ticket => IsKernelTicket ticket → readout.PrimitiveKernelOrigin before target resolved ticket) := by
  obtain ⟨_, called, _⟩ := readout.dispatched before target resolved result after ran
  have exactOutcome := readout.service_framed_spec
    (fun a b => NewTickets (pending a) (pending b)
      (fun ticket => IsKernelTicket ticket → readout.PrimitiveKernelOrigin before target resolved ticket))
    (fun _ => NewTickets.stable rfl) NewTickets.trans before target resolved
    (fun demand event found chosen =>
      readout.install_primitive_kernel_tickets subscribeNoKernels before target demand.key event
        (readout.PrimitiveKernelOrigin before target resolved)
        (fun _ exactTicket => ⟨demand, event, found, chosen, exactTicket⟩))
    (fun receipt => (probeNoKernels receipt).mono (fun _ no fresh => (no fresh).elim))
    (fun state installed => WP.spec_mono (readout.record state target installed)
      (fun _ fields => NewTickets.stable fields.1.pending))
    (fun state => WP.spec_mono (readout.retire state) (fun _ fields => NewTickets.stable fields.1.pending))
  rw [called, WP.spec_ok] at exactOutcome
  exact exactOutcome.2.2

open RuntimeConsume (IsReductionTicket NoReduction ReductionDelta)

theorem RegistryPort.ofNative_subscribe_no_reductions
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (mapError : delivery.DeliveryError → Error) {before after : S} {source : activation.Demand}
    {consumer : Consumer} {outcome : core.result.Result Registration Error}
    (received : (RegistryPort.ofNative native mapError).subscribed before after source consumer outcome) :
    NoReduction (pending before) (pending after) := by
  rcases received with ⟨rfl, _, _⟩ | ⟨fields, _, called, _⟩
  · exact .stable rfl
  · exact native.subscribe_no_reductions fields.known fields.first fields.rows called

theorem RegistryPort.ofNative_probe_no_reductions
    (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
    (mapError : delivery.DeliveryError → Error) {before after : S} {source : activation.Demand}
    {target : Usize} {outcome : core.result.Result Registration Error}
    (received : (RegistryPort.ofNative native mapError).probed before after source target outcome) :
    NoReduction (pending before) (pending after) := by
  rcases received with ⟨rfl, _, _⟩ | ⟨fields, _, called, _⟩
  · exact .stable rfl
  · exact native.probe_no_reductions fields.known fields.first fields.rows called

private theorem PublishAt.no_reductions {storage : StorageAt service pending} {before after : S} {target : Usize}
    {row : Row} {outcome : core.result.Result Unit Error}
    (receipt : PublishAt storage first allocated rows before after target row outcome) :
    NoReduction (pending before) (pending after) := by
  obtain ⟨_, result, called, _⟩ := receipt
  have effect := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at effect
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using effect.2.2.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using effect.2.2.1.2.1) (by simp [IsReductionTicket])

/-- The selected unit's starting reduction uses the actual ground row
and the allocation frontier from before installation. -/
def Readout.UnitReductionOrigin (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (resolved : Option Usize) (ticket : Ticketed (Task Job Row State Head)) : Prop :=
  ∃ demand row state issued,
    readout.demandOf before target = some demand ∧
    readout.selected before demand resolved (.Install .Unit) ∧
    readout.unitRow before demand.key row ∧ readout.reductionState row = some state ∧
    producer.start_reduction storage.fifo target state (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (.Ok (), storage.cell issued target, storage.debt issued, storage.storage issued,
          storage.probe issued, allocated issued) ∧
    ticket = ⟨allocated before, .Reduce target ⟨allocated before, state⟩⟩ ∧
    pending issued = pending before ++ [ticket]

private theorem Readout.install_reduction_tickets
    (readout : Readout service pending first allocated rows storage registryPort)
    (subscribeNoReductions : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome → NoReduction (pending before) (pending after))
    (before : S) (target : Usize) (resolved : Option Usize) (demand : activation.Demand)
    (event : activation.Activation) (found : readout.demandOf before target = some demand)
    (selected : readout.selected before demand resolved (.Install event)) :
    activation.install readout.host.ActivationSinkInst before target demand.key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows before after ∧
      WhenOk outcome (fun installed => InstalledAt readout.effects before target demand.key event installed after) ∧
      ReductionDelta (pending before) (pending after) (readout.UnitReductionOrigin before target resolved) ⦄ := by
  refine readout.install_unit_framed_spec before target demand.key event
    (fun a b => ReductionDelta (pending a) (pending b) (readout.UnitReductionOrigin before target resolved))
    (fun _ => .stable rfl) NewTickets.trans ?_ ?_
    (fun sent => (subscribeNoReductions sent).mono (fun _ absent reduce => (absent reduce).elim))
  · rintro issued outcome unit ⟨row, made, submitted⟩
    cases chosen : readout.reductionState row with
    | none =>
      simp only [chosen] at submitted
      exact (submitted.no_reductions (row := row)).mono (fun _ absent reduce => (absent reduce).elim)
    | some state =>
      simp only [chosen] at submitted
      obtain ⟨_, result, called, _⟩ := submitted
      have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
        target state (storage.cell before target) (storage.debt before) (storage.storage before)
        (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        have written := storage.aligned before ▸ storage.aligned issued ▸ receipt.2.2.1.2.1
        exact .append written (fun _ => ⟨demand, row, state, issued, found, unit ▸ selected,
          made, chosen, called, rfl, written⟩)
  · intro _ _ _ sent
    exact sent.tickets.mono (by rintro _ rfl; simp [IsReductionTicket])

/-- A fresh activation reduction comes from its exact unit installation,
including when a subsequent native callback returns an error. -/
theorem Readout.activation_reduction_tickets (readout : Readout service pending first allocated rows storage registryPort)
    (subscribeNoReductions : ∀ {before after source consumer outcome},
      registryPort.subscribed before after source consumer outcome → NoReduction (pending before) (pending after))
    (probeNoReductions : ∀ {before after source target outcome},
      registryPort.probed before after source target outcome → NoReduction (pending before) (pending after))
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (ran : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    ReductionDelta (pending before) (pending after) (readout.UnitReductionOrigin before target resolved) := by
  obtain ⟨_, called, _⟩ := readout.dispatched before target resolved result after ran
  have exactOutcome := readout.service_framed_spec
    (fun a b => ReductionDelta (pending a) (pending b) (readout.UnitReductionOrigin before target resolved))
    (fun _ => .stable rfl) NewTickets.trans before target resolved
    (fun demand event found chosen =>
      readout.install_reduction_tickets subscribeNoReductions before target resolved demand event found chosen)
    (fun receipt => (probeNoReductions receipt).mono (fun _ absent reduce => (absent reduce).elim))
    (fun state installed => WP.spec_mono (readout.record state target installed)
      (fun _ fields => .stable fields.1.pending))
    (fun state => WP.spec_mono (readout.retire state) (fun _ fields => .stable fields.1.pending))
  rw [called, WP.spec_ok] at exactOutcome
  exact exactOutcome.2.2

/-- The unit callback seeds a fresh publication or reduction using the
row actually assembled for the demand. Both carry the exact physical
admission and use its allocation frontier as logical job ID. -/
inductive Readout.UnitSeed (readout : Readout service pending first allocated rows storage registryPort)
    (before : S) (target : Usize) (key : demand.GroundKey) : Ticketed (Task Job Row State Head) → Prop where
  | publish {issued : S} {row : Row} :
      readout.unitRow before key row → readout.reductionState row = none →
      producer.start_publication storage.fifo target row (storage.cell before target)
        (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
          .ok (.Ok (), storage.cell issued target, storage.debt issued, storage.storage issued,
            storage.probe issued, allocated issued) →
      UnitSeed readout before target key ⟨allocated before, .Publish target ⟨allocated before, row, 0#usize, .Width⟩⟩
  | reduce {issued : S} {row : Row} {state : State} :
      readout.unitRow before key row → readout.reductionState row = some state →
      producer.start_reduction storage.fifo target state (storage.cell before target)
        (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
          .ok (.Ok (), storage.cell issued target, storage.debt issued, storage.storage issued,
            storage.probe issued, allocated issued) →
      UnitSeed readout before target key ⟨allocated before, .Reduce target ⟨allocated before, state⟩⟩

theorem Readout.UnitAt.queued {readout : Readout service pending first allocated rows storage registryPort}
    {before issued : S} {target : Usize} {key : demand.GroundKey}
    (installed : readout.UnitAt before target key issued (.Ok ())) :
    ∃ ticket ∈ pending issued, readout.UnitSeed before target key ticket := by
  obtain ⟨row, made, routed⟩ := installed
  cases chosen : readout.reductionState row with
  | none =>
    simp only [chosen] at routed
    obtain ⟨_, native, called, succeeded⟩ := routed
    change native = .Ok () at succeeded
    subst native
    have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
      target row (storage.cell before target) (storage.debt before) (storage.storage before)
      (storage.probe before) (allocated before)
    rw [called, WP.spec_ok] at receipt
    refine ⟨_, ?_, .publish made chosen called⟩
    have waiting := storage.aligned before ▸ storage.aligned issued ▸ receipt.2.2.1.2.1
    rw [waiting]
    exact List.mem_append_right _ List.mem_cons_self
  | some state =>
    simp only [chosen] at routed
    obtain ⟨_, native, called, succeeded⟩ := routed
    change native = .Ok () at succeeded
    subst native
    have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
      target state (storage.cell before target) (storage.debt before) (storage.storage before)
      (storage.probe before) (allocated before)
    rw [called, WP.spec_ok] at receipt
    refine ⟨_, ?_, .reduce made chosen called⟩
    have waiting := storage.aligned before ▸ storage.aligned issued ▸ receipt.2.2.1.2.1
    rw [waiting]
    exact List.mem_append_right _ List.mem_cons_self

theorem KernelAt.queued {storage : StorageAt service pending} {before issued : S} {target : Usize}
    {job : Job} {enforce : Bool}
    (installed : KernelAt storage first allocated rows before issued target job enforce (.Ok ())) :
    (⟨allocated before, .Kernel target (allocated before) job enforce⟩ : Ticketed _) ∈ pending issued := by
  obtain ⟨_, native, called, succeeded⟩ := installed
  change native = .Ok () at succeeded
  subst native
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at receipt
  have waiting := storage.aligned before ▸ storage.aligned issued ▸ receipt.2.2.1.2.1
  rw [waiting]
  exact List.mem_append_right _ List.mem_cons_self

def Readout.SelectedSeed (readout : Readout service pending first allocated rows storage registryPort)
    (before after : S) (target : Usize) (key : demand.GroundKey) : activation.Prepared → Prop
  | .Install .Unit => ∃ ticket ∈ pending after, readout.UnitSeed before target key ticket
  | .Install (.Equation left right) =>
      (⟨allocated before, .Kernel target (allocated before) (readout.equationJob left right)
        (readout.enforce before target)⟩ : Ticketed _) ∈ pending after
  | .Install (.Domain guard) =>
      (⟨allocated before, .Kernel target (allocated before) (readout.domainJob guard)
        (readout.enforce before target)⟩ : Ticketed _) ∈ pending after
  | _ => True

/-- The actual successful activation selects the table's demand and
leaves the exact seed in the queue after installing and retiring. -/
theorem Readout.ServiceAt.selected_seed
    {readout : Readout service pending first allocated rows storage registryPort}
    {before after : S} {target : Usize} {resolved : Option Usize} {registrations : Registrations}
    (serviced : readout.ServiceAt before after target resolved registrations) :
    ∃ demand prepared, readout.demandOf before target = some demand ∧
      readout.selected before demand resolved prepared ∧ readout.SelectedSeed before after target demand.key prepared := by
  obtain ⟨demand, prepared, readDemand, selected, installed⟩ := serviced
  refine ⟨demand, prepared, readDemand, selected, ?_⟩
  cases prepared with
  | Probe _ => trivial
  | Install event =>
    obtain ⟨installed, issued, _, _, installedAt, _, _, _, _, waiting⟩ := installed
    cases event <;> try trivial
    case Unit =>
      cases installed <;> try contradiction
      rw [Readout.SelectedSeed, waiting]
      exact Readout.UnitAt.queued installedAt
    case Equation left right =>
      cases installed <;> try contradiction
      rw [Readout.SelectedSeed, waiting]
      exact KernelAt.queued installedAt
    case Domain guard =>
      cases installed <;> try contradiction
      rw [Readout.SelectedSeed, waiting]
      exact KernelAt.queued installedAt

end Storage

end RwLogVerified.RuntimeActivationDispatch
