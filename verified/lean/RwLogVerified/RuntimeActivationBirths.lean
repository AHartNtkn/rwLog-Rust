import RwLogVerified.RuntimeActivationDispatch

/-! The native activation invokes only its selected registry callbacks.
Thread their table births through the real installation and retirement. -/

namespace RwLogVerified.RuntimeActivationBirths

open Aeneas Aeneas.Std rwlog_agenda
open queue (Ticketed)
open rwlog_graph
open RuntimeActivation (FramedSinkFor InstalledAt WhenOk)
open RuntimeActivationDispatch (AdmittedFrame KernelAt PublishAt ReduceAt RegistryPort admitted_refl admitted_trans)
open RuntimeConsume (Frame StorageAt QuietQueue)
open RuntimeProducer (ServiceView)

section Native

variable {S Job Row State Head Effect Error : Type}
variable {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob State) Head) Effect Error}
  {pending : S → List (Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob State) Head))}
  {first allocated : S → U64} {rows : S → List Row} {storage : StorageAt service pending}

private theorem kernel_quiet {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    {outcome : core.result.Result Unit Error}
    (receipt : KernelAt storage first allocated rows before after target job enforce outcome) :
    QuietQueue (pending before) (pending after) := by
  obtain ⟨_, _, called, _⟩ := receipt
  exact storage.kernel_quiet called

private theorem publish_quiet {before after : S} {target : Usize} {row : Row}
    {outcome : core.result.Result Unit Error}
    (receipt : PublishAt storage first allocated rows before after target row outcome) :
    QuietQueue (pending before) (pending after) := by
  obtain ⟨_, _, called, _⟩ := receipt
  exact storage.publication_quiet called

private theorem reduce_quiet {before after : S} {target : Usize} {state : State}
    {outcome : core.result.Result Unit Error}
    (receipt : ReduceAt storage first allocated rows before after target state outcome) :
    QuietQueue (pending before) (pending after) := by
  obtain ⟨_, _, called, _⟩ := receipt
  exact storage.reduction_quiet called

open RuntimeSubscription (BirthDelta)

variable (native : RuntimeSubscription.Readout service pending first allocated rows storage activation.Demand)
  (mapError : delivery.DeliveryError → Error)
  (readout : RuntimeActivationDispatch.Readout service pending first allocated rows storage (RegistryPort.ofNative native mapError))

local notation "Ports" => RegistryPort.ofNative native mapError
local notation "Delta" => fun before after => BirthDelta (native.keys before) (native.keys after) (pending before) (pending after)

/-- Primitive installation changes the agenda, not the occupied slots.
Recording input registrations and paying activation debt also keep slots. -/
structure Writes : Prop where
  unit : ∀ state target key, readout.host.ActivationSinkInst.unit state target key ⦃ out =>
    native.keys out.2 = native.keys state ⦄
  equation : ∀ state target left right, readout.host.ActivationSinkInst.equation state target left right ⦃ out =>
    native.keys out.2 = native.keys state ⦄
  domain : ∀ state target guard, readout.host.ActivationSinkInst.domain state target guard ⦃ out =>
    native.keys out.2 = native.keys state ⦄
  record : ∀ state target installed, readout.host.record_inputs state target installed ⦃ after =>
    native.keys after = native.keys state ⦄
  retire : ∀ state, readout.host.retire_activation state ⦃ out => native.keys out.2 = native.keys state ⦄

private theorem quiet {before after : S} (keys : native.keys after = native.keys before)
    (unchanged : QuietQueue (pending before) (pending after)) : Delta before after :=
  BirthDelta.of_quiet keys unchanged

private theorem subscribed {before after : S} {demand : activation.Demand} {consumer : delivery.Consumer}
    {outcome : core.result.Result registry.Registration Error}
    (called : (Ports).subscribed before after demand consumer outcome) : Delta before after := by
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, _, receipt, _⟩
  · exact BirthDelta.stable rfl rfl
  · exact (native.subscribe_births fields.known receipt).delta

private theorem probed {before after : S} {demand : activation.Demand} {target : Usize}
    {outcome : core.result.Result registry.Registration Error}
    (called : (Ports).probed before after demand target outcome) : Delta before after := by
  rcases called with ⟨rfl, _, _⟩ | ⟨fields, _, receipt, _⟩
  · exact BirthDelta.stable rfl rfl
  · exact (native.probe_births fields.known receipt).delta

private theorem install (writes : Writes native mapError readout)
    (before : S) (target : Usize) (key : demand.GroundKey) (event : activation.Activation) :
    activation.install readout.host.ActivationSinkInst before target key event ⦃ (outcome, after) =>
      AdmittedFrame storage first allocated rows before after ∧
      WhenOk outcome (fun installed => InstalledAt readout.effects before target key event installed after) ∧
      Delta before after ⦄ := by
  let frame := fun a b => AdmittedFrame storage first allocated rows a b ∧ Delta a b
  have old := readout.install_laws
  have laws : FramedSinkFor readout.host.ActivationSinkInst readout.effects frame before target key event := by
    constructor
    · intro _
      apply WP.spec_mono (WP.spec_and (writes.unit before target key)
        (WP.spec_and (old.unit before target key) (readout.unit before target key)))
      rintro ⟨result, after⟩ ⟨keys, ⟨framed, installed⟩, failed | ⟨row, _, sent⟩⟩
      · exact ⟨⟨framed, BirthDelta.stable keys (congrArg pending failed.1)⟩, installed⟩
      · have queued : QuietQueue (pending before) (pending after) := by
          cases kind : readout.reductionState row with
          | none => exact publish_quiet (row := row) (by simpa only [kind] using sent)
          | some state => exact reduce_quiet (state := state) (by simpa only [kind] using sent)
        exact ⟨⟨framed, quiet native keys queued⟩, installed⟩
    · intro left right _
      apply WP.spec_mono (WP.spec_and (writes.equation before target left right)
        (WP.spec_and (old.equation before target left right) (readout.equation before target left right)))
      rintro _ ⟨keys, ⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, quiet native keys (kernel_quiet sent)⟩, installed⟩
    · intro guard _
      apply WP.spec_mono (WP.spec_and (writes.domain before target guard)
        (WP.spec_and (old.domain before target guard) (readout.domain before target guard)))
      rintro _ ⟨keys, ⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, quiet native keys (kernel_quiet sent)⟩, installed⟩
    · intro state edge _
      apply WP.spec_mono (WP.spec_and (old.subscribe state target edge) (readout.subscribe state target edge))
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, subscribed native mapError sent⟩, installed⟩
    · intro state key left
      apply WP.spec_mono (WP.spec_and (old.joinInput state target key left) (readout.joinInput state target key left))
      rintro _ ⟨⟨framed, installed⟩, sent⟩
      exact ⟨⟨framed, subscribed native mapError sent⟩, installed⟩
  apply WP.spec_mono (RuntimeActivation.install_framed_for_spec readout.host.ActivationSinkInst readout.effects frame
    (fun state => ⟨admitted_refl state, BirthDelta.stable rfl rfl⟩)
    (fun early late => ⟨admitted_trans early.1 late.1, early.2.trans late.2⟩) before target key event laws)
  rintro _ ⟨⟨framed, born⟩, installed⟩
  exact ⟨framed, installed, born⟩

/-- The actual Activate or ResumeActivation dispatch extends the table
slots and agenda together. It preserves its exact successful installed
inputs, and records an earlier birth even if a later callback fails. -/
theorem dispatch (writes : Writes native mapError readout)
    {before after : S} {target : Usize} (resolved : Option Usize) {result : core.result.Result Effect Error}
    (actual : service.dispatched before (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) result after) :
    Frame service pending first allocated rows before after ∧
    WhenOk result (fun effect => ∃ registrations, effect = readout.activated target registrations ∧
      readout.ServiceAt before after target resolved registrations) ∧ Delta before after := by
  obtain ⟨outcome, called, written⟩ := readout.dispatched before target resolved result after actual
  have precise := readout.service_framed_spec (Delta) (fun _ => BirthDelta.stable rfl rfl) BirthDelta.trans
    before target resolved (fun demand event _ _ => install native mapError readout writes before target demand.key event)
    (fun receipt => probed native mapError receipt)
    (fun state installed => WP.spec_mono (WP.spec_and (readout.record state target installed) (writes.record state target installed))
      (fun _ ⟨fields, keys⟩ => BirthDelta.stable keys fields.1.pending))
    (fun state => WP.spec_mono (WP.spec_and (readout.retire state) (writes.retire state))
      (fun _ ⟨fields, keys⟩ => BirthDelta.stable keys fields.1.pending))
  rw [called, WP.spec_ok] at precise
  refine ⟨precise.1, ?_, precise.2.2⟩
  cases outcome with
  | Err error => rw [written]; trivial
  | Ok registrations =>
    rw [written]
    exact ⟨registrations, rfl, precise.2.1⟩

end Native

end RwLogVerified.RuntimeActivationBirths
