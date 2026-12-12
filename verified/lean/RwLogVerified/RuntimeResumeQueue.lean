import RwLogVerified.RuntimeConsume

/-! A queue write either retains the exact resume ticket or records its
selected local probe. Other work uses the same checked admission path. -/

namespace RwLogVerified.RuntimeResumeQueue

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)
open RuntimeQueue (NewTickets)
open queue (Ticketed)

def accepts {Job Row Reduce Key : Type} (permits : U64 → Usize → Usize → Prop)
    (ticket : Ticketed (Work Job Row Reduce Key)) : Prop :=
  match ticket.work with
  | .ResumeActivation target instruction => permits ticket.ticket target instruction
  | _ => True

abbrev Delta {Job Row Reduce Key : Type} (before after : List (Ticketed (Work Job Row Reduce Key)))
    (permits : U64 → Usize → Usize → Prop) : Prop :=
  NewTickets before after (accepts permits)

theorem weaker {Job Row Reduce Key : Type} {before after : List (Ticketed (Work Job Row Reduce Key))}
    {permits enabled : U64 → Usize → Usize → Prop} (trace : Delta before after permits)
    (includeResume : ∀ ticket target instruction, permits ticket target instruction → enabled ticket target instruction) :
    Delta before after enabled := by
  apply trace.mono
  rintro ⟨ticket, work⟩ allowed
  cases work <;> try trivial
  exact includeResume _ _ _ allowed

section Admission

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))} {allocated : S → U64} {rows : S → List Row}

theorem admit (storage : StorageAt service pending) {before after : S}
    {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {permits : U64 → Usize → Usize → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (allowed : accepts permits (⟨allocated before, task⟩ : Ticketed _)) :
    Delta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task owner
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err error =>
    cases error <;> exact NewTickets.stable (by simpa only [storage.aligned] using receipt.1)
  | Ok done =>
    cases done
    exact NewTickets.append (by simpa only [storage.aligned] using receipt.2.1) allowed

theorem forward (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row}
    {permits : U64 → Usize → Usize → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Delta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    have appended := receipt.2.2.1.2.1
    rw [storage.aligned before, storage.aligned after] at appended
    exact NewTickets.append appended trivial

private theorem kernel (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    {permits : U64 → Usize → Usize → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_kernel storage.fifo target job enforce (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Delta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    have appended := receipt.2.2.1.2.1
    rw [storage.aligned before, storage.aligned after] at appended
    exact NewTickets.append appended trivial

/-- Consuming a row may check a probe and thus issue a resume. All other
relay callbacks record their own work, such as a join or another consume. -/
theorem consume {first : S → U64} (readout : RuntimeConsume.Readout service pending first allocated rows)
    (permits : U64 → Usize → Usize → Prop)
    (checked : ∀ before target result after, service.checked before target result after →
      Delta (pending before) (pending after) permits)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    Delta (pending before) (pending after) permits := by
  obtain ⟨_, executed⟩ := readout.dispatched before source reader result after dispatched
  let frame := fun prior after => Delta (pending prior) (pending after) permits
  have regulated := RuntimeRelay.consume_relay_with_payload_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws frame
    (fun _ => NewTickets.stable rfl) (fun _ _ _ early late => NewTickets.trans early late)
    ⟨fun prior source _ _ readers _ => NewTickets.stable (readout.install prior source readers).pending,
      fun prior remaining => NewTickets.stable (readout.record prior remaining).pending⟩
    before source reader (by
      intro delivered updated _ _
      let prior := readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro target _
        apply WP.spec_mono (readout.forward prior target delivered.row)
        rintro ⟨_, after⟩ ⟨_, _, native⟩
        exact forward readout.storage native
      · intro target left right _
        apply WP.spec_mono (readout.transport prior target left right delivered.row)
        rintro ⟨_, after⟩ ⟨_, _, native⟩
        exact kernel readout.storage native
      · intro target count _
        apply WP.spec_mono (readout.hide prior target count delivered.row)
        rintro ⟨_, after⟩ ⟨_, _, native⟩
        exact kernel readout.storage native
      · exact fun target source index left =>
          readout.join_tickets (accepts permits) (fun _ _ => trivial) prior target source index left delivered.row
      · intro prior source reader
        apply WP.spec_mono (readout.resume prior source reader)
        rintro ⟨_, after⟩ ⟨_, _, _, _, native⟩
        exact admit readout.storage native trivial
      · intro prior target
        apply WP.spec_mono (readout.check prior target)
        rintro ⟨outcome, after⟩ effect
        exact checked prior target outcome after effect)
  rw [executed, WP.spec_ok] at regulated
  exact regulated.1

end Admission

end RwLogVerified.RuntimeResumeQueue
