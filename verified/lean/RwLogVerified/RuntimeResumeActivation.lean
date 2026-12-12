import RwLogVerified.RuntimeConsume

/-! The local probe's activation continuation is an owned ticket. The
native callback clears the probe inputs only after admission succeeds. -/

namespace RwLogVerified.RuntimeResumeActivation

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Frame OwnedFields PublishDelta StorageAt Work)
open RuntimeProducer (AdmissionAt ServiceView UpdatedAt)

theorem resume_activation_spec {Inputs Job Publish Reduce Key Queue : Type}
    (fifo : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (entries : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (law : RuntimeQueue.FifoAt fifo entries) (table instruction : Usize) (inputs independent : Inputs)
    (owner : producer.Producer) (pending : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) :
    producer.resume_activation fifo table instruction inputs independent owner pending probe allocated ⦃
      (result, installed, nextOwner, queued, nextProbe, issued) =>
        AdmissionAt (entries pending) allocated (.ResumeActivation table instruction) (some owner) probe
          result (entries queued) nextProbe issued (some nextOwner) ∧
        installed = (match result with | .Ok _ => independent | .Err _ => inputs) ⦄ := by
  unfold producer.resume_activation
  step with RuntimeProducer.admit_spec fifo entries law pending probe allocated
    (.ResumeActivation table instruction) (some owner) as ⟨result, queued, nextProbe, issued, nextOwner, admitted⟩
  have present : ∃ next, nextOwner = some next := by
    cases result with
    | Err error => cases error <;> exact ⟨owner, admitted.2.2.2.1⟩
    | Ok done =>
      cases done
      have updated := admitted.2.2
      unfold UpdatedAt at updated
      obtain ⟨_, ⟨_, written, _⟩, _⟩ := updated
      exact ⟨_, written⟩
  obtain ⟨next, rfl⟩ := present
  cases result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    exact ⟨admitted, rfl⟩
  | Ok done =>
    cases done
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact ⟨admitted, rfl⟩

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

/-- Physical inputs and producer cell borrowed by Engine's local
closure callback. A missing table returns before changing either field. -/
structure Readout (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row) where
  Inputs : Type
  inputs : S → Usize → Inputs
  independent : Inputs
  invalid : Error
  error : producer.ProducerError → Error
  called : ∀ before table instruction result after, service.closure.resume before table instruction result after →
    (storage.cell before table = none ∧ result = .Err invalid ∧ after = before) ∨
    OwnedFields service first rows before after table ∧
    ∃ owner nextOwner native, storage.cell before table = some owner ∧ storage.cell after table = some nextOwner ∧
      result = (match native with | .Ok value => .Ok value | .Err refused => .Err (error refused)) ∧
      producer.resume_activation storage.fifo table instruction (inputs before table) independent owner
        (storage.storage before) (storage.probe before) (allocated before) =
        .ok (native, inputs after table, nextOwner, storage.storage after, storage.probe after, allocated after)

/-- Resume keeps the published prefix and accounts for its exact ticket
and table charge. On refusal it keeps the local probe inputs. -/
theorem Readout.resume_with_publications (readout : Readout storage first allocated rows)
    {before after : S} {table instruction : Usize} {result : core.result.Result Unit Error}
    (resumed : service.closure.resume before table instruction result after) :
    (Frame service pending first allocated rows before after ∧
      readout.inputs after table = (match result with | .Ok _ => readout.independent | .Err _ => readout.inputs before table)) ∧
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨_, rfl, rfl⟩ | ⟨fields, owner, nextOwner, native, previous, installed, returned, called⟩ :=
    readout.called _ _ _ _ _ resumed
  · exact ⟨⟨⟨.refl, rfl⟩, rfl⟩, .stable rfl⟩
  have receipt := resume_activation_spec storage.fifo storage.entries storage.fifoLaw table instruction
    (readout.inputs before table) readout.independent owner (storage.storage before) (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at receipt
  obtain ⟨admitted, inputs⟩ := receipt
  rw [← previous, ← installed] at admitted
  refine ⟨⟨storage.owned (task := .ResumeActivation table instruction) rfl fields (result := native) ?_, ?_⟩, ?_⟩
  · cases native with
    | Err error =>
      cases error <;> exact ⟨admitted.2.2.2.1, admitted.1, admitted.2.2.1⟩
    | Ok done =>
      cases done
      exact ⟨by simp [previous], admitted⟩
  · cases native <;> subst result <;> exact inputs
  · rw [storage.aligned before, storage.aligned after] at admitted
    cases native with
    | Err error => cases error <;> exact .stable admitted.1
    | Ok done => cases done; exact .append admitted.2.1 (by nofun)

theorem Readout.resume_steps (readout : Readout storage first allocated rows)
    {before after : S} {table instruction : Usize} {result : core.result.Result Unit Error}
    (resumed : service.closure.resume before table instruction result after) :
    Frame service pending first allocated rows before after ∧
      readout.inputs after table = (match result with | .Ok _ => readout.independent | .Err _ => readout.inputs before table) :=
  (readout.resume_with_publications resumed).1

end RwLogVerified.RuntimeResumeActivation
