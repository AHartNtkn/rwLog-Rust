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

/-- The local callback admits its precise successor ticket once, with the
previous allocation frontier as ID. Refusal preserves both agenda and inputs. -/
theorem Readout.resume_with_ticket (readout : Readout storage first allocated rows)
    {before after : S} {table instruction : Usize} {result : core.result.Result Unit Error}
    (resumed : service.closure.resume before table instruction result after) :
    (Frame service pending first allocated rows before after ∧
      readout.inputs after table = (match result with | .Ok _ => readout.independent | .Err _ => readout.inputs before table)) ∧
    match result with
    | .Ok _ =>
      pending after = pending before ++ [⟨allocated before, .ResumeActivation table instruction⟩] ∧
      (allocated after).val = (allocated before).val + 1
    | .Err _ => pending after = pending before ∧ allocated after = allocated before := by
  obtain ⟨_, rfl, rfl⟩ | ⟨fields, owner, nextOwner, native, previous, installed, returned, called⟩ :=
    readout.called _ _ _ _ _ resumed
  · exact ⟨⟨⟨.refl, rfl⟩, rfl⟩, rfl, rfl⟩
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
    cases native <;> subst result
    case Err error => cases error <;> exact ⟨admitted.1, admitted.2.2.1⟩
    case Ok done => cases done; exact ⟨admitted.2.1, admitted.1⟩

theorem Readout.resume_with_publications (readout : Readout storage first allocated rows)
    {before after : S} {table instruction : Usize} {result : core.result.Result Unit Error}
    (resumed : service.closure.resume before table instruction result after) :
    (Frame service pending first allocated rows before after ∧
      readout.inputs after table = (match result with | .Ok _ => readout.independent | .Err _ => readout.inputs before table)) ∧
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨frame, issued⟩ := readout.resume_with_ticket resumed
  refine ⟨frame, ?_⟩
  cases result with
  | Err _ => exact .stable issued.1
  | Ok _ => exact .append issued.1 (by nofun)

theorem Readout.resume_steps (readout : Readout storage first allocated rows)
    {before after : S} {table instruction : Usize} {result : core.result.Result Unit Error}
    (resumed : service.closure.resume before table instruction result after) :
    Frame service pending first allocated rows before after ∧
      readout.inputs after table = (match result with | .Ok _ => readout.independent | .Err _ => readout.inputs before table) :=
  (readout.resume_with_publications resumed).1

/-- A fresh resume ticket from a closure check is the exact ticket
allocated by the selected local probe callback. Every matching ticket
in the other callback outcomes already belonged to their input queue. -/
theorem Readout.closure_resume_origin (readout : Readout storage first allocated rows)
    {before after : S} {table target instruction : Usize} {ticket : U64}
    {result : core.result.Result Unit Error}
    (checked : RuntimeCompletion.ClosureStep service.closure before table result after)
    (rootKeeps : ∀ choice observed, service.closure.observeRoot before table choice observed →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending observed →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending before)
    (sealKeeps : ∀ observed, service.closure.sealTable observed table result after →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending after →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending observed)
    (componentKeeps : ∀ observed, service.closure.component observed table result after →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending after →
      (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending observed)
    (fresh : (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∉ pending before)
    (queued : (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ pending after) :
    table = target ∧ result = .Ok () ∧ service.closure.sealed before table = .Ok false ∧
      ∃ observed probe, service.closure.observeRoot before table (.Ok false) observed ∧
        (service.closure.pending observed table).val = 0 ∧
        service.closure.localProbe observed table = .Ok (some probe) ∧
        RuntimeCompletion.ProbeSelection probe (some instruction) ∧
        service.closure.resume observed table instruction (.Ok ()) after ∧
        ticket = allocated observed ∧
        pending after = pending observed ++ [⟨ticket, .ResumeActivation table instruction⟩] ∧
        (allocated after).val = ticket.val + 1 := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact (fresh queued).elim
  | rootFailed _ observed | rootOwns _ observed => exact (fresh (rootKeeps _ _ observed queued)).elim
  | @localCheck observed reply final unsealed reported decision =>
    have beforeLocal : (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∉ pending observed :=
      fun existing => fresh (rootKeeps _ _ reported existing)
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ =>
      exact (beforeLocal queued).elim
    | sealedReady _ _ _ sealed => exact (beforeLocal (sealKeeps _ sealed queued)).elim
    | component _ _ _ _ requested => exact (beforeLocal (componentKeeps _ requested queued)).elim
    | @resume probe selected _ _ idle read choice admitted =>
      have written := (readout.resume_with_ticket admitted).2
      cases result with
      | Err error => exact (beforeLocal (written.1 ▸ queued)).elim
      | Ok done =>
        cases done
        rw [written.1, List.mem_append, List.mem_singleton] at queued
        obtain prior | matching := queued
        · exact (beforeLocal prior).elim
        have issued : ticket = allocated observed := congrArg queue.Ticketed.ticket matching
        have selectedWork := congrArg queue.Ticketed.work matching
        cases selectedWork
        exact ⟨rfl, rfl, unsealed, observed, probe, reported, idle, read, choice, admitted, issued,
          by rw [issued]; exact written.1, by rw [issued]; exact written.2⟩

end RwLogVerified.RuntimeResumeActivation
