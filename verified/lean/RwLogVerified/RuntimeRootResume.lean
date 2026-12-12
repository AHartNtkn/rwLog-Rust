import RwLogVerified.RuntimeRootDispatch
import RwLogVerified.RuntimeResumeQueue

/-! The root controller registers ordinary probes and schedules only
its own tasks. It never creates a local ResumeActivation ticket. -/

namespace RwLogVerified.RuntimeRootDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Work StorageAt StableFields)
open RuntimeRootCompletion (ControllerFrames)
open RuntimeSubscription (NoResume)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

private theorem admit_no_resumes
    {before after : S} {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {result : core.result.Result Unit producer.ProducerError}
    (called : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (other : ∀ target instruction, task ≠ .ResumeActivation target instruction) :
    NoResume (pending before) (pending after) := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task owner
  rw [called, WP.spec_ok] at receipt
  cases result with
  | Err error =>
    cases error <;> exact .stable (by simpa only [storage.aligned] using receipt.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using receipt.2.1) other

/-- A native seal either preserves the queue or appends the exact
CloseReaders notice. All pending resume tickets predate this call. -/
theorem Readout.seal_no_resumes (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => NoResume (pending before) (pending out.2) ⦄ := by
  apply WP.spec_mono (readout.sealRoot before root)
  rintro ⟨_, after⟩ ⟨_, _, _, _, table, sealed, native, _, _, called⟩
  let readers := (readout.subscription.readersOf table).len
  let owed := (readout.subscription.cellOf table).outstanding
  let closed := readout.subscription.closedOf table
  let build := producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row) Reduce Key
  have receipt := RuntimeRelay.seal_active_spec build storage.fifo
    storage.entries storage.fifoLaw producer.Work.CloseReaders readers root owed closed
    (storage.storage before) (allocated before) ((WP.spec_ok _).mpr rfl)
  dsimp only [readers, owed, closed, build] at receipt
  rw [called, WP.spec_ok] at receipt
  change RuntimeRelay.SealAt producer.Work.CloseReaders root readers owed closed
    (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
    (allocated before) (allocated after) native (readout.subscription.closedOf sealed) at receipt
  rw [storage.aligned, storage.aligned] at receipt
  cases native with
  | Err error => exact .stable receipt.failed_unchanged.1
  | Ok done =>
    cases done
    have idle := receipt.idle
    simp only [RuntimeRelay.SealAt, idle, ne_self_iff_false, ite_false] at receipt
    split at receipt
    · exact .stable receipt.2.2.1
    · exact .append receipt.2.1 (by nofun)

private theorem Readout.watch_no_resumes (readout : Readout storage first allocated rows)
    (before : S) (root instruction : Usize) :
    readout.host.watch before root instruction ⦃ out => NoResume (pending before) (pending out.2) ⦄ := by
  apply WP.spec_mono (readout.watch before root instruction)
  rintro ⟨_, after⟩ ⟨_, received⟩
  rcases received with ⟨_, rfl⟩ | ⟨_, _, _, directory, head, kept, called, _⟩
  · exact .stable rfl
  · exact readout.subscription.probe_no_resumes directory head kept called

private theorem Readout.resume_frames (readout : Readout storage first allocated rows) :
    ControllerFrames readout.host (fun before after => NoResume (pending before) (pending after)) where
  extend before := WP.spec_mono (readout.extend before) (fun _ framed => .stable framed.1.pending)
  watch := readout.watch_no_resumes
  build before := by
    apply WP.spec_mono (readout.scheduleBuild before)
    rintro out ⟨_, _, _, _, _, called⟩
    exact admit_no_resumes called (by nofun)
  copy before root := by
    apply WP.spec_mono (readout.scheduleCopy before root)
    rintro ⟨_, after⟩ ⟨_, none | queued⟩
    · exact .stable (congrArg pending none.2)
    · obtain ⟨_, _, _, called⟩ := queued
      exact admit_no_resumes called (by nofun)
  sealRoot := readout.seal_no_resumes

private theorem Readout.returned_no_resumes (readout : Readout storage first allocated rows)
    {Value : Type} {ret : completion.RootPhase → Result Value}
    {native : Result (core.result.Result completion.RootPhase Error × S)}
    {result : core.result.Result Value Error} {before after : S}
    (framed : native ⦃ out => NoResume (pending before) (pending out.2) ⦄)
    (returned : ReturnedAt readout.phase readout.invalid ret
      (fun stepped after => StableFields service pending first allocated rows stepped after ∧
        readout.tape after = readout.tape stepped) native result after) :
    NoResume (pending before) (pending after) := by
  obtain ⟨outcome, stepped, called, installed⟩ := returned
  rw [called, WP.spec_ok] at framed
  cases outcome with
  | Err error => exact installed.2.symm ▸ framed
  | Ok next =>
    cases current : readout.phase stepped with
    | none =>
      rw [current] at installed
      exact installed.2.symm ▸ framed
    | some old =>
      rw [current] at installed
      obtain ⟨_, _, _, _, stable, _⟩ := installed
      exact framed.trans (.stable stable.pending)

/-- The live root observer preserves provenance of every pending
ResumeActivation ticket, on success and error. Its only possible
new work comes from the verified root-specific callbacks. -/
theorem Readout.observe_no_resumes (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    NoResume (pending before) (pending after) := by
  have ran := readout.observe _ _ _ _ observed
  by_cases isRoot : readout.root before = some table
  · rw [ite_eq_left isRoot] at ran
    cases current : readout.phase before with
    | none =>
      rw [current] at ran
      exact .stable (congrArg pending ran.2)
    | some phase =>
      rw [current] at ran
      have spec := RuntimeRootCompletion.observe_root_controller_spec readout.host readout.view readout.laws
        readout.resume_frames (fun _ => NoResume.stable rfl) before table phase
      exact readout.returned_no_resumes (WP.spec_mono spec fun _ out => out.2) ran
  · rw [ite_eq_right isRoot] at ran
    exact .stable (congrArg pending ran.2)


/-- The build dispatch either appends another layer ticket or installs its
root probe. Neither callback can select a local resume. -/
theorem Readout.build_no_resumes (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    NoResume (pending before) (pending after) := by
  have ran := readout.build _ _ _ dispatched
  cases current : readout.phase before with
  | none =>
    cases root : readout.root before <;> rw [current, root] at ran <;> exact .stable (congrArg pending ran.2)
  | some phase =>
    cases root : readout.root before with
    | none =>
      rw [current, root] at ran
      exact .stable (congrArg pending ran.2)
    | some target =>
      rw [current, root] at ran
      have checked := RuntimeRootCompletion.build_root_controller_spec readout.host readout.view readout.laws
        readout.resume_frames (fun _ => NoResume.stable rfl) (fun first last => first.trans last)
        before target phase readout.invalid
      exact readout.returned_no_resumes (WP.spec_mono checked fun _ out => out.2) ran

/-- A copy dispatch can publish the selected row and schedule another
copy. Even a failed schedule keeps the row publication's own ticket. -/
theorem Readout.copy_no_resumes (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    NoResume (pending before) (pending after) := by
  have ran := readout.copy _ _ _ _ dispatched
  cases phase : readout.phase before with
  | none =>
    rw [phase] at ran
    exact .stable (congrArg pending ran.2)
  | some current =>
    rw [phase] at ran
    let frame := fun a b => NoResume (pending a) (pending b)
    let controller := readout.resume_frames
    have frames : RuntimeRootCompletion.Frames readout.host frame :=
      { extend := controller.extend
        watch := controller.watch
        build := controller.build
        copy := controller.copy
        sealRoot := controller.sealRoot
        publish := fun state target source index => by
          rw [readout.publishFrom]
          apply WP.spec_bind (RuntimeRegistry.retained_row_spec readout.rowPorts readout.subscription.rowsOf
            readout.rowPort (readout.subscription.tables state).deref source index)
          rintro (_ | row) observed
          · exact (WP.spec_ok _).mpr (.stable rfl)
          · apply WP.spec_mono (readout.publish state target row)
            rintro ⟨_, next⟩ ⟨_, _, _, started⟩ ticket dst instruction member
            exact ((RuntimeResumeQueue.forward storage started (permits := fun _ _ _ => False))
              ⟨ticket, .ResumeActivation dst instruction⟩ member).resolve_right id }
    have checked := RuntimeRootCompletion.copy_root_framed_spec readout.host readout.view readout.laws
      frames (fun _ => NoResume.stable rfl) (fun first last => first.trans last) before root current readout.invalid
    exact readout.returned_no_resumes (WP.spec_mono checked fun _ out => out.2) ran

end RwLogVerified.RuntimeRootDispatch
