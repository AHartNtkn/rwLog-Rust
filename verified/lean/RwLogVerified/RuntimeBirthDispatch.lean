import RwLogVerified.RuntimeActivationBirths
import RwLogVerified.RuntimeClosureBirths
import RwLogVerified.RuntimeRootBirth
import RwLogVerified.RuntimeActivationHistory

/-! Compose native table admissions with the scheduler pulse. Every new
Activate ticket belongs to the slot created in that same dispatch. -/

namespace RwLogVerified.RuntimeBirthDispatch

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout NativeStep BoundaryAt)
open RuntimeProducer (ServiceView ServiceStep)
open RuntimeSnapshot (PublicationWrites TableRead registryTables)
open RuntimeSubscription (BirthDelta)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

local notation "Keys" => readout.rootDispatch.subscription.keys
local notation "Delta" => fun before after => BirthDelta (Keys before) (Keys after) (pending before) (pending after)

def DoesNotRegister (work : Work) : Prop :=
  match work with
  | .Kernel _ _ _ _ | .Reduce _ _ | .Join _ | .Wake _ _ _ | .Publish _ _ => True
  | _ => False

/-- The engine's physical key readouts for callbacks that share the
native subscription and agenda implementations. -/
structure Writes : Prop where
  activation : RuntimeActivationBirths.Writes readout.rootDispatch.subscription
    readout.rootDispatch.watchError readout.activation
  root : RuntimeRootDispatch.RegistryFrames readout.rootDispatch
  check : RuntimeClosureBirths.CheckWrites readout
  reader : RuntimeClosureBirths.ReaderWrites readout
  retirement : ∀ before target remaining after, service.installed before target remaining after →
    Keys after = Keys before
  noRegistration : ∀ before work result after, DoesNotRegister work → service.dispatched before work result after →
    Keys after = Keys before

theorem dispatch (writes : Writes readout) (component : RuntimeComponentPrefix.RegistryWrites readout)
    {before after : S} {work : Work} {reply : core.result.Result Effect Error}
    (ready : wellFormed before) (called : service.dispatched before work reply after) :
    Delta before after := by
  have observer : ∀ before target result after, service.closure.observeRoot before target result after →
      Delta before after :=
    fun _ _ _ _ observed => readout.rootDispatch.observe_births writes.root observed
  cases work with
  | Activate target =>
    exact (RuntimeActivationBirths.dispatch readout.rootDispatch.subscription readout.rootDispatch.watchError
      readout.activation writes.activation none called).2.2
  | ResumeActivation target instruction =>
    exact (RuntimeActivationBirths.dispatch readout.rootDispatch.subscription readout.rootDispatch.watchError
      readout.activation writes.activation (some instruction) called).2.2
  | BuildCompletion =>
    exact readout.rootDispatch.build_births writes.root called
  | CopyCompletion target =>
    exact readout.rootDispatch.copy_births writes.root called
  | CheckClose table =>
    exact (RuntimeClosureBirths.check_close readout writes.check called).delta readout observer
  | Consume source reader =>
    exact (RuntimeClosureBirths.consume readout writes.check writes.reader called).delta readout observer
  | CloseReaders source next limit =>
    exact (RuntimeClosureBirths.close_readers readout writes.check writes.reader ready called).delta readout observer
  | Closure =>
    exact (RuntimeClosureBirths.component readout writes.check component ready called).delta readout observer
  | Kernel target id job enforce =>
    exact .of_quiet (writes.noRegistration _ _ _ _ (by trivial) called) (readout.kernel.kernel_quiet_queue called)
  | Reduce target job =>
    exact .of_quiet (writes.noRegistration _ _ _ _ (by trivial) called) (readout.reduction.reduce_quiet_queue called)
  | Join work =>
    exact .of_quiet (writes.noRegistration _ _ _ _ (by trivial) called) (readout.pair.join_quiet_queue called)
  | Wake source next limit =>
    exact .of_quiet (writes.noRegistration _ _ _ _ (by trivial) called) (readout.wake.wake_quiet_queue called)
  | Publish target held =>
    exact .of_quiet (writes.noRegistration _ _ _ _ (by trivial) called) (readout.publicationAgenda.publish_quiet_queue called)

/-- The popped head may dispatch work and then run its producer's
retirement check. Only the actual admission paths contribute births. -/
theorem serviced (writes : Writes readout) (component : RuntimeComponentPrefix.RegistryWrites readout)
    {running after : S} {work : Work} {result : core.result.Result Effect Error}
    (ready : wellFormed running) (ran : ServiceStep service running work invalid result after) :
    Delta running after := by
  cases ran with
  | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
    exact dispatch readout writes component ready called
  | retired _ called _ _ installed _ checked =>
    have early := dispatch readout writes component ready called
    have late := RuntimeClosureBirths.retired_check readout writes.check installed
      (writes.retirement _ _ _ _ installed) checked
    exact early.trans (late.delta readout (fun _ _ _ _ observed => readout.rootDispatch.observe_births writes.root observed))

/-- The exact credited pulse extends the first-activation history and
identifies the new pending ticket for each slot installed by that pulse. -/
theorem advance (writes : Writes readout) (component : RuntimeComponentPrefix.RegistryWrites readout)
    (publication : PublicationWrites readout)
    {before after : S} (boundary : BoundaryAt service pending first allocated wellFormed failed before)
    (step : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after)
    (healthy : ¬ failed after) (known : RuntimeActivationHistory.At readout before) :
    RuntimeActivationHistory.At readout after ∧
    ∀ (target : Usize) demand, (Keys before)[target.val]? = none → (Keys after)[target.val]? = some demand →
      ∃ id, (⟨id, .Activate target⟩ : queue.Ticketed Work) ∈ pending after := by
  obtain ⟨_, running, _, front, offered, ready, ran, _⟩ := readout.successful boundary step healthy
  have births := serviced readout writes component ready ran
  have sameKeys : Keys running = Keys before := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
    rw [installed]
    simpa [RuntimeSubscription.Readout.keys, registryTables, List.map_map, Function.comp_def] using
      congrArg (List.map TableRead.demand) (publication.offer before updated next)
  change BirthDelta (Keys running) (Keys after) (pending running) (pending after) at births
  rw [sameKeys] at births
  refine ⟨known.advance readout publication boundary step healthy front offered ready ran births, ?_⟩
  intro target demand absent stored
  obtain ⟨suffix, queued, born, _, _⟩ := births.agenda
  obtain ⟨id, installed⟩ := born target demand absent stored
  exact ⟨id, queued.symm ▸ List.mem_append_right (pending running) installed⟩

end RwLogVerified.RuntimeBirthDispatch
