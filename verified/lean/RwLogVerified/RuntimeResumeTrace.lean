import RwLogVerified.RuntimeAdvance
import RwLogVerified.RuntimeResumeQueue
import RwLogVerified.RuntimeRootResume

/-! A fresh ResumeActivation ticket is issued by the native closure
controller, including checks nested in other scheduler work. -/

namespace RwLogVerified.RuntimeResumeTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (NativeStep PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeResumeQueue (Delta)
open RuntimeQueue (NewTickets)

variable {S Job ReductionState Key Effect Error : Type}

local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

/-- Physical state and selected probe of the closure callback that
allocated this exact ticket. -/
structure Origin (ticket : U64) (target instruction : Usize) where
  checking : S
  observed : S
  emitted : S
  probe : completion.LocalProbe
  openTable : service.closure.sealed checking target = .Ok false
  leftRoot : service.closure.observeRoot checking target (.Ok false) observed
  idle : (service.closure.pending observed target).val = 0
  selected : service.closure.localProbe observed target = .Ok (some probe)
  resolution : RuntimeCompletion.ProbeSelection probe (some instruction)
  admitted : service.closure.resume observed target instruction (.Ok ()) emitted
  frontier : ticket = allocated observed
  appended : pending emitted = pending observed ++ [⟨ticket, .ResumeActivation target instruction⟩]
  cleared : readout.resume.inputs emitted target = readout.resume.independent

/-- Queue projection of the handlers that never call the closure
controller internally. Retirement still checks their owner separately. -/
def Ordinary : Prop :=
  ∀ before work result after,
    (match work with
      | .Consume _ _ | .CloseReaders _ _ _ | .CheckClose _ | .Closure | .BuildCompletion | .CopyCompletion _ => False
      | _ => True) →
    service.dispatched before work result after →
    Delta (pending before) (pending after) (fun _ _ _ => False)

include readout in
private theorem seal_keeps {before after : S} {target : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before target result after) :
    RuntimeSubscription.NoResume (pending before) (pending after) := by
  have readback := readout.rootDispatch.seal_no_resumes before target
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at readback
  exact readback

private theorem checked {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (ran : service.checked before table result after) :
    Delta (pending before) (pending after) (fun id target instruction => Nonempty (Origin readout id target instruction)) := by
  rintro ⟨ticket, item⟩ queued
  cases item <;> try exact .inr trivial
  case ResumeActivation target instruction =>
    classical
    by_cases present : (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed Work) ∈ pending before
    · exact .inl present
    · obtain ⟨same, _, openTable, observed, probe, leftRoot, idle, selected, resolution, admitted, frontier, appended, _⟩ :=
        readout.resume.closure_resume_origin ran
          (fun _ _ called => readout.rootDispatch.observe_no_resumes called _ _ _)
          (fun _ called => seal_keeps readout called _ _ _)
          (fun _ called member => by
            obtain ⟨_, unchanged | append⟩ := readout.componentRequest.component_with_tickets called
            · exact unchanged ▸ member
            · rw [append, List.mem_append, List.mem_singleton] at member
              exact member.resolve_right (by nofun))
          present queued
      subst table
      have cleared := (readout.resume.resume_with_ticket admitted).1.2
      exact .inr ⟨⟨before, observed, after, probe, openTable, leftRoot, idle, selected,
        resolution, admitted, frontier, appended, cleared⟩⟩

private theorem closeReaders {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (ran : service.dispatched before (.CloseReaders source next limit) result after) :
    Delta (pending before) (pending after) (fun id target instruction => Nonempty (Origin readout id target instruction)) := by
  obtain ⟨_, called⟩ := readout.closeReaders.dispatched before source next limit result after ran
  let frame := fun a b => Delta (pending a) (pending b)
    (fun id target instruction => Nonempty (Origin readout id target instruction))
  have native := readout.closeReaders.service_frame_spec readout.handler.check frame
    (fun _ => NewTickets.stable rfl) (fun _ _ _ first last => NewTickets.trans first last)
    (fun _ _ _ _ ran => checked readout ran)
    (fun state source next limit healthy => by
      apply WP.spec_mono (readout.closeReaders.resume state source next limit healthy)
      rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
      exact RuntimeResumeQueue.admit readout.consume.storage admitted trivial)
    before source next limit ready
  rw [called, WP.spec_ok] at native
  exact native

private theorem component {before after : S} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (ran : service.dispatched before .Closure result after) :
    Delta (pending before) (pending after) (fun id target instruction => Nonempty (Origin readout id target instruction)) := by
  obtain ⟨_, called⟩ := readout.component.dispatched before result after ran
  let frame := fun a b => Delta (pending a) (pending b)
    (fun id target instruction => Nonempty (Origin readout id target instruction))
  have native := readout.component.service_frame_spec readout.handler.check (frame := frame)
    (fun _ _ _ first last => NewTickets.trans first last)
    ⟨fun _ _ stable => NewTickets.stable stable.pending,
      fun state healthy => by
        apply WP.spec_mono (readout.component.schedule state healthy)
        rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
        exact RuntimeResumeQueue.admit readout.consume.storage admitted trivial,
      fun _ _ _ _ ran => checked readout ran,
      fun _ _ _ _ sealed => by
        have existing := seal_keeps readout sealed
        rintro ⟨ticket, work⟩ present
        cases work <;> try exact .inr trivial
        exact .inl (existing _ _ _ present)⟩ before ready
  rw [called, WP.spec_ok] at native
  exact native

private theorem keeps {before after : List (queue.Ticketed Work)}
    (existing : RuntimeSubscription.NoResume before after)
    (permit : U64 → Usize → Usize → Prop) : Delta before after permit := by
  rintro ⟨ticket, work⟩ member
  cases work <;> try exact .inr trivial
  exact .inl (existing _ _ _ member)

/-- Classify each resume ticket after one actual credit of the pump.
Offers, retirement, and failure latches retain earlier ticket identities. -/
theorem step (ordinary : Ordinary (service := service) (pending := pending)) {before after : S}
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (ran : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after) :
    Delta (pending before) (pending after) (fun id target instruction => Nonempty (Origin readout id target instruction)) := by
  obtain ⟨live, head, running, result, serviced, front, popped, _, served, returned, _, _⟩ := ran
  have offer := readout.offer.offers before ready.1 (ready.2.resolve_left fun fault => live (.inl fault))
  rw [popped, WP.spec_ok] at offer
  let born := fun id target instruction => Nonempty (Origin readout id target instruction)
  have taken : Delta (pending before) (pending running) born := by
    intro ticket queued
    exact .inl (front.symm ▸ List.mem_cons_of_mem head queued)
  have dispatch {reply : core.result.Result Effect Error} {sent : S}
      (actual : service.dispatched running head.work reply sent) :
      Delta (pending running) (pending sent) born := by
    cases work : head.work with
    | CheckClose table =>
      obtain ⟨_, ran, _⟩ := (readout.handler.notice running table reply sent).mp (work ▸ actual)
      exact checked readout ran
    | Consume _ _ =>
      exact RuntimeResumeQueue.consume readout.consume born (fun _ _ _ _ ran => checked readout ran) (work ▸ actual)
    | CloseReaders _ _ _ => exact closeReaders readout offer.1.1 (work ▸ actual)
    | Closure => exact component readout offer.1.1 (work ▸ actual)
    | BuildCompletion => exact keeps (readout.rootDispatch.build_no_resumes (work ▸ actual)) born
    | CopyCompletion _ => exact keeps (readout.rootDispatch.copy_no_resumes (work ▸ actual)) born
    | _ => exact RuntimeResumeQueue.weaker (ordinary _ _ _ _ (by simp [work]) actual) (by nofun)
  have issued : Delta (pending running) (pending serviced) born := by
    cases served with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact dispatch actual
    | retired _ actual _ _ retired _ ran =>
      exact ((dispatch actual).trans (NewTickets.stable (readout.retireFrame _ _ _ _ retired).1)).trans
        (checked readout ran)
  cases result with
  | Ok _ => exact returned.symm ▸ taken.trans issued
  | Err _ => exact (taken.trans issued).trans (NewTickets.stable returned.2.2.1)

/-- The offer that selected this resume consumed an exact matching
ticket from the input queue of the same native step. -/
theorem offered_resume {before after running : S} {target instruction : Usize}
    (ran : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after)
    (offered : pump.offer before = .ok (.Ready (.ResumeActivation target instruction), running)) :
    ∃ ticket, (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed Work) ∈ pending before := by
  obtain ⟨_, head, _, _, _, front, popped, _, _, _, _, _⟩ := ran
  have work : head.work = .ResumeActivation target instruction :=
    queue.Offer.Ready.inj (congrArg Prod.fst (Result.ok_injective (popped.symm.trans offered)))
  refine ⟨head.ticket, ?_⟩
  have named : head = (⟨head.ticket, .ResumeActivation target instruction⟩ : queue.Ticketed Work) :=
    congrArg (fun task => (⟨head.ticket, task⟩ : queue.Ticketed Work)) work
  rw [front, ← named]
  exact List.mem_cons_self

end RwLogVerified.RuntimeResumeTrace
