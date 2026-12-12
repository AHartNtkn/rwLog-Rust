import RwLogVerified.RuntimeAdvance

namespace RwLogVerified.RuntimePublicationTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (NativeStep PumpReadout)
open RuntimeConsume (PublishDelta)
open RuntimeProducer (ServiceView)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64}
  {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}

def Produced (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (state : S) (work : Work) (table : Usize) (row : Row) : Prop :=
  match work with
  | .Activate target => readout.activation.PublicationOrigin state target none table row
  | .ResumeActivation target instruction =>
    readout.activation.PublicationOrigin state target (some instruction) table row
  | .Kernel target _ job enforce => readout.kernel.PublicationOrigin state target job enforce table row
  | .Reduce target job => table = target ∧ ∃ stepped,
    readout.reduction.host.step_reduction state job.state = .ok (.Ok (.Ready (some row)), stepped)
  | .Consume source reader =>
    RuntimeConsume.ForwardedAt readout.consume.native readout.consume.read state source reader table row
  | .CopyCompletion root => table = root ∧ ∃ source index limit entry,
    readout.rootDispatch.phase state = some (.Copy source index limit) ∧ index.val < limit.val ∧
    (readout.rootDispatch.subscription.tables state).val[source.val]? = some entry ∧
    (readout.rootDispatch.subscription.rowsOf entry)[index.val]? = some row ∧
    readout.rootDispatch.root state = some root ∧
    RuntimeRootDispatch.RetainedCopyAt (readout.rootDispatch.layerInput state)
      (readout.rootDispatch.subscription.tables state).val readout.rootDispatch.subscription.demandOf root source
  | _ => False

def Reused (pending : List (queue.Ticketed Work)) (table : Usize) (row : Row) : Prop :=
  ∃ (ticket : U64) (held : publication.RowPublication Row), held.row = row ∧
    (⟨ticket, .Publish table held⟩ : queue.Ticketed Work) ∈ pending

def Born (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (state : S) (table : Usize) (row : Row) : Prop :=
  ∃ head running, pending state = head :: pending running ∧
    pump.offer state = .ok (.Ready head.work, running) ∧ Produced readout running head.work table row

private theorem seal_keeps
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  have kept := readout.rootDispatch.seal_no_publications before table
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at kept
  exact kept

private theorem checked_keeps
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (checked : service.checked before table result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact .stable rfl
  | rootFailed _ observed | rootOwns _ observed =>
    exact readout.rootDispatch.observe_no_publications observed
  | localCheck _ observed decision =>
    apply (readout.rootDispatch.observe_no_publications observed).trans
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .stable rfl
    | resume _ _ _ scheduled => exact (readout.resume.resume_with_publications scheduled).2
    | component _ _ _ _ requested => exact (readout.componentRequest.component_with_publications requested).2
    | sealedReady _ _ _ sealed => exact seal_keeps readout sealed

private theorem subscribe_keeps
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {key : rwlog_graph.activation.Demand} {consumer : delivery.Consumer}
    {result : core.result.Result registry.Registration Error}
    (subscribed : (RuntimeActivationDispatch.RegistryPort.ofNative readout.rootDispatch.subscription
      readout.rootDispatch.watchError).subscribed before after key consumer result) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  rcases subscribed with ⟨rfl, _⟩ | ⟨fields, native, called, _⟩
  · exact .stable rfl
  · exact (readout.rootDispatch.subscription.subscribe_with_publications fields.known fields.first fields.rows called).2

private theorem probe_keeps
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {key : rwlog_graph.activation.Demand} {target : Usize}
    {result : core.result.Result registry.Registration Error}
    (probed : (RuntimeActivationDispatch.RegistryPort.ofNative readout.rootDispatch.subscription
      readout.rootDispatch.watchError).probed before after key target result) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  rcases probed with ⟨rfl, _⟩ | ⟨fields, native, called, _⟩
  · exact .stable rfl
  · exact (readout.rootDispatch.subscription.probe_with_publications fields.known fields.first fields.rows called).2

/-- The offer only removes the head. Retirement, closure, and a failure
latch preserve the classification obtained at the dispatch. -/
theorem step_publications
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    {before after : S} (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (ran : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after) :
    PublishDelta (pending before) (pending after)
      (fun table row => Reused (pending before) table row ∨ Born readout before table row) := by
  obtain ⟨live, head, running, result, serviced, offered, popped, _, served, returned, _, _⟩ := ran
  have offer := readout.offer.offers before ready.1 (ready.2.resolve_left fun fault => live (.inl fault))
  rw [popped, WP.spec_ok] at offer
  have valid : wellFormed running := offer.1.1
  let allowed := fun table row => Reused (pending before) table row ∨ Born readout before table row
  have born : ∀ table row, Produced readout running head.work table row → allowed table row :=
    fun _ _ produced => Or.inr ⟨head, running, offered, popped, produced⟩
  have taken : PublishDelta (pending before) (pending running) allowed := by
    intro id table held queued
    rw [offered]
    exact .inl (List.mem_cons_of_mem _ queued)
  have dispatch {reply : core.result.Result Effect Error} {sent : S}
      (actual : service.dispatched running head.work reply sent) :
      PublishDelta (pending running) (pending sent) allowed := by
    cases work : head.work with
    | Activate target =>
      have created := readout.activation.activation_publications (subscribe_keeps readout) (probe_keeps readout)
        none (work ▸ actual)
      exact created.mono (by simpa only [work, Produced] using born)
    | ResumeActivation target instruction =>
      have created := readout.activation.activation_publications (subscribe_keeps readout) (probe_keeps readout)
        (some instruction) (work ▸ actual)
      exact created.mono (by simpa only [work, Produced] using born)
    | Kernel target id job enforce =>
      exact (readout.kernel.kernel_publications (work ▸ actual)).mono (by simpa only [work, Produced] using born)
    | Reduce target job =>
      exact (readout.reduction.reduce_publications (work ▸ actual)).mono (by simpa only [work, Produced] using born)
    | Consume source reader =>
      exact (readout.consume.consume_publications (checked_keeps readout) (work ▸ actual)).mono
        (by simpa only [work, Produced] using born)
    | CopyCompletion root =>
      apply readout.rootDispatch.copy_publications (work ▸ actual)
      intro source index limit table row phase inside stored retained rooted checked
      apply born
      rw [work]
      exact ⟨rfl, source, index, limit, table, phase, inside, stored, retained, rooted, checked⟩
    | Publish target held =>
      refine (readout.publicationAgenda.dispatch_with_publications (work ▸ actual)).2.mono ?_
      rintro table row ⟨sameTable, sameRow⟩
      rw [sameTable, sameRow]
      refine .inl ⟨head.ticket, held, rfl, ?_⟩
      have original : head = ⟨head.ticket, .Publish target held⟩ :=
        congrArg (fun task => (⟨head.ticket, task⟩ : queue.Ticketed Work)) work
      rw [offered, ← original]
      exact List.mem_cons_self
    | CheckClose table =>
      obtain ⟨_, checked, _⟩ := (readout.handler.notice running table reply sent).mp (work ▸ actual)
      exact ((checked_keeps readout) _ _ _ _ checked).mono (by nofun)
    | BuildCompletion =>
      exact (readout.rootDispatch.build_no_publications (work ▸ actual)).mono (by nofun)
    | Wake _ _ _ =>
      exact (readout.wake.wake_no_publications (work ▸ actual)).mono (by nofun)
    | Join _ =>
      exact (readout.pair.join_no_publications (work ▸ actual)).mono (by nofun)
    | CloseReaders _ _ _ =>
      exact (readout.closeReaders.close_readers_no_publications readout.handler.check (checked_keeps readout)
        valid (work ▸ actual)).mono (by nofun)
    | Closure =>
      exact (readout.component.closure_no_publications readout.handler.check (checked_keeps readout)
        (fun _ _ _ _ sealed => seal_keeps readout sealed) valid (work ▸ actual)).mono (by nofun)
  have ran : PublishDelta (pending running) (pending serviced) allowed := by
    cases served with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact dispatch actual
    | retired _ actual _ _ installed _ checked =>
      exact ((dispatch actual).trans (.stable (readout.retireFrame _ _ _ _ installed).1)).trans
        (((checked_keeps readout) _ _ _ _ checked).mono (by nofun))
  cases result with
  | Ok _ => exact returned.symm ▸ taken.trans ran
  | Err _ => exact (taken.trans ran).trans (.stable returned.2.2.1)

end RwLogVerified.RuntimePublicationTrace
