import RwLogVerified.RuntimeProducer
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeConsume
import RwLogVerified.RuntimeCloseReaders
import RwLogVerified.RuntimeKernel
import RwLogVerified.RuntimePair
import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimeReduction
import RwLogVerified.RuntimeWake
import RwLogVerified.RuntimeActivationDispatch
import RwLogVerified.RuntimeComponentDispatch
import RwLogVerified.RuntimeComponentRequest
import RwLogVerified.RuntimeResumeActivation
import RwLogVerified.RuntimeRootDispatch
import RwLog.Runtime.SchedulerInvariant

namespace RwLogVerified.RuntimeAdvance

open Aeneas Aeneas.Std Result ControlFlow rwlog_agenda
open RwLog.Runtime.SchedulerInvariant

/-- Successful service counts one offer from the live FIFO. A failed offer
leaves the state in place and is not charged. -/
inductive Runs {S : Type} (offered : S → S → Prop) : Nat → S → S → Prop where
  | zero (state) : Runs offered 0 state state
  | snoc {n first before after} : Runs offered n first before → offered before after →
      Runs offered (n + 1) first after

open RuntimeProducer (Owed)

theorem offer_accounts_running {Storage Work : Type}
    (native : queue.Fifo Storage (queue.Ticketed Work)) (view : Storage → List (queue.Ticketed Work))
    (fifo : RuntimeQueue.FifoAt native view) (owns : Work → Option Usize)
    (storage : Storage) (first allocated : U64)
    (aligned : RuntimeQueue.Contiguous first.val allocated.val (view storage)) :
    queue.offer native storage first allocated ⦃ (event, after, next) =>
      RuntimeQueue.Contiguous next.val allocated.val (view after) ∧
      match event with
      | .Idle => view storage = [] ∧ view after = [] ∧ next = first
      | .Invalid => False
      | .Ready work => ∃ head, view storage = head :: view after ∧ head.work = work ∧
          ∀ target, Owed owns target (view storage) none = Owed owns target (view after) (owns work) ⦄ := by
  refine WP.spec_mono (RuntimeQueue.offer_aligned native view fifo storage first allocated aligned) ?_
  rintro ⟨event, updated, next⟩ ⟨kept, receipt⟩
  refine ⟨kept, ?_⟩
  cases event with
  | Idle | Invalid => exact receipt
  | Ready work =>
    obtain ⟨head, found, same, rest⟩ := receipt
    have original : view storage = head :: view updated := by
      cases queueAt : view storage with
      | nil => simp [queueAt] at found
      | cons item tail =>
        have named : item = head := by simpa [queueAt] using found
        simp [queueAt, rest, named]
    exact ⟨head, original, same, fun target => by
      rw [original, ← same]
      exact RuntimeProducer.offered_preserves_owed owns target head (view updated)⟩

/-- The admissions within one dispatch append at the rear and preserve the
charge for its running item. The host projects the borrowed count into the
selected table and frames the other counts. -/
theorem Runs.native_admissions {S Storage Work : Type} {step : S → S → Prop}
    {n : Nat} {before after : S} (run : Runs step n before after)
    (native : queue.Fifo Storage (queue.Ticketed Work)) (view : Storage → List (queue.Ticketed Work))
    (fifo : RuntimeQueue.FifoAt native view) (owns : Work → Option Usize)
    (storage : S → Storage) (probe : S → Option completion.ComponentProbe) (allocated : S → U64)
    (cells : S → Usize → Option producer.Producer) (rowWork : S → Usize → Nat)
    (cellAt : ∀ state table count, cells state table = some count → count.outstanding.val = rowWork state table)
    (calls : ∀ state next, step state next → ∃ work ownerAfter,
      ((owns work).bind (cells state)).isSome = (owns work).isSome ∧
      producer.admit native (storage state) (probe state) (allocated state) work ((owns work).bind (cells state)) =
        .ok (.Ok (), storage next, probe next, allocated next, ownerAfter) ∧
      ∀ target, rowWork next target = if owns work = some target then
        (ownerAfter.map fun count => count.outstanding.val).getD (rowWork state target)
      else rowWork state target)
    (first : U64) (running : Option Usize)
    (aligned : RuntimeQueue.Contiguous first.val (allocated before).val (view (storage before)))
    (charged : ∀ target, rowWork before target = Owed owns target (view (storage before)) running) :
    ∃ spawned, view (storage after) = view (storage before) ++ spawned ∧ spawned.length = n ∧
      (allocated after).val = (allocated before).val + n ∧
      RuntimeQueue.Contiguous first.val (allocated after).val (view (storage after)) ∧
      ∀ target, rowWork after target = Owed owns target (view (storage after)) running := by
  induction run with
  | zero state => exact ⟨[], by simp, rfl, by simp, aligned, charged⟩
  | @snoc n start current next earlier stepped ih =>
    obtain ⟨spawned, oldQueue, exactCount, frontier, oldAligned, oldCharges⟩ := ih aligned charged
    obtain ⟨work, ownerAfter, hasOwner, ran, stored⟩ := calls current next stepped
    have receipt := RuntimeProducer.admit_spec native view fifo (storage current) (probe current)
      (allocated current) work ((owns work).bind (cells current))
    rw [ran, WP.spec_ok] at receipt
    obtain ⟨fresh, appended, _⟩ := receipt
    refine ⟨spawned ++ [⟨allocated current, work⟩], by rw [appended, oldQueue, List.append_assoc],
      by simp [exactCount], by omega, ?_, ?_⟩
    · rw [fresh, appended]
      exact oldAligned.append ⟨allocated current, work⟩ rfl
    · intro target
      have reads (owner : producer.Producer) (cell : (owns work).bind (cells current) = some owner)
          (selected : owns work = some target) : owner.outstanding.val = Owed owns target (view (storage current)) running := by
        rw [selected] at cell
        change cells current target = some owner at cell
        exact (cellAt current target owner cell).trans (oldCharges target)
      have debts := RuntimeProducer.admit_preserves_owed native view fifo (storage current) (probe current)
        first (allocated current) work ((owns work).bind (cells current)) owns running target hasOwner reads oldAligned
      rw [ran, WP.spec_ok] at debts
      rw [stored]
      simp only [oldCharges]
      exact debts.2.2

/-- Once the native dispatch has queued its successors, the actual
retirement clears the running charge before checking the destination. -/
theorem service_accounts_retirement {S Work Effect Error : Type}
    {service : RuntimeProducer.ServiceView S Work Effect Error} {state after : S} {work : Work}
    {invalid : Error} {result : core.result.Result Effect Error}
    (receipt : RuntimeProducer.ServiceStep service state work invalid result after)
    (success : ∃ effect, result = .Ok effect)
    (pending : S → List (queue.Ticketed Work)) (first allocated : S → U64)
    (dispatched : ∀ done effect, service.dispatched state work (.Ok effect) done →
      RuntimeQueue.Contiguous (first done).val (allocated done).val (pending done) ∧
      ∀ target, ((service.outstanding done target).map UScalar.val).getD 0 =
        Owed service.owner target (pending done) (service.owner work))
    (installed : ∀ before owner remaining retired, service.installed before owner remaining retired →
      pending retired = pending before ∧ first retired = first before ∧ allocated retired = allocated before)
    (closed : ∀ retired owner done, service.checked retired owner (.Ok ()) done →
      RuntimeQueue.Contiguous (first retired).val (allocated retired).val (pending retired) →
      (∀ target, ((service.outstanding retired target).map UScalar.val).getD 0 =
        Owed service.owner target (pending retired) none) →
      RuntimeQueue.Contiguous (first done).val (allocated done).val (pending done) ∧
      ∀ target, ((service.outstanding done target).map UScalar.val).getD 0 = Owed service.owner target (pending done) none) :
    RuntimeQueue.Contiguous (first after).val (allocated after).val (pending after) ∧
    ∀ target, ((service.outstanding after target).map UScalar.val).getD 0 =
      Owed service.owner target (pending after) none := by
  obtain ⟨_, succeeded⟩ := success
  cases receipt with
  | dispatchFailed _ | missingOwner _ _ _ | underflow _ _ _ _ => cases succeeded
  | unowned none ran => simpa only [none] using dispatched _ _ ran
  | @retired effect sent owner previous remaining retired checked done owned ran readCount paid written counts closedAt =>
    obtain ⟨beforeAligned, charges⟩ := dispatched _ _ ran
    obtain ⟨sameQueue, sameFirst, sameNext⟩ := installed _ _ _ _ written
    have aligned : RuntimeQueue.Contiguous (first retired).val (allocated retired).val (pending retired) := by
      rwa [sameFirst, sameNext, sameQueue]
    have idleCharges : ∀ target, ((service.outstanding retired target).map UScalar.val).getD 0 =
        Owed service.owner target (pending retired) none := by
      intro target
      rw [counts target, sameQueue]
      by_cases here : target = owner
      · subst target
        have charged := charges owner
        simp [readCount, owned, Owed] at charged
        simp [Owed]
        omega
      · rw [ite_eq_right here]
        simpa [owned, Owed, Ne.symm here] using charges target
    cases checked with
    | Err _ => cases succeeded
    | Ok status =>
      cases status
      exact closed _ _ _ closedAt aligned idleCharges

structure ServiceAt {S Status Row : Type} (service : advance.Service S Status)
    (valid : S → Prop) (offered : S → S → Prop) (idle : S → Prop)
    (rows : S → List Row) (status : S → Status) : Prop where
  pump : ∀ state, valid state → service.pump_one state ⦃ result =>
    match result.1 with
    | some () => valid result.2 ∧ offered state result.2
    | none => result.2 = state ∧ idle state ⦄
  count : ∀ state, valid state → service.rows state ⦃ count => count.val = (rows state).length ⦄
  statusAt : ∀ state, valid state → service.status state ⦃ result => result = status state ⦄
  keepsRows : ∀ before after, offered before after → ∃ added, rows after = rows before ++ added

def offerAt {S Work Row : Type} (inService : S → Work → Prop)
    (tasks : S → List (queue.Ticketed Work)) (rows : S → List Row)
    (state : S) (event : queue.Offer Work × S) : Prop :=
  match event.1 with
  | .Idle => event.2 = state ∧ tasks state = []
  | .Invalid => False
  | .Ready work => inService event.2 work ∧ rows event.2 = rows state ∧
      ∃ head, tasks state = head :: tasks event.2 ∧ head.work = work

/-- The storage adapter obtains the exact offer from its aligned native
queue. Its enclosing update installs the returned queue and frontier. -/
theorem offer_from_aligned {S Storage Work Row : Type}
    (native : queue.Fifo Storage (queue.Ticketed Work)) (view : Storage → List (queue.Ticketed Work))
    (fifo : RuntimeQueue.FifoAt native view) (owns : Work → Option Usize)
    (inService : S → Work → Prop) (tasks : S → List (queue.Ticketed Work))
    (rows : S → List Row) (state : S) (storage : Storage) (first allocated : U64)
    (install : Storage → U64 → S)
    (alignment : RuntimeQueue.Contiguous first.val allocated.val (view storage))
    (queueBefore : tasks state = view storage)
    (queueAfter : ∀ updated next, tasks (install updated next) = view updated)
    (idle : ∀ updated next, view storage = [] → view updated = [] → next = first → install updated next = state)
    (framed : ∀ updated next, rows (install updated next) = rows state)
    (keeps : ∀ updated next work, RuntimeQueue.Contiguous next.val allocated.val (view updated) →
      (∀ target, Owed owns target (view storage) none = Owed owns target (view updated) (owns work)) →
      inService (install updated next) work) :
    queue.offer native storage first allocated ⦃ (event, updated, next) =>
      offerAt inService tasks rows state (event, install updated next) ⦄ := by
  apply WP.spec_mono (offer_accounts_running native view fifo owns storage first allocated alignment)
  rintro ⟨event, updated, next⟩ ⟨aligned, receipt⟩
  cases event with
  | Idle =>
    obtain ⟨empty, noneLeft, same⟩ := receipt
    exact ⟨idle updated next empty noneLeft same, by simp [queueBefore, empty]⟩
  | Invalid => exact receipt
  | Ready work =>
    obtain ⟨head, original, same, charged⟩ := receipt
    refine ⟨keeps updated next work aligned charged, framed updated next, ?_⟩
    exact ⟨head, by rw [queueBefore, queueAfter, original], same⟩

/-- A charged credit starts before the pump has stopped. It identifies
the physical head, state after popping it, and dispatch outcome. A
reported failure keeps the dispatch's already installed queue and rows. -/
def PumpStep {S Work Effect Error Row : Type}
    (pump : queue.Pump S Work Effect Error)
    (dispatched : S → Work → core.result.Result Effect Error → S → Prop) (stopped : S → Prop)
    (pending : S → List (queue.Ticketed Work)) (rows : S → List Row) (before after : S) : Prop :=
  ¬stopped before ∧ ∃ head running result serviced, pending before = head :: pending running ∧
    pump.offer before = .ok (.Ready head.work, running) ∧ rows running = rows before ∧
    dispatched running head.work result serviced ∧
    (match result with
      | .Ok _ => after = serviced
      | .Err error => (∃ effect, pump.fail serviced error = .ok (effect, after)) ∧
        stopped after ∧ pending after = pending serviced ∧ rows after = rows serviced) ∧
    pending running <+: pending after ∧ rows before <+: rows after ∧
    pump.run running head.work = .ok (result, serviced)

theorem PumpStep.work_fifo {S Work Effect Error Row : Type}
    {pump : queue.Pump S Work Effect Error}
    {dispatched : S → Work → core.result.Result Effect Error → S → Prop} {stopped : S → Prop}
    {pending : S → List (queue.Ticketed Work)} {rows : S → List Row} {before after : S}
    (step : PumpStep pump dispatched stopped pending rows before after) :
    ∃ work, FifoStep ((pending before).map (·.work)) work ((pending after).map (·.work)) := by
  obtain ⟨_, head, running, _, _, offered, _, _, _, _, ⟨added, appended⟩, _⟩ := step
  exact ⟨head.work, (pending running).map (·.work), added.map (·.work),
    by simp [offered], by simp [← appended]⟩

abbrev NativeStep {S Work Effect Error Row : Type} (pump : queue.Pump S Work Effect Error)
    (service : RuntimeProducer.ServiceView S Work Effect Error)
    (invalid : Error) (stopped : S → Prop) (pending : S → List (queue.Ticketed Work)) (rows : S → List Row) :=
  PumpStep pump (fun state work result after => RuntimeProducer.ServiceStep service state work invalid result after)
    stopped pending rows

/-- Contracts at the production pump's storage and work boundaries. The
outer control flow and stop/failure handling come from extracted Rust. -/
structure PumpLaws {S Work Effect Error Row : Type} (pump : queue.Pump S Work Effect Error)
    (valid stopped failedDispatch : S → Prop) (inService : S → Work → Prop)
    (dispatched : S → Work → core.result.Result Effect Error → S → Prop)
    (queue : S → List (queue.Ticketed Work)) (rows : S → List Row) : Prop where
  stoppedAt : ∀ state, valid state → pump.stopped state ⦃ b => b = true ↔ stopped state ⦄
  front : ∀ state, valid state → ¬stopped state → pump.offer state ⦃ out => offerAt inService queue rows state out ⦄
  work : ∀ state task, inService state task → pump.run state task ⦃ (result, after) =>
    (match result with | .Ok _ => valid after | .Err _ => failedDispatch after) ∧
      dispatched state task result after ∧ queue state <+: queue after ∧ rows state <+: rows after ⦄
  fail : ∀ state error, failedDispatch state → pump.fail state error ⦃ out =>
    valid out.2 ∧ stopped out.2 ∧ queue out.2 = queue state ∧ rows out.2 = rows state ⦄

private theorem returned_eq {Value : Type} {call : Result Value} {post : Value → Prop}
    (verified : call ⦃ post ⦄) : call ⦃ out => call = .ok out ∧ post out ⦄ := by
  cases ran : call using Result.cases with
  | vis effect next => exact ((WP.spec_vis _ _).mp (ran ▸ verified)).elim
  | div => exact (WP.spec_div.mp (ran ▸ verified)).elim
  | ret out => exact (WP.spec_ok _).mpr ⟨rfl, (WP.spec_ok _).mp (ran ▸ verified)⟩

/-- Each charged pulse is exactly one checked FIFO offer. Successful
dispatch and reported dispatch failure both preserve previously emitted rows. -/
theorem pump_spec {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {valid stopped failedDispatch : S → Prop} {inService : S → Work → Prop}
    {dispatched : S → Work → core.result.Result Effect Error → S → Prop}
    {queue : S → List (queue.Ticketed Work)} {rows : S → List Row}
    (laws : PumpLaws pump valid stopped failedDispatch inService dispatched queue rows)
    (state : S) (invalid : Error) (initial : valid state) :
    rwlog_agenda.queue.pump pump state invalid ⦃ (effect, final) =>
      valid final ∧ (match effect with
        | none => final = state ∧ (queue state = [] ∨ stopped state)
        | some _ => PumpStep pump dispatched stopped queue rows state final) ⦄ := by
  unfold rwlog_agenda.queue.pump
  step with laws.stoppedAt state initial as ⟨stoppedNow, reflects⟩
  cases stoppedNow with
  | true =>
    exact (WP.spec_ok _).mpr ⟨initial, rfl, Or.inr (reflects.mp rfl)⟩
  | false =>
    have running : ¬stopped state := fun seen => Bool.noConfusion (reflects.mpr seen)
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with returned_eq (laws.front state initial running) as ⟨event, popped, actual, front⟩
    cases event with
    | Idle =>
      obtain ⟨rfl, empty⟩ := front
      exact (WP.spec_ok _).mpr ⟨initial, rfl, Or.inl empty⟩
    | Invalid => exact False.elim front
    | Ready work =>
      obtain ⟨ready, framedRows, head, offered, workIs⟩ := front
      refine WP.spec_bind (returned_eq (laws.work popped work ready)) ?_
      rintro ⟨outcome, serviced⟩ ⟨actualRun, healthy, routed, appended, published⟩
      cases outcome with
      | Ok effect =>
        exact (WP.spec_ok _).mpr ⟨healthy, running,
          head, popped, .Ok effect, serviced, offered, workIs.symm ▸ actual, framedRows, workIs.symm ▸ routed, rfl,
          appended, framedRows ▸ published, workIs.symm ▸ actualRun⟩
      | Err error =>
        step with returned_eq (laws.fail serviced error healthy) as
          ⟨effect, failedState, failedCall, stillValid, failedThere, sameTasks, sameRows⟩
        exact ⟨stillValid, running, head, popped, .Err error, serviced, offered, workIs.symm ▸ actual, framedRows,
          workIs.symm ▸ routed, ⟨⟨effect, failedCall⟩, failedThere, sameTasks, sameRows⟩,
          sameTasks.symm ▸ appended, sameRows.symm ▸ framedRows ▸ published, workIs.symm ▸ actualRun⟩

/-- The production credit counter observes the same checked offer
whether dispatch returned an effect or latched a failure. -/
theorem pulse_spec {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {valid stopped failedDispatch : S → Prop} {inService : S → Work → Prop}
    {dispatched : S → Work → core.result.Result Effect Error → S → Prop}
    {queue : S → List (queue.Ticketed Work)} {rows : S → List Row}
    (laws : PumpLaws pump valid stopped failedDispatch inService dispatched queue rows)
    (state : S) (invalid : Error) (initial : valid state) :
    rwlog_agenda.queue.pulse pump state invalid ⦃ result =>
      match result.1 with
      | some () => valid result.2 ∧ PumpStep pump dispatched stopped queue rows state result.2
      | none => result.2 = state ∧ (queue state = [] ∨ stopped state) ⦄ := by
  unfold rwlog_agenda.queue.pulse
  step with pump_spec laws state invalid initial as ⟨effect, final, healthy, transition⟩
  cases effect with
  | none => exact (WP.spec_ok _).mpr transition
  | some occurred => exact (WP.spec_ok _).mpr ⟨healthy, transition⟩

/-- Connect the budget loop to the extracted pulse implementation.
The remaining native observations read the root count and lifecycle. -/
theorem service_of_pulse {S Work Effect Error Row Status : Type}
    {service : advance.Service S Status} {pump : queue.Pump S Work Effect Error}
    {valid stopped failedDispatch : S → Prop} {inService : S → Work → Prop}
    {dispatched : S → Work → core.result.Result Effect Error → S → Prop}
    {queue : S → List (queue.Ticketed Work)} {rows : S → List Row} {status : S → Status}
    (laws : PumpLaws pump valid stopped failedDispatch inService dispatched queue rows) (invalid : Error)
    (usesPulse : ∀ state, service.pump_one state = rwlog_agenda.queue.pulse pump state invalid)
    (count : ∀ state, valid state → service.rows state ⦃ count => count.val = (rows state).length ⦄)
    (observe : ∀ state, valid state → service.status state ⦃ result => result = status state ⦄) :
    ServiceAt service valid (fun before after => valid before ∧ PumpStep pump dispatched stopped queue rows before after)
      (fun state => queue state = [] ∨ stopped state)
      rows status := by
  refine ⟨?_, count, observe, ?_⟩
  swap
  · intro _ _ step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨added, appended⟩, _⟩ := step
    exact ⟨added, appended.symm⟩
  intro state healthy
  rw [usesPulse]
  apply WP.spec_mono (pulse_spec laws state invalid healthy)
  rintro ⟨pulse, after⟩ checked
  cases pulse with
  | none => exact checked
  | some credit =>
    cases credit
    exact ⟨checked.1, healthy, checked.2⟩

abbrev AgendaAt {S Work Effect Error : Type} (service : RuntimeProducer.ServiceView S Work Effect Error)
    (pending : S → List (queue.Ticketed Work)) (first allocated : S → U64)
    (state : S) (running : Option Usize) : Prop :=
  RuntimeRelay.AgendaAccounting service.owner pending first allocated
    (fun s target => ((service.outstanding s target).map UScalar.val).getD 0) running state

abbrev BoundaryAt {S Work Effect Error : Type} (service : RuntimeProducer.ServiceView S Work Effect Error)
    (pending : S → List (queue.Ticketed Work)) (first allocated : S → U64)
    (wellFormed failed : S → Prop) (state : S) : Prop :=
  wellFormed state ∧ (failed state ∨ AgendaAt service pending first allocated state none)

/-- The host lends its physical queue to the native offer and installs
the returned storage and service frontier. -/
structure OfferReadout {S Work Effect Error Row : Type} (pump : queue.Pump S Work Effect Error)
    (service : RuntimeProducer.ServiceView S Work Effect Error)
    (pending : S → List (queue.Ticketed Work)) (first allocated : S → U64)
    (rows : S → List Row) (wellFormed : S → Prop) where
  Storage : Type
  native : queue.Fifo Storage (queue.Ticketed Work)
  view : Storage → List (queue.Ticketed Work)
  fifo : RuntimeQueue.FifoAt native view
  storage : S → Storage
  install : S → Storage → U64 → S
  readsQueue : ∀ state, view (storage state) = pending state
  offer : ∀ state, pump.offer state = do
    let (event, storageAfter, next) ← queue.offer native (storage state) (first state) (allocated state)
    pure (event, install state storageAfter next)
  idle : ∀ state updated next, pending state = [] → view updated = [] → next = first state →
    install state updated next = state
  writes : ∀ state updated next,
    pending (install state updated next) = view updated ∧
    first (install state updated next) = next ∧ allocated (install state updated next) = allocated state
  framesRows : ∀ state updated next, rows (install state updated next) = rows state
  framesCount : ∀ state updated next target,
    service.outstanding (install state updated next) target = service.outstanding state target
  keepsGood : ∀ state updated next, wellFormed state → wellFormed (install state updated next)

/-- The checked offer installs only the storage and service frontier returned
by the native FIFO. This exposes its write to other state projections. -/
theorem OfferReadout.installs {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed : S → Prop}
    (readout : OfferReadout pump service pending first allocated rows wellFormed)
    {before after : S} {event : queue.Offer Work} (called : pump.offer before = .ok (event, after)) :
    ∃ updated next, after = readout.install before updated next := by
  have installs : pump.offer before ⦃ out => ∃ updated next, out.2 = readout.install before updated next ⦄ := by
    rw [readout.offer]
    apply WP.spec_bind (RuntimeQueue.offer_spec readout.native readout.view readout.fifo
      (readout.storage before) (first before) (allocated before))
    rintro ⟨_, updated, next⟩ _
    exact (WP.spec_ok _).mpr ⟨updated, next, rfl⟩
  rw [called, WP.spec_ok] at installs
  exact installs

theorem OfferReadout.offers {S Work Effect Error Row : Type} {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed : S → Prop}
    (readout : OfferReadout pump service pending first allocated rows wellFormed)
    (state : S) (well : wellFormed state) (boundary : AgendaAt service pending first allocated state none) :
    pump.offer state ⦃ out => offerAt
      (fun running work => wellFormed running ∧ AgendaAt service pending first allocated running (service.owner work))
      pending rows state out ⦄ := by
  rw [readout.offer]
  have offered := offer_from_aligned readout.native readout.view readout.fifo service.owner
    (fun running work => wellFormed running ∧ AgendaAt service pending first allocated running (service.owner work))
    pending rows state (readout.storage state) (first state) (allocated state) (readout.install state)
    (by simpa only [readout.readsQueue] using boundary.1)
    (readout.readsQueue state).symm
    (fun updated next => (readout.writes state updated next).1)
    (fun updated next empty => readout.idle state updated next ((readout.readsQueue state).symm.trans empty))
    (readout.framesRows state) (by
      intro updated next work aligned charged
      obtain ⟨stored, frontier, sameEnd⟩ := readout.writes state updated next
      refine ⟨readout.keepsGood state updated next well, ?_, ?_⟩
      · rwa [frontier, sameEnd, stored]
      · intro target
        have old := boundary.2 target
        change ((service.outstanding state target).map UScalar.val).getD 0 =
          Owed service.owner target (pending state) none at old
        change ((service.outstanding (readout.install state updated next) target).map UScalar.val).getD 0 =
          Owed service.owner target (pending (readout.install state updated next)) (service.owner work)
        rw [readout.framesCount, old, ← readout.readsQueue state, charged target, stored])
  apply WP.spec_bind
  · exact offered
  · rintro ⟨event, updated, next⟩ receipt
    exact (WP.spec_ok _).mpr receipt

section NativePump

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Reduction" => reduction.ReductionJob ReductionState
local notation "Work" => RuntimeConsume.Work Job Row Reduction Key

/-- The production adapter uses the checked offer and the shared producer
service. The callback readouts describe only the fields each handler or
failure latch accesses. -/
structure PumpReadout (pump : queue.Pump S Work Effect Error)
    (service : RuntimeProducer.ServiceView S Work Effect Error)
    (pending : S → List (queue.Ticketed Work)) (first allocated : S → U64)
    (rows : S → List Row) (wellFormed failed closed : S → Prop) (invalid : Error) where
  offer : OfferReadout pump service pending first allocated rows wellFormed
  native : producer.Service S Job (publication.RowPublication Row) Reduction Key Effect Error
  closing : completion.TableClosure S Error
  notified : Effect
  handler : RuntimeProducer.ServiceLaws native closing service wellFormed notified
  owns : ∀ work, service.owner work = RuntimeProducer.workOwner work
  stops : ∀ state, wellFormed state → pump.stopped state ⦃ flag => flag = true ↔ failed state ∨ closed state ⦄
  runs : ∀ state work, pump.run state work = producer.service native closing state work invalid notified
  latch : ∀ state error, wellFormed state → pump.fail state error ⦃ out =>
    wellFormed out.2 ∧ failed out.2 ∧ pending out.2 = pending state ∧ rows out.2 = rows state ⦄
  consume : RuntimeConsume.Readout service pending first allocated rows
  rootDispatch : RuntimeRootDispatch.Readout consume.storage first allocated rows
  activation : RuntimeActivationDispatch.Readout service pending first allocated rows consume.storage
    (RuntimeActivationDispatch.RegistryPort.ofNative rootDispatch.subscription rootDispatch.watchError)
  component : RuntimeComponentDispatch.Readout service pending first allocated rows consume.storage closing invalid wellFormed
  componentRequest : RuntimeComponentRequest.Readout service pending first allocated rows consume.storage
  resume : RuntimeResumeActivation.Readout consume.storage first allocated rows
  closeReaders : RuntimeCloseReaders.Readout service pending first allocated rows consume.storage closing invalid wellFormed
  kernel : RuntimeKernel.Readout service pending first allocated rows consume.storage
  pair : RuntimePair.Readout service pending first allocated rows consume.storage
  reduction : RuntimeReduction.Readout service pending first allocated rows consume.storage
  deliveryWork : delivery.DeliveryWork Work
  wake : RuntimeWake.Readout consume.storage deliveryWork first allocated rows
  publication : RuntimePublication.PublicationReadout service pending deliveryWork consume.storage.fifo
  publicationAgenda : RuntimePublication.PublicationAgendaReadout consume.storage publication first allocated rows
  retireFrame : ∀ state target remaining after, service.installed state target remaining after →
    pending after = pending state ∧ first after = first state ∧ allocated after = allocated state ∧
      rows after = rows state
  closureSeal : ∀ state target result after, service.closure.sealTable state target result after →
    rootDispatch.host.«seal» state target = .ok (result, after)

namespace PumpReadout

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : RuntimeProducer.ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64}
  {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}

private theorem sealFrame (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {target : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before target result after) :
    RuntimeConsume.Frame service pending first allocated rows before after := by
  have native := readout.rootDispatch.seal_frame before target
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at native
  exact native

private theorem checks (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid) :
    RuntimeRelay.ClosureAgendaAt service.closure pending first allocated (RuntimeConsume.rowWork service) where
  activation := fun _ _ _ _ _ resumed => (readout.resume.resume_steps resumed).1.1
  sealTable := fun _ _ _ _ sealed => (readout.sealFrame sealed).1
  component := fun _ _ _ _ requested => (readout.componentRequest.component_frame requested).1
  root := fun _ _ _ _ observed => (readout.rootDispatch.observe_steps observed).1

private theorem closeRows
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (target : Usize) (result : core.result.Result Unit Error) (after : S)
    (checked : service.checked before target result after) : rows after = rows before := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => rfl
  | rootFailed _ observed | rootOwns _ observed =>
    exact (readout.rootDispatch.observe_steps observed).2
  | localCheck _ reported decision =>
    apply Eq.trans _ (readout.rootDispatch.observe_steps reported).2
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => rfl
    | resume _ _ _ scheduled => exact (readout.resume.resume_steps scheduled).1.2
    | sealedReady _ _ _ sealed => exact (readout.sealFrame sealed).2
    | component _ _ _ _ requested => exact (readout.componentRequest.component_frame requested).2

/-- Classify new tickets after the pump removes its head. Retirement
and the failure latch preserve the queue. The final closure check
supplies its own queue receipt. -/
theorem queue_delta (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {permits : queue.Ticketed Work → Prop}
    (ready : BoundaryAt service pending first allocated wellFormed failed before)
    (step : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after)
    (dispatch : ∀ head running result sent, head ∈ pending before →
      pump.offer before = .ok (.Ready head.work, running) → wellFormed running →
      service.dispatched running head.work result sent →
      RuntimeQueue.NewTickets (pending running) (pending sent) permits)
    (close : ∀ prior target result next, service.checked prior target result next →
      RuntimeQueue.NewTickets (pending prior) (pending next) permits) :
    RuntimeQueue.NewTickets (pending before) (pending after) permits := by
  obtain ⟨live, head, running, result, serviced, front, popped, _, served, returned, _, _⟩ := step
  have offer := readout.offer.offers before ready.1 (ready.2.resolve_left fun fault => live (.inl fault))
  rw [popped, WP.spec_ok] at offer
  have taken : RuntimeQueue.NewTickets (pending before) (pending running) permits :=
    fun _ queued => .inl (front.symm ▸ List.mem_cons_of_mem head queued)
  have headAt : head ∈ pending before := by rw [front]; exact List.mem_cons_self
  have issued : RuntimeQueue.NewTickets (pending running) (pending serviced) permits := by
    cases served with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual | underflow _ actual _ _ =>
      exact dispatch head running _ _ headAt popped offer.1.1 actual
    | retired _ actual _ _ installed _ checked =>
      exact ((dispatch head running _ _ headAt popped offer.1.1 actual).trans
        (.stable (readout.retireFrame _ _ _ _ installed).1)).trans (close _ _ _ _ checked)
  cases result with
  | Ok _ => exact returned.symm ▸ taken.trans issued
  | Err _ => exact (taken.trans issued).trans (.stable returned.2.2.1)

end PumpReadout

private theorem PumpReadout.dispatch_steps {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {work : Work} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before work result after) :
    Relation.ReflTransGen (RuntimeConsume.Step service pending first allocated) before after ∧
      rows before <+: rows after := by
  cases work with
  | Activate _ =>
    obtain ⟨agenda, kept⟩ := readout.activation.activation_steps none dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | ResumeActivation _ instruction =>
    obtain ⟨agenda, kept⟩ := readout.activation.activation_steps (some instruction) dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | Consume source reader =>
    obtain ⟨agenda, kept⟩ := readout.consume.consume_steps readout.checks readout.closeRows dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | Kernel target id job enforce =>
    obtain ⟨agenda, kept⟩ := readout.kernel.kernel_steps dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | Join pair =>
    obtain ⟨agenda, kept⟩ := readout.pair.join_steps dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | Reduce target job =>
    obtain ⟨agenda, kept⟩ := readout.reduction.reduce_steps dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | Publish target held => exact readout.publicationAgenda.dispatch_agenda dispatched
  | Wake source next limit =>
    obtain ⟨agenda, kept⟩ := readout.wake.dispatch_agenda dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | CloseReaders source next limit =>
    obtain ⟨agenda, kept⟩ := readout.closeReaders.dispatch_agenda readout.handler.check readout.checks readout.closeRows
      ready dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | CheckClose target =>
    obtain ⟨checked, ran, _⟩ := (readout.handler.notice before target result after).mp dispatched
    have kept := readout.closeRows before target checked after ran
    exact ⟨RuntimeRelay.closure_agenda_steps readout.checks ran, kept.symm ▸ List.prefix_rfl⟩
  | Closure =>
    obtain ⟨agenda, kept⟩ := readout.component.closure_steps readout.handler.check readout.checks readout.closeRows
      (fun _ _ _ _ sealed => (readout.sealFrame sealed).2) ready dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | BuildCompletion =>
    obtain ⟨agenda, kept⟩ := readout.rootDispatch.build_steps dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩
  | CopyCompletion _ =>
    obtain ⟨agenda, kept⟩ := readout.rootDispatch.copy_steps dispatched
    exact ⟨agenda, kept.symm ▸ List.prefix_rfl⟩

theorem PumpReadout.laws {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid) :
    PumpLaws pump
      (BoundaryAt service pending first allocated wellFormed failed)
      (fun state => failed state ∨ closed state) wellFormed
      (fun state work => wellFormed state ∧ AgendaAt service pending first allocated state (service.owner work))
      (fun state work result after => RuntimeProducer.ServiceStep service state work invalid result after)
      pending rows := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro state good
    exact readout.stops state good.1
  · intro state good active
    obtain aligned := good.2.resolve_left fun fault => active (.inl fault)
    exact readout.offer.offers state good.1 aligned
  · intro state work ready
    rw [readout.runs]
    apply WP.spec_mono (RuntimeProducer.service_spec readout.handler state work invalid ready.1 (readout.owns work))
    rintro ⟨result, after⟩ ⟨well, ran⟩
    have ⟨appended, retained⟩ := ran.appends pending rows (fun result done routed => by
      obtain ⟨agenda, kept⟩ := readout.dispatch_steps ready.1 routed
      exact ⟨RuntimeRelay.agenda_steps_prefix agenda, kept⟩)
      (fun s target remaining done installed => by
      obtain ⟨queue, _, _, keepRows⟩ := readout.retireFrame s target remaining done installed
      exact ⟨queue, keepRows⟩) (fun s target result done closure =>
        ⟨RuntimeRelay.agenda_steps_prefix (RuntimeRelay.closure_agenda_steps readout.checks closure),
          readout.closeRows s target result done closure⟩)
    refine ⟨?_, ran, appended, retained⟩
    cases result with
    | Err _ => exact well
    | Ok effect =>
      refine ⟨well, .inr (service_accounts_retirement ran ⟨effect, rfl⟩ pending first allocated ?_ ?_ ?_)⟩
      · intro done found routed
        have classified := funext readout.owns
        have prior := ready.2
        rw [AgendaAt, classified] at prior
        simpa only [RuntimeRelay.AgendaAccounting, classified] using
          RuntimeRelay.agenda_steps_accounted (readout.dispatch_steps ready.1 routed).1 prior
      · intro s target remaining done installed
        obtain ⟨queue, start, stop, _⟩ := readout.retireFrame s target remaining done installed
        exact ⟨queue, start, stop⟩
      · intro s target done closure contiguous charged
        have classified := funext readout.owns
        have prior : AgendaAt service pending first allocated s none := ⟨contiguous, charged⟩
        rw [AgendaAt, classified] at prior
        simpa only [RuntimeRelay.AgendaAccounting, classified] using
          RuntimeRelay.closure_preserves_accounting readout.checks closure prior
  · intro state error well
    exact WP.spec_mono (readout.latch state error well) fun _ ⟨good, fault, sameWork, sameRows⟩ =>
      ⟨⟨good, .inl fault⟩, .inl fault, sameWork, sameRows⟩

/-- A nonfailed boundary identifies the successful native service of its
FIFO head. The other native return would have latched an error. -/
theorem PumpReadout.successful {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} (ready : BoundaryAt service pending first allocated wellFormed failed before)
    (step : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after)
    (noFault : ¬ failed after) :
    ∃ head running event,
      pending before = head :: pending running ∧
      pump.offer before = .ok (.Ready head.work, running) ∧ wellFormed running ∧
      RuntimeProducer.ServiceStep service running head.work invalid (.Ok event) after ∧
      pending running <+: pending after := by
  obtain ⟨live, head, running, result, serviced, front, popped, _, served, returned, appended, _, called⟩ := step
  have offered := readout.offer.offers before ready.1 (ready.2.resolve_left (fun fault => live (.inl fault)))
  rw [popped, WP.spec_ok] at offered
  cases result with
  | Ok effect =>
    subst after
    exact ⟨head, running, effect, front, popped, offered.1.1, served, appended⟩
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _⟩ := returned
    have ran := readout.laws.work running head.work offered.1
    rw [called, WP.spec_ok] at ran
    have failure := readout.latch serviced error ran.1
    rw [latched, WP.spec_ok] at failure
    exact (noFault failure.2.1).elim

end NativePump

section InstructionTape

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

/-- Field writes by the engine outside the native completion-layer build. -/
structure TapeWrites {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid) : Prop where
  offer : ∀ before updated next,
    readout.rootDispatch.tape (readout.offer.install before updated next) = readout.rootDispatch.tape before
  latch : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    readout.rootDispatch.tape after = readout.rootDispatch.tape before
  ordinary : ∀ before work result after, (match work with
      | .BuildCompletion | .CopyCompletion _ | .CheckClose _ => False
      | _ => True) →
    service.dispatched before work result after → readout.rootDispatch.tape after = readout.rootDispatch.tape before
  retire : ∀ before owner remaining after, service.installed before owner remaining after →
    readout.rootDispatch.tape after = readout.rootDispatch.tape before
  resume : ∀ before owner instruction result after, service.closure.resume before owner instruction result after →
    readout.rootDispatch.tape after = readout.rootDispatch.tape before
  component : ∀ before owner result after, service.closure.component before owner result after →
    readout.rootDispatch.tape after = readout.rootDispatch.tape before

/-- A table closure preserves the instruction prefix, including when the
root observer or the following local action reports an error. -/
theorem TapeWrites.checked_prefix {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    (writes : TapeWrites readout) {prior next : S} {owner : Usize} {reply : core.result.Result Unit Error}
    (checked : service.checked prior owner reply next) :
    (readout.rootDispatch.tape prior).val <+: (readout.rootDispatch.tape next).val := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact List.prefix_rfl
  | rootFailed _ observed | rootOwns _ observed => exact readout.rootDispatch.observe_tape_prefix observed
  | @localCheck intermediate _ _ _ observed decision =>
    apply (readout.rootDispatch.observe_tape_prefix observed).trans
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact List.prefix_rfl
    | resume _ _ _ resumed => exact (writes.resume _ _ _ _ _ resumed).symm ▸ List.prefix_rfl
    | component _ _ _ _ requested => exact (writes.component _ _ _ _ requested).symm ▸ List.prefix_rfl
    | sealedReady _ _ _ sealed =>
      have native := readout.rootDispatch.seal_tape_prefix intermediate owner
      rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at native
      exact native

/-- Dispatch either extends the completion tape or frames it. -/
theorem TapeWrites.dispatch_prefix {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    (writes : TapeWrites readout) {before after : S} {work : Work} {result : core.result.Result Effect Error}
    (actual : service.dispatched before work result after) :
    (readout.rootDispatch.tape before).val <+: (readout.rootDispatch.tape after).val := by
  cases work with
  | BuildCompletion => exact readout.rootDispatch.build_tape_prefix actual
  | CopyCompletion _ => exact readout.rootDispatch.copy_tape_prefix actual
  | CheckClose owner =>
    obtain ⟨_, checked, _⟩ := (readout.handler.notice before owner result after).mp actual
    exact writes.checked_prefix checked
  | _ => exact (writes.ordinary _ _ _ _ (by trivial) actual).symm ▸ List.prefix_rfl

/-- The recorded dequeue and failure latch keep the tape. A layer build
extends it before the post-dispatch steps install their results. -/
theorem TapeWrites.step_prefix {pump : queue.Pump S Work Effect Error}
    {service : RuntimeProducer.ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    (writes : TapeWrites readout) {before after : S}
    (step : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after) :
    (readout.rootDispatch.tape before).val <+: (readout.rootDispatch.tape after).val := by
  obtain ⟨_, head, running, result, serviced, _, offered, _, routed, returned, _, _⟩ := step
  have offeredFrame : readout.rootDispatch.tape running = readout.rootDispatch.tape before := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
    rw [installed]
    exact writes.offer before updated next
  have workFrame : (readout.rootDispatch.tape running).val <+: (readout.rootDispatch.tape serviced).val := by
    cases routed with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact writes.dispatch_prefix actual
    | retired _ actual _ _ installed _ checked =>
      have kept := writes.checked_prefix checked
      rw [writes.retire _ _ _ _ installed] at kept
      exact (writes.dispatch_prefix actual).trans kept
  have lastFrame : readout.rootDispatch.tape after = readout.rootDispatch.tape serviced := by
    cases result with
    | Ok _ => rw [returned]
    | Err error =>
      obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
      exact writes.latch serviced error effect after latched
  rw [← offeredFrame, lastFrame]
  exact workFrame

end InstructionTape

theorem Runs.rows_prefix {S Row : Type} {offered : S → S → Prop} {rows : S → List Row}
    (keeps : ∀ before after, offered before after → ∃ added, rows after = rows before ++ added)
    {n first final} (run : Runs offered n first final) : ∃ added, rows final = rows first ++ added := by
  induction run with
  | zero _ => exact ⟨[], by simp⟩
  | snoc _ pulse ih =>
    obtain ⟨old, before⟩ := ih
    obtain ⟨fresh, after⟩ := keeps _ _ pulse
    exact ⟨old ++ fresh, by rw [after, before, List.append_assoc]⟩

variable {S Task : Type} {offered : S → S → Prop} {queue : S → List Task}

theorem Runs.keeps_queued (fifo : ∀ before after, offered before after →
    ∃ task, FifoStep (queue before) task (queue after))
    {n first final offset task} (run : Runs offered n first final)
    (pending : (queue first)[offset]? = some task) (stillQueued : n ≤ offset) :
    (queue final)[offset - n]? = some task := by
  induction run with
  | zero _ => simpa using pending
  | @snoc n first before after run pulse ih =>
    obtain ⟨_, waiting, added, oldQueue, nextQueue⟩ := fifo before after pulse
    have old := ih pending (by omega)
    rw [oldQueue, show offset - n = (offset - (n + 1)) + 1 by omega] at old
    simp only [List.getElem?_cons_succ] at old
    rw [nextQueue, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]
    exact old

theorem Runs.visits_queued (fifo : ∀ before after, offered before after →
    ∃ task, FifoStep (queue before) task (queue after))
    {n first final offset task} (run : Runs offered n first final)
    (pending : (queue first)[offset]? = some task) (served : offset < n) :
    ∃ before after, Runs offered offset first before ∧ offered before after ∧
      FifoStep (queue before) task (queue after) := by
  induction run with
  | zero _ => omega
  | @snoc n first before after run pulse ih =>
    by_cases visited : offset < n
    · exact ih pending visited
    · have same : offset = n := by omega
      have current := run.keeps_queued fifo pending (by omega)
      obtain ⟨head, waiting, added, oldQueue, nextQueue⟩ := fifo before after pulse
      have atFront : head = task := by simpa [same, oldQueue] using current
      exact ⟨before, after, same ▸ run, pulse, waiting, added, atFront ▸ oldQueue, nextQueue⟩

private theorem loop_spec {S Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {offered : S → S → Prop} {idle : S → Prop}
    {rows : S → List Row} {status : S → Status} (laws : ServiceAt service valid offered idle rows status)
    (state : S) (work : Usize) (initial : valid state) :
    advance.advance_loop service state work 0#usize ⦃ out =>
      valid out.1 ∧ out.2.val ≤ work.val ∧ Runs offered out.2.val state out.1 ∧
        (out.2.val < work.val → idle out.1) ⦄ := by
  unfold advance.advance_loop
  let Inv : S × Usize → Prop := fun (current, spent) =>
    valid current ∧ spent.val ≤ work.val ∧ Runs offered spent.val state current
  apply loop.spec_decr_nat (fun st : S × Usize => work.val - st.2.val) Inv
  · rintro ⟨current, spent⟩ ⟨good, bound, trace⟩
    unfold advance.advance_loop.body
    dsimp only
    split
    · rename_i hasWork
      refine WP.spec_bind (laws.pump current good) ?_
      rintro ⟨dispatched, next⟩ receipt
      cases dispatched with
      | none =>
        obtain ⟨rfl, stopped⟩ : next = current ∧ idle current := by simpa using receipt
        simpa [WP.spec_ok] using And.intro good (And.intro bound (And.intro trace (fun _ => stopped)))
      | some served =>
        cases served
        have continued : valid next ∧ offered current next := by simpa using receipt
        step with Usize.add_spec (x := spent) (y := 1#usize) (by scalar_tac) as ⟨nextSpent, counted⟩
        have grows : nextSpent.val = spent.val + 1 := by scalar_tac
        exact ⟨⟨continued.1, by scalar_tac, grows ▸ trace.snoc continued.2⟩, by scalar_tac⟩
    · simp only [WP.spec_ok]
      exact ⟨good, bound, trace, fun more => False.elim (by scalar_tac)⟩
  · exact ⟨initial, Nat.zero_le _, .zero state⟩

/-- The production advance observes exactly a prefix of the pump offers.
Its emission range names the newly appended root rows, even across a pause. -/
theorem advance_spec {S Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {offered : S → S → Prop} {idle : S → Prop}
    {rows : S → List Row} {status : S → Status} (laws : ServiceAt service valid offered idle rows status)
    (state : S) (work : Usize) (initial : valid state) :
    advance.advance service state work ⦃ (report, final) =>
      valid final ∧ report.spent.val ≤ work.val ∧ Runs offered report.spent.val state final ∧
      (report.spent.val < work.val → idle final) ∧ report.status = status final ∧
      report.first.val = (rows state).length ∧ report.end.val = (rows final).length ∧
      ∃ added, rows final = rows state ++ added ∧ report.end.val = report.first.val + added.length ⦄ := by
  unfold advance.advance
  step with laws.count state initial as ⟨first, start⟩
  step with loop_spec laws state work initial as ⟨final, spent, good, bound, run, stopped⟩
  step with laws.statusAt final good as ⟨observed, readsStatus⟩
  step with laws.count final good as ⟨last, finish⟩
  obtain ⟨added, appends⟩ := run.rows_prefix laws.keepsRows
  refine ⟨good, bound, run, stopped, readsStatus, start, finish, added, appends, ?_⟩
  rw [finish, start, appends, List.length_append]

/-- An obligation already in the queue is visited within its FIFO position
when the caller supplies that many credits and the query still requires service. -/
theorem advance_visits_queued {Status Row : Type} {service : advance.Service S Status}
    {valid : S → Prop} {idle retired : S → Prop} {rows : S → List Row} {status : S → Status}
    (laws : ServiceAt service valid offered idle rows status)
    (fifo : ∀ before after, offered before after → ∃ task, FifoStep (queue before) task (queue after))
    (stops : ∀ state, valid state → idle state → queue state = [] ∨ retired state)
    (state : S) (work : Usize) (initial : valid state) {offset : Nat} {task : Task}
    (pending : (queue state)[offset]? = some task) (credit : offset < work.val) :
    advance.advance service state work ⦃ (_, final) => retired final ∨
      ∃ before after, Runs offered offset state before ∧ offered before after ∧
        FifoStep (queue before) task (queue after) ⦄ := by
  apply WP.spec_mono (advance_spec laws state work initial)
  rintro ⟨report, final⟩ ⟨good, _, run, stopped, _⟩
  by_cases enough : offset < report.spent.val
  · exact Or.inr (run.visits_queued fifo pending enough)
  · rcases stops final good (stopped (by omega)) with empty | failure
    · have unread := run.keeps_queued fifo pending (by omega)
      simp [empty] at unread
    · exact Or.inl failure

end RwLogVerified.RuntimeAdvance
