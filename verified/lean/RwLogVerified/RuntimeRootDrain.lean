import RwLogVerified.RuntimeLayerService
import RwLogVerified.RuntimeLocalDrain

/-! The final copy and any publication work it leaves use the same owned
retirement and closure check as the rest of the runtime. -/

namespace RwLogVerified.RuntimeRootDrain

open Aeneas Aeneas.Std rwlog_agenda
open RwLog.Runtime.SchedulerInvariant
open completion (RootPhase)
open RuntimeRootCompletion (Effects ObservedAt)
open RuntimeLayerService (CopyRun PrefixSubmitted)
open RuntimeProducer (ServiceView ServiceStep Owed)
open RuntimeCompletion (ClosureView ClosureStep)

/-- Physical projections of the root's retirement, closure check, and
already-extracted root observer. A Drain check starts in Drain because
the closure callback does not install that phase. -/
structure DrainClosure {State Work Effect Error : Type}
    (view : Effects State) (service : ServiceView State Work Effect Error)
    (closure : ClosureView State Error) (phase : State → RootPhase) (root : Usize) : Prop where
  tableCheck : ∀ retired next, service.checked retired root (.Ok ()) next →
    ClosureStep closure retired root (.Ok ()) next
  count : ∀ current amount, service.outstanding current root = some amount →
    view.rowWork current root = amount
  countGrows : ∀ retired next previous after,
    service.outstanding retired root = some previous → service.checked retired root (.Ok ()) next →
    service.outstanding next root = some after → previous.val ≤ after.val
  entry : ∀ retired next, service.checked retired root (.Ok ()) next →
    phase next = .Drain → service.outstanding retired root = some 0#usize →
      phase retired = .Drain ∧ closure.sealed retired root = .Ok false
  observed : ∀ retired next choice, phase retired = .Drain →
    closure.observeRoot retired root choice next →
      choice = .Ok true ∧ ObservedAt view retired root .Drain .Drain next
  sealed : ∀ retired next, view.sealRoot retired root next → view.closed next root = true

theorem DrainClosure.seals_after_idle_check {State Work Effect Error : Type}
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {closure : ClosureView State Error} {phase : State → RootPhase} {root : Usize}
    (laws : DrainClosure view service closure phase root) {retired next : State}
    (checked : service.checked retired root (.Ok ()) next)
    (draining : phase next = .Drain) (idle : service.outstanding retired root = some 0#usize) :
    phase retired = .Drain ∧ view.rowWork retired root = 0#usize ∧
      view.sealRoot retired root next ∧ view.closed next root = true := by
  obtain ⟨inDrain, openTable⟩ := laws.entry retired next checked draining idle
  have rowIdle := laws.count retired _ idle
  have table := laws.tableCheck retired next checked
  have sealed : view.sealRoot retired root next := by
    cases table with
    | alreadySealed read => simp [openTable] at read
    | rootOwns _ observation =>
      have didSeal := (laws.observed retired next _ inDrain observation).2.2
      simpa only [rowIdle, ite_true] using didSeal
    | localCheck _ observation _ =>
      cases (laws.observed retired _ _ inDrain observation).1
  exact ⟨inDrain, rowIdle, sealed, laws.sealed retired next sealed⟩

/-- Continued service of the root-owned work after Copy. The rank
restriction starts in Drain, where unrelated tickets can still run. -/
structure DrainService {State Work Effect Error Rank : Type} [LT Rank]
    (view : Effects State) (service : ServiceView State Work Effect Error)
    (state running : Nat → State) (phase : State → RootPhase) (root : Usize)
    (pending : Nat → List (queue.Ticketed Work)) (offered : Nat → Option (queue.Ticketed Work))
    (rank : Work → Rank) (start : Nat) : Prop where
  fifo : ∀ tick, view.closed (state tick) root = false → ∀ first rest, pending tick = first :: rest →
    offered tick = some first ∧ FifoStep (pending tick) first (pending (tick + 1))
  offeredOpen : ∀ tick job, offered tick = some job → view.closed (state tick) root = false
  sealPersists : ∀ tick, view.closed (state tick) root = true → view.closed (state (tick + 1)) root = true
  sealedIdle : ∀ tick, view.closed (state tick) root = true → view.rowWork (state tick) root = 0#usize
  stays : ∀ tick, phase (state tick) = .Drain → phase (state (tick + 1)) = .Drain
  descendants : ∀ tick job rest added, phase (state tick) = .Drain →
    offered tick = some job → pending tick = job :: rest → pending (tick + 1) = rest ++ added →
    ∀ next ∈ added, service.owner next.work = some root →
      service.owner job.work = some root ∧ rank next.work < rank job.work
  accounted : ∀ tick, start ≤ tick → (view.rowWork (state tick) root).val =
    Owed service.owner root (pending tick) none
  count : ∀ tick, start ≤ tick → service.outstanding (state tick) root = some (view.rowWork (state tick) root)
  dispatched : ∀ tick job, start ≤ tick → offered tick = some job →
    ∃ invalid event, ServiceStep service (running tick) job.work invalid (.Ok event) (state (tick + 1))

/-- The work projection preserves FIFO service up to the root seal. -/
theorem DrainService.work_fifo {State Work Effect Error Rank : Type} [LT Rank]
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {pending : Nat → List (queue.Ticketed Work)} {offered : Nat → Option (queue.Ticketed Work)}
    {rank : Work → Rank} {start : Nat}
    (run : DrainService view service state running phase root pending offered rank start)
    (tick : Nat) (openRoot : view.closed (state tick) root = false)
    (first : Work) (rest : List Work) (front : (pending tick).map (·.work) = first :: rest) :
    (offered tick).map (·.work) = some first ∧
      FifoStep ((pending tick).map (·.work)) first ((pending (tick + 1)).map (·.work)) := by
  cases waiting : pending tick with
  | nil => simp [waiting] at front
  | cons job restTickets =>
    have head : job.work = first := by
      rw [waiting, List.map_cons] at front
      exact (List.cons.inj front).1
    have ⟨served, suffix, added, queueBefore, queueAfter⟩ := run.fifo tick openRoot job restTickets waiting
    have tail : restTickets = suffix := (List.cons.inj (waiting.symm.trans queueBefore)).2
    refine ⟨by simp [served, head], suffix.map (·.work), added.map (·.work), ?_, ?_⟩
    · simp [head, tail]
    · simp [queueAfter]

/-- Complete the captured copy, then seal at its final owned retirement
or at the final retirement of the work it leaves. The sealed snapshot
still has the submission receipt for every row in the copied prefix. -/
theorem copy_drains_to_seal {State Work Effect Error Rank : Type} [Preorder Rank] [WellFoundedLT Rank]
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {closure : ClosureView State Error} {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {pending : Nat → List (queue.Ticketed Work)} {offered : Nat → Option (queue.Ticketed Work)}
    {rank : Work → Rank} {copy : Work} {start : Nat} {source first limit : Usize}
    (copyRun : CopyRun view state running phase root (fun tick => (pending tick).map (·.work))
      (fun tick => (offered tick).map (·.work)) copy)
    (run : DrainService view service state running phase root pending offered rank start)
    (closing : DrainClosure view service closure phase root)
    (ownedCopy : service.owner copy = some root)
    (copying : phase (state start) = .Copy source first limit)
    (queued : copy ∈ (pending start).map (·.work)) :
    ∃ drained tick job retired,
      start < drained ∧ drained ≤ tick + 1 ∧
      phase (state drained) = .Drain ∧ phase (state (tick + 1)) = .Drain ∧
      offered tick = some job ∧ service.owner job.work = some root ∧
      phase retired = .Drain ∧ view.rowWork retired root = 0#usize ∧
      service.checked retired root (.Ok ()) (state (tick + 1)) ∧
      view.sealRoot retired root (state (tick + 1)) ∧ view.closed (state (tick + 1)) root = true ∧
      view.rowWork (state (tick + 1)) root = 0#usize ∧
      (∀ earlier, earlier < tick + 1 → view.closed (state earlier) root = false) ∧
      PrefixSubmitted view running root source first limit start (tick + 1) := by
  obtain ⟨drained, afterStart, drainPhase, lastCopy, copied⟩ := copyRun.submits_prefix copying queued
  have stays (tick : Nat) (later : drained ≤ tick) : phase (state tick) = .Drain := by
    induction tick, later using Nat.le_induction with
    | base => exact drainPhase
    | succ tick _ ih => exact run.stays tick ih
  let rowWork := fun tick => view.rowWork (state tick) root
  have openWhenBusy (tick : Nat) (busy : (rowWork tick).val ≠ 0) : view.closed (state tick) root = false := by
    cases lifecycle : view.closed (state tick) root
    · rfl
    · exact (busy (by simp [rowWork, run.sealedIdle tick lifecycle])).elim
  have serviced : ∃ tick job, start ≤ tick ∧ drained ≤ tick + 1 ∧ offered tick = some job ∧
      service.owner job.work = some root ∧ (rowWork (tick + 1)).val = 0 := by
    by_cases idle : (rowWork drained).val = 0
    · have next : drained - 1 + 1 = drained := by omega
      cases actual : offered (drained - 1) with
      | none => simp [actual] at lastCopy
      | some job =>
        have same : job.work = copy := by simpa only [actual, Option.map_some, Option.some.injEq] using lastCopy
        exact ⟨drained - 1, job, by omega, by omega, actual, same ▸ ownedCopy, next ▸ idle⟩
    · have accounted : ∀ tick, drained ≤ tick → (rowWork tick).val =
          Owed service.owner root (pending tick) none := fun tick later => run.accounted tick (by omega)
      have settles : ∃ done, drained ≤ done ∧ (rowWork done).val = 0 := by
        by_contra unsettled
        have busyLater (tick : Nat) (later : drained ≤ tick) : (rowWork tick).val ≠ 0 :=
          fun zero => unsettled ⟨tick, later, zero⟩
        have fifo : Continues (fun offset => pending (drained + offset))
            (fun offset => offered (drained + offset)) := by
          intro offset job rest waiting
          have openRoot := openWhenBusy (drained + offset) (busyLater _ (by omega))
          simpa only [Nat.add_assoc] using run.fifo (drained + offset) openRoot job rest waiting
        obtain ⟨offset, _, done⟩ := RuntimeLocalDrain.accounted_work_drains service.owner root rank
          (fun offset => pending (drained + offset)) (fun offset => offered (drained + offset)) fifo 0
          (by
            intro offset job rest added _ served waiting next
            exact run.descendants (drained + offset) job rest added (stays _ (by omega)) served waiting
              (by simpa only [Nat.add_assoc] using next))
          (fun offset => rowWork (drained + offset)) (fun offset _ => accounted _ (by omega))
        exact unsettled ⟨drained + offset, by omega, done⟩
      obtain ⟨tick, job, afterDrain, offeredAt, owned, finalIdle⟩ :=
        RuntimeLocalDrain.last_owned_dispatch service.owner root pending offered rowWork
          (fun tick busy => run.fifo tick (openWhenBusy tick busy)) accounted idle settles
      exact ⟨tick, job, by omega, by omega, offeredAt, owned, finalIdle⟩
  obtain ⟨tick, job, since, afterDrain, offeredAt, owned, finalIdle⟩ := serviced
  obtain ⟨invalid, effect, receipt⟩ := run.dispatched tick job since offeredAt
  have zero : rowWork (tick + 1) = 0#usize := UScalar.eq_of_val_eq finalIdle
  have outstanding : service.outstanding (state (tick + 1)) root = some 0#usize :=
    (run.count (tick + 1) (by omega)).trans (congrArg some zero)
  obtain ⟨retired, idle, checked⟩ := receipt.checks_idle ⟨effect, rfl⟩ owned outstanding closing.countGrows
  have finalPhase := stays (tick + 1) afterDrain
  obtain ⟨retiredPhase, retiredWork, sealedAt, sealed⟩ := closing.seals_after_idle_check checked finalPhase idle
  have openBefore (earlier : Nat) (beforeFinal : earlier < tick + 1) : view.closed (state earlier) root = false := by
    cases lifecycle : view.closed (state earlier) root
    · rfl
    · have remains (now : Nat) (later : earlier ≤ now) : view.closed (state now) root = true := by
        induction now, later using Nat.le_induction with
        | base => exact lifecycle
        | succ now _ ih => exact run.sealPersists now ih
      have staysClosed := remains tick (by omega)
      rw [run.offeredOpen tick job offeredAt] at staysClosed
      cases staysClosed
  refine ⟨drained, tick, job, retired, afterStart, afterDrain, drainPhase, finalPhase, offeredAt, owned,
    retiredPhase, retiredWork, checked, sealedAt, sealed, zero, openBefore, ?_⟩
  intro row fromFirst beforeLimit
  obtain ⟨submitted, sinceStart, beforeDrain, evidence⟩ := copied row fromFirst beforeLimit
  exact ⟨submitted, sinceStart, by omega, evidence⟩

def CopyPhase (phase : RootPhase) : Prop :=
  ∃ source index limit, phase = .Copy source index limit

def TakesOver (phase : RootPhase) : Prop := CopyPhase phase ∨ phase = .Drain

private theorem observed_copy_scheduled {State : Type} {view : Effects State}
    {before after : State} {root retained : Usize} {phase : RootPhase}
    (observed : ObservedAt view before root (.Read retained) phase after)
    (copying : CopyPhase phase) : view.scheduleCopy before root after := by
  cases closed : view.closed before retained
  · simp only [ObservedAt, closed, Bool.false_eq_true, ite_false] at observed
    obtain ⟨source, index, limit, changed⟩ := copying
    rw [observed.1] at changed
    cases changed
  · simp only [ObservedAt, closed, ite_true] at observed
    exact observed.2

private theorem copied_copy_scheduled {State : Type} {view : Effects State}
    {before after : State} {root source index limit : Usize} {phase : RootPhase}
    (copied : RuntimeRootCompletion.CopiedAt view before root source index limit phase after)
    (copying : CopyPhase phase) :
    ∃ published, view.scheduleCopy published root after := by
  have notDrain : phase ≠ .Drain := by
    rintro rfl
    obtain ⟨source, index, limit, impossible⟩ := copying
    cases impossible
  by_cases inRange : index.val < limit.val
  · simp only [RuntimeRootCompletion.CopiedAt, inRange, ite_true] at copied
    obtain ⟨published, _, continued⟩ := copied
    by_cases more : index.val + 1 < limit.val
    · simp only [more, ite_true] at continued
      obtain ⟨resume, _, _, scheduled⟩ := continued
      exact ⟨published, scheduled⟩
    · simp only [more, ite_false] at continued
      exact (notDrain continued.1).elim
  · simp only [RuntimeRootCompletion.CopiedAt, inRange, ite_false] at copied
    exact (notDrain copied.1).elim

/-- Successful scheduler offers up to a physical boundary. The two
phase-write laws identify the actual setters that enter Copy and Drain.
They place no direct condition on the root's resulting debt or readiness. -/
structure TakeoverPrefix {State Work Effect Error : Type}
    (view : Effects State) (service : ServiceView State Work Effect Error)
    (state running : Nat → State) (phase : State → RootPhase) (root : Usize)
    (pending : Nat → List (queue.Ticketed Work)) (offered : Nat → Option (queue.Ticketed Work))
    (copy : Work) (last : Nat) : Prop where
  initial : ¬ TakesOver (phase (state 0))
  fifo : ∀ tick < last, ∃ job, offered tick = some job ∧ view.closed (state tick) root = false ∧
    FifoStep (pending tick) job (pending (tick + 1))
  accounted : ∀ tick ≤ last, (view.rowWork (state tick) root).val = Owed service.owner root (pending tick) none
  count : ∀ tick ≤ last, service.outstanding (state tick) root = some (view.rowWork (state tick) root)
  dispatch : ∀ tick < last, ∀ job, offered tick = some job →
    ∃ invalid event, ServiceStep service (running tick) job.work invalid (.Ok event) (state (tick + 1))
  readToCopy : ∀ tick < last, ¬ CopyPhase (phase (state tick)) → CopyPhase (phase (state (tick + 1))) →
    ∃ before after retained,
      ObservedAt view before root (.Read retained) (phase (state (tick + 1))) after ∧
      (view.scheduleCopy before root after → copy ∈ (pending (tick + 1)).map (·.work))
  drainEntry : ∀ tick < last, ∀ job, offered tick = some job →
    phase (state tick) ≠ .Drain → phase (state (tick + 1)) = .Drain → job.work = copy

private theorem owner_of_last_charge {Work : Type} {owner : Work → Option Usize}
    {root : Usize} {before after : List (queue.Ticketed Work)} {job : queue.Ticketed Work}
    (fifo : FifoStep before job after) (busy : Owed owner root before none ≠ 0)
    (idle : Owed owner root after none = 0) : owner job.work = some root := by
  obtain ⟨rest, added, consumed, produced⟩ := fifo
  by_contra foreign
  apply busy
  rw [RuntimeProducer.zero_owed, consumed]
  intro entry member
  rcases List.mem_cons.mp member with rfl | tail
  · exact foreign
  · exact (RuntimeProducer.zero_owed owner root after).mp idle entry (produced.symm ▸ List.mem_append_left added tail)

private theorem keeps_queued_copy {Work : Type} {before after : List (queue.Ticketed Work)}
    {job : queue.Ticketed Work} {copy : Work} (fifo : FifoStep before job after)
    (other : job.work ≠ copy) (queued : copy ∈ before.map (·.work)) :
    copy ∈ after.map (·.work) := by
  obtain ⟨rest, added, consumed, produced⟩ := fifo
  simp only [consumed, List.map_cons, List.mem_cons] at queued
  rw [produced, List.map_append]
  exact List.mem_append_left _ (queued.resolve_left (Ne.symm other))

/-- Copy owns an unconsumed copy ticket at service boundaries. Drain
cannot retain an open zero-work root after the last owned callback. -/
theorem TakeoverPrefix.classifies {State Work Effect Error : Type}
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {closure : ClosureView State Error} {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {pending : Nat → List (queue.Ticketed Work)} {offered : Nat → Option (queue.Ticketed Work)}
    {copy : Work} {last : Nat}
    (run : TakeoverPrefix view service state running phase root pending offered copy last)
    (copyRun : CopyRun view state running phase root (fun tick => (pending tick).map (·.work))
      (fun tick => (offered tick).map (·.work)) copy)
    (closing : DrainClosure view service closure phase root) (ownedCopy : service.owner copy = some root)
    (tick : Nat) (within : tick ≤ last) :
    (CopyPhase (phase (state tick)) → copy ∈ (pending tick).map (·.work)) ∧
      (phase (state tick) = .Drain → view.closed (state tick) root = false →
        (view.rowWork (state tick) root).val ≠ 0) := by
  induction tick with
  | zero =>
    exact ⟨fun copying => (run.initial (.inl copying)).elim, fun draining _ => (run.initial (.inr draining)).elim⟩
  | succ tick ih =>
    have inPrefix : tick < last := by omega
    have prior := ih (by omega)
    obtain ⟨job, offeredAt, openBefore, fifo⟩ := run.fifo tick inPrefix
    constructor
    · intro newCopy
      by_cases wasCopy : CopyPhase (phase (state tick))
      · by_cases copied : job.work = copy
        · obtain ⟨source, index, limit, phaseAt⟩ := wasCopy
          have offeredCopy : (offered tick).map (·.work) = some copy := by simp only [offeredAt, Option.map_some, copied]
          obtain ⟨dispatched, wrote, requeue⟩ := copyRun.service tick source index limit phaseAt offeredCopy
          obtain ⟨published, scheduled⟩ := copied_copy_scheduled wrote newCopy
          exact requeue published scheduled
        · exact keeps_queued_copy fifo copied (prior.1 wasCopy)
      · obtain ⟨before, after, retained, observed, queued⟩ := run.readToCopy tick inPrefix wasCopy newCopy
        exact queued (observed_copy_scheduled observed newCopy)
    · intro drain openAfter idle
      have owned : service.owner job.work = some root := by
        by_cases oldDrain : phase (state tick) = .Drain
        · apply owner_of_last_charge fifo
          · rw [← run.accounted tick (by omega)]
            exact prior.2 oldDrain openBefore
          · rw [← run.accounted (tick + 1) within]
            exact idle
        · rw [run.drainEntry tick inPrefix job offeredAt oldDrain drain]
          exact ownedCopy
      obtain ⟨invalid, event, receipt⟩ := run.dispatch tick inPrefix job offeredAt
      have zero : view.rowWork (state (tick + 1)) root = 0#usize := UScalar.eq_of_val_eq idle
      have outstanding := (run.count (tick + 1) within).trans (congrArg some zero)
      obtain ⟨retired, beforeWork, checked⟩ := receipt.checks_idle ⟨event, rfl⟩ owned outstanding closing.countGrows
      have didSeal := (closing.seals_after_idle_check checked drain beforeWork).2.2.2
      exact Bool.noConfusion (didSeal.symm.trans openAfter)

/-- The root has producing work at every open Copy or Drain boundary. -/
theorem TakeoverPrefix.busy {State Work Effect Error : Type}
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {closure : ClosureView State Error} {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {pending : Nat → List (queue.Ticketed Work)} {offered : Nat → Option (queue.Ticketed Work)}
    {copy : Work} {last tick : Nat}
    (run : TakeoverPrefix view service state running phase root pending offered copy last)
    (copyRun : CopyRun view state running phase root (fun tick => (pending tick).map (·.work))
      (fun tick => (offered tick).map (·.work)) copy)
    (closing : DrainClosure view service closure phase root) (ownedCopy : service.owner copy = some root)
    (within : tick ≤ last) (openRoot : view.closed (state tick) root = false)
    (takeover : TakesOver (phase (state tick))) :
    (view.rowWork (state tick) root).val ≠ 0 := by
  have rules := run.classifies copyRun closing ownedCopy tick within
  rcases takeover with copying | draining
  · intro idle
    obtain ⟨job, queued, rfl⟩ := List.mem_map.mp (rules.1 copying)
    have noOwned := (RuntimeProducer.zero_owed service.owner root (pending tick)).mp
      ((run.accounted tick within).symm.trans idle)
    exact noOwned job queued ownedCopy
  · exact rules.2 draining openRoot

/-- The actual dependency check declines an open root with takeover
work, independently of the root's old reader registrations. -/
theorem busy_takeover_declines_component {Host Error : Type}
    (native : completion.ReaderFrontiers Host Error) (host : Host) (work : Usize)
    (busy : work.val ≠ 0) (awaitingProbe : Bool) (left right : Option completion.Input) :
    completion.component_dependencies native host false work awaitingProbe left right ⦃ result =>
      result = .Ok none ⦄ := by
  unfold completion.component_dependencies
  have nonzero : work ≠ 0#usize := fun same => busy (by simp [same])
  simp [nonzero, WP.spec_ok]

/-- A physical component visit at a successful service boundary skips the
open root as busy when the native root controller owns its publication. -/
theorem TakeoverPrefix.native_component_declines {State Work Effect Error Host ReadError : Type}
    {view : Effects State} {service : ServiceView State Work Effect Error}
    {closure : ClosureView State Error} {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {pending : Nat → List (queue.Ticketed Work)} {offered : Nat → Option (queue.Ticketed Work)}
    {copy : Work} {last tick : Nat}
    (run : TakeoverPrefix view service state running phase root pending offered copy last)
    (copyRun : CopyRun view state running phase root (fun tick => (pending tick).map (·.work))
      (fun tick => (offered tick).map (·.work)) copy)
    (closing : DrainClosure view service closure phase root) (ownedCopy : service.owner copy = some root)
    (within : tick ≤ last) (openRoot : view.closed (state tick) root = false)
    (takeover : RootPhase.owns_publication (phase (state tick)) = .ok true)
    (native : completion.ReaderFrontiers Host ReadError) (host : Host)
    (awaitingProbe : Bool) (left right : Option completion.Input) :
    completion.component_dependencies native host (view.closed (state tick) root)
      (view.rowWork (state tick) root) awaitingProbe left right ⦃ result => result = .Ok none ⦄ := by
  have controls := RuntimeRootCompletion.owns_publication_spec (phase (state tick))
  rw [takeover, WP.spec_ok] at controls
  rw [openRoot]
  exact busy_takeover_declines_component native host _ (run.busy copyRun closing ownedCopy within openRoot
    (controls.mp rfl)) awaitingProbe left right

/-- The copy admission both appends its owned ticket and invalidates a
live component walk that had already marked the target root. -/
theorem marked_copy_admission {Work G : Type} {marks : G → Usize → U64} {graph : G}
    {probe : completion.ComponentProbe} {checked : Set Usize} {owner : producer.Producer}
    {target : Usize} {waiting after : List (queue.Ticketed Work)} {allocated nextAllocated : U64} {copy : Work}
    {nextOwner : Option producer.Producer} {next : Option completion.ComponentProbe}
    (actual : RuntimeProducer.AdmissionAt waiting allocated copy (some owner) (some probe)
      (.Ok ()) after next nextAllocated nextOwner)
    (ledger : RuntimeComponent.Ledger marks graph probe checked)
    (mark : owner.mark = marks graph target)
    (watched : target ∈ probe.next.val ∨ target ∈ checked) :
    after = waiting ++ [⟨allocated, copy⟩] ∧
      ∃ debt dirty, nextOwner = some { owner with outstanding := debt } ∧
        debt.val = owner.outstanding.val + 1 ∧ next = some dirty ∧ dirty.dirty = true := by
  obtain ⟨_, queued, _, ⟨debt, record, increased⟩, notified⟩ := actual
  have watchedAt : owner.mark = probe.stamp := mark.trans ((ledger target).mpr watched)
  refine ⟨queued, debt, { probe with dirty := true }, record, increased, ?_, rfl⟩
  simpa [watchedAt] using notified

end RwLogVerified.RuntimeRootDrain
