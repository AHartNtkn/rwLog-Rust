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

end RwLogVerified.RuntimeRootDrain
