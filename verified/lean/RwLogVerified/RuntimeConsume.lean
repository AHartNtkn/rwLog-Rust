import RwLogVerified.RuntimeJoinIndex

namespace RwLogVerified.RuntimeConsume

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeRelay (AgendaStep ClosureAgendaAt Effects ReadView ReadAt Realizes)
open RuntimeProducer (AdmissionAt ServiceView workOwner)
open queue (Ticketed)

abbrev Work (Job Row Reduce Key : Type) :=
  producer.Work Job (publication.RowPublication Row) Reduce Key

/-- A newly queued publication must satisfy the selected row predicate.
Tickets already present keep their exact payload. -/
def PublishDelta {Job Row Reduce Key : Type} (before after : List (Ticketed (Work Job Row Reduce Key)))
    (permits : Usize → Row → Prop) : Prop :=
  ∀ ticket table held, (⟨ticket, .Publish table held⟩ : Ticketed _) ∈ after →
    (⟨ticket, .Publish table held⟩ : Ticketed _) ∈ before ∨ permits table held.row

namespace PublishDelta

variable {Job Row Reduce Key : Type} {before middle after : List (Ticketed (Work Job Row Reduce Key))}
  {permits permits' : Usize → Row → Prop}

theorem stable (same : after = before) : PublishDelta before after permits := by
  subst after
  exact fun _ _ _ queued => Or.inl queued

theorem trans (first : PublishDelta before middle permits) (last : PublishDelta middle after permits) :
    PublishDelta before after permits := by
  intro ticket table held queued
  exact (last ticket table held queued).elim (first ticket table held) Or.inr

theorem mono (earlier : PublishDelta before after permits)
    (accepted : ∀ table row, permits table row → permits' table row) :
    PublishDelta before after permits' := by
  intro ticket table held queued
  exact (earlier ticket table held queued).imp id (accepted table held.row)

theorem append {ticket : U64} {task : Work Job Row Reduce Key}
    (queued : after = before ++ [⟨ticket, task⟩])
    (accepted : ∀ table held, task = .Publish table held → permits table held.row) :
    PublishDelta before after permits := by
  rw [queued]
  intro id table held found
  rcases List.mem_append.mp found with existing | added
  · exact Or.inl existing
  · have same := List.mem_singleton.mp added
    exact Or.inr (accepted table held (congrArg Ticketed.work same).symm)

end PublishDelta

/-- Observe the typed kernel constructor independently of the queue frontier. -/
def IsKernelTicket {Job Publish Reduce Key : Type}
    (ticket : Ticketed (producer.Work Job Publish Reduce Key)) : Prop :=
  ∃ target id job enforce, ticket.work = .Kernel target id job enforce

/-- New non-kernel work is immaterial to a kernel admission trace. -/
abbrev KernelDelta {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key)))
    (permits : Ticketed (producer.Work Job Publish Reduce Key) → Prop) : Prop :=
  RuntimeQueue.NewTickets before after (fun ticket => IsKernelTicket ticket → permits ticket)

abbrev NoKernel {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop :=
  KernelDelta before after (fun _ => False)

section QuietQueue

variable {Job Publish Reduce Key : Type}

/-- The appended suffix contains no positive producer activation. Resuming
an existing activation remains a separate operation. -/
def QuietQueue (before after : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop :=
  ∃ appended, after = before ++ appended ∧ ∀ id slot, (⟨id, .Activate slot⟩ : Ticketed (producer.Work Job Publish Reduce Key)) ∉ appended

variable {before middle after : List (queue.Ticketed (producer.Work Job Publish Reduce Key))}

theorem QuietQueue.same (equal : after = before) : QuietQueue before after :=
  ⟨[], by simpa only [List.append_nil] using equal, by simp⟩

theorem QuietQueue.one {ticket : Ticketed (producer.Work Job Publish Reduce Key)} (equal : after = before ++ [ticket])
    (other : ∀ slot, ticket.work ≠ .Activate slot) : QuietQueue before after := by
  refine ⟨[ticket], equal, ?_⟩
  intro id slot member
  exact other slot (congrArg queue.Ticketed.work (List.mem_singleton.mp member).symm)

theorem QuietQueue.trans (early : QuietQueue before middle) (late : QuietQueue middle after) : QuietQueue before after := by
  obtain ⟨first, written, noFirst⟩ := early
  obtain ⟨last, finished, noLast⟩ := late
  refine ⟨first ++ last, by rw [finished, written, List.append_assoc], ?_⟩
  intro id slot member
  exact (List.mem_append.mp member).elim (noFirst id slot) (noLast id slot)

end QuietQueue

/-- Observe a typed reduction ticket independently of the queue frontier. -/
def IsReductionTicket {Job Publish Reduce Key : Type}
    (ticket : Ticketed (producer.Work Job Publish Reduce Key)) : Prop :=
  ∃ target job, ticket.work = .Reduce target job

abbrev ReductionDelta {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key)))
    (permits : Ticketed (producer.Work Job Publish Reduce Key) → Prop) : Prop :=
  RuntimeQueue.NewTickets before after (fun ticket => IsReductionTicket ticket → permits ticket)

abbrev NoReduction {Job Publish Reduce Key : Type}
    (before after : List (Ticketed (producer.Work Job Publish Reduce Key))) : Prop :=
  ReductionDelta before after (fun _ => False)

/-- An exact admission introduces no reduction when its selected item has a
different constructor. -/
theorem NoReduction.of_exact {Job Publish Reduce Key : Type}
    {before after : List (Ticketed (producer.Work Job Publish Reduce Key))}
    {selected : Ticketed (producer.Work Job Publish Reduce Key)}
    (queued : RuntimeQueue.NewTickets before after (· = selected)) (different : ¬ IsReductionTicket selected) :
    NoReduction before after :=
  queued.mono (by rintro _ rfl; exact different)

abbrev rowWork {S Work Effect Error : Type} (service : ServiceView S Work Effect Error)
    (state : S) (table : Usize) : Nat :=
  ((service.outstanding state table).map UScalar.val).getD 0

section Consume

variable {S Job Row Reduce Key Effect Error : Type}

variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error} {pending : S → List (Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row}

/-- Agenda storage borrowed by the delivery callbacks. Counts come from
the same producer cells used by the native dispatcher. -/
structure StorageAt (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) where
  Queue : Type
  fifo : queue.Fifo Queue (Ticketed (Work Job Row Reduce Key))
  entries : Queue → List (Ticketed (Work Job Row Reduce Key))
  storage : S → Queue
  fifoLaw : RuntimeQueue.FifoAt fifo entries
  aligned : ∀ state, entries (storage state) = pending state
  cell : S → Usize → Option producer.Producer
  counts : ∀ state table, (cell state table).map producer.Producer.outstanding = service.outstanding state table
  debt : S → Outstanding
  probe : S → Option completion.ComponentProbe

/-- The selected producer's cell may be written by admission. The
callback frames every other cell and the already retained rows. -/
def OwnedFields (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (first : S → U64) (rows : S → List Row) (before after : S) (target : Usize) : Prop :=
  first after = first before ∧ rows after = rows before ∧
    ∀ table, table ≠ target → rowWork service after table = rowWork service before table

abbrev Step (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) :=
  AgendaStep pending first allocated (rowWork service)

abbrev Frame (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (before after : S) : Prop :=
  Relation.ReflTransGen (Step service pending first allocated) before after ∧ rows after = rows before

/-- Frame for callbacks that update solver state, a reader cursor, or
global work debt without changing the agenda or published rows. -/
structure StableFields (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (before after : S) : Prop where
  first : first after = first before
  allocated : allocated after = allocated before
  pending : pending after = pending before
  charges : ∀ target, rowWork service after target = rowWork service before target
  rows : rows after = rows before

theorem StableFields.frame {rows : S → List Row} {before after : S}
    (fields : StableFields service pending first allocated rows before after) :
    Frame service pending first allocated rows before after :=
  ⟨.single (.stable fields.first fields.allocated fields.pending fields.charges), fields.rows⟩

theorem StorageAt.owned (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : (Work Job Row Reduce Key)}
    (owner : workOwner task = some target)
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : match result with
      | .Ok () => (storage.cell before target).isSome ∧
        AdmissionAt (storage.entries (storage.storage before)) (allocated before) task (storage.cell before target)
          (storage.probe before) (.Ok ()) (storage.entries (storage.storage after)) (storage.probe after)
          (allocated after) (storage.cell after target)
      | .Err _ => storage.cell after target = storage.cell before target ∧
        storage.entries (storage.storage after) = storage.entries (storage.storage before) ∧
        allocated after = allocated before) :
    Frame service pending first allocated rows before after := by
  have physical (state : S) (table : Usize) :
      rowWork service state table = ((storage.cell state table).map (fun cell => cell.outstanding.val)).getD 0 := by
    change ((service.outstanding state table).map UScalar.val).getD 0 = _
    rw [← storage.counts state table, Option.map_map]
    rfl
  refine ⟨Relation.ReflTransGen.single ?_, fields.2.1⟩
  cases result with
  | Err error =>
    obtain ⟨sameCell, sameQueue, sameTicket⟩ := call
    refine .stable fields.1 sameTicket (by simpa only [storage.aligned] using sameQueue) ?_
    intro table
    by_cases here : table = target
    · subst table
      rw [physical, physical, sameCell]
    · exact fields.2.2 table here
  | Ok done =>
    cases done
    obtain ⟨present, admitted⟩ := call
    rw [storage.aligned, storage.aligned] at admitted
    refine AgendaStep.of_admission admitted fields.1 ?_ ?_
    · rw [owner]
      have prior := physical before target
      cases cell : storage.cell before target with
      | none => simp [cell] at present
      | some found => simpa only [cell, Option.map_some, Option.getD_some, Option.some.injEq] using prior.symm
    · intro table
      rw [owner]
      by_cases here : table = target
      · subst table
        simp only [ite_true]
        rw [physical]
        cases cell : storage.cell after target with
        | none =>
          obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp present
          have updated := admitted.2.2
          unfold RuntimeProducer.UpdatedAt at updated
          rw [read] at updated
          obtain ⟨_, ⟨owed, installed, _⟩, _⟩ := updated
          rw [installed] at cell
          contradiction
        | some found => rfl
      · simpa only [Option.some.injEq, Ne.symm here, ite_false] using fields.2.2 table here

theorem StorageAt.unowned (storage : StorageAt service pending)
    {before after : S} {task : (Work Job Row Reduce Key)} (owner : workOwner task = none)
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (sameCounts : ∀ table, rowWork service after table = rowWork service before table)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before) task none =
      .ok (result, storage.storage after, storage.probe after, allocated after, none)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task none
  rw [call, WP.spec_ok] at receipt
  change AdmissionAt (storage.entries (storage.storage before)) (allocated before) task none (storage.probe before)
    result (storage.entries (storage.storage after)) (storage.probe after) (allocated after) none at receipt
  rw [storage.aligned before, storage.aligned after] at receipt
  refine ⟨Relation.ReflTransGen.single ?_, sameRows⟩
  cases result with
  | Ok done =>
    cases done
    exact AgendaStep.of_admission receipt sameFirst (by simp only [owner, Option.map_none])
      (by simp only [owner, reduceCtorEq, ite_false, sameCounts, implies_true])
  | Err error =>
    cases error <;> exact .stable sameFirst receipt.2.2.1 receipt.1 sameCounts

theorem StorageAt.started_publication (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row} (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Publish target ⟨allocated before, row, 0#usize, .Width⟩) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

theorem StorageAt.started_kernel (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_kernel storage.fifo target job enforce (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Kernel target (allocated before) job enforce) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

theorem StorageAt.started_reduction {State : Type}
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    (storage : StorageAt service pending)
    {before after : S} {target : Usize} {state : State}
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_reduction storage.fifo target state (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Reduce target ⟨allocated before, state⟩) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

/-- Resuming an owned job reads its live producer and admits the exact
successor. A missing producer rejects the resume before any writes. -/
def StorageAt.ResumeAt (storage : StorageAt service pending)
    (first allocated : S → U64) (rows : S → List Row)
    (before after : S) (target : Usize) (task : Work Job Row Reduce Key) : Prop :=
  (storage.cell before target = none ∧ after = before) ∨
    OwnedFields service first rows before after target ∧ (storage.cell before target).isSome ∧
    ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before)
      (allocated before) task (storage.cell before target) =
      .ok (result, storage.storage after, storage.probe after, allocated after, storage.cell after target)

theorem StorageAt.resumed (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    (owner : workOwner task = some target)
    (resume : storage.ResumeAt first allocated rows before after target task) :
    Frame service pending first allocated rows before after := by
  rcases resume with ⟨_, rfl⟩ | ⟨fields, present, result, call⟩
  · exact ⟨.refl, rfl⟩
  · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before) task (storage.cell before target)
    rw [call, WP.spec_ok] at receipt
    refine storage.owned owner fields (result := result) ?_
    cases result with
    | Ok done => cases done; exact ⟨present, receipt⟩
    | Err error =>
      cases error <;> exact ⟨receipt.2.2.2.1, receipt.1, receipt.2.2.1⟩

theorem StorageAt.admit_publish_delta (storage : StorageAt service pending)
    {before after : S} {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {permits : Usize → Row → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (accepted : ∀ table held, task = .Publish table held → permits table held.row) :
    PublishDelta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task owner
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err error =>
    cases error <;> exact .stable (by simpa only [storage.aligned] using receipt.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using receipt.2.1) accepted

theorem StorageAt.publication_delta (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row}
    {permits : Usize → Row → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after))
    (accepted : permits target row) : PublishDelta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    refine .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) ?_
    rintro _ _ ⟨⟩
    exact accepted

theorem StorageAt.kernel_publish_delta (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    {permits : Usize → Row → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_kernel storage.fifo target job enforce (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    PublishDelta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) (by nofun)

theorem StorageAt.reduction_publish_delta {State : Type}
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    (storage : StorageAt service pending) {before after : S} {target : Usize} {state : State}
    {permits : Usize → Row → Prop} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_reduction storage.fifo target state (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    PublishDelta (pending before) (pending after) permits := by
  have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    exact .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) (by nofun)

theorem StorageAt.admit_tickets (storage : StorageAt service pending)
    {before after : S} {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner)) :
    RuntimeQueue.NewTickets (pending before) (pending after) (· = ⟨allocated before, task⟩) := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task owner
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err error => cases error <;> exact .stable (by simpa only [storage.aligned] using receipt.1)
  | Ok done => cases done; exact .append (by simpa only [storage.aligned] using receipt.2.1) rfl

theorem StorageAt.publication_tickets (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    RuntimeQueue.NewTickets (pending before) (pending after)
      (· = ⟨allocated before, .Publish target ⟨allocated before, row, 0#usize, .Width⟩⟩) := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done => cases done; exact .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) rfl

theorem StorageAt.publication_no_kernels (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row} {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    KernelDelta (pending before) (pending after) (fun _ => False) := by
  refine (storage.publication_tickets call).mono ?_
  rintro _ rfl ⟨_, _, _, _, impossible⟩
  cases impossible

theorem StorageAt.kernel_tickets (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_kernel storage.fifo target job enforce (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    RuntimeQueue.NewTickets (pending before) (pending after)
      (· = ⟨allocated before, .Kernel target (allocated before) job enforce⟩) := by
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done => cases done; exact .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) rfl

theorem StorageAt.resumed_no_kernels (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    (resume : storage.ResumeAt first allocated rows before after target task)
    (notKernel : ∀ node id job enforce, task ≠ .Kernel node id job enforce) :
    KernelDelta (pending before) (pending after) (fun _ => False) := by
  rcases resume with ⟨_, rfl⟩ | ⟨_, _, _, call⟩
  · exact .stable rfl
  · refine (storage.admit_tickets call).mono ?_
    rintro _ rfl ⟨node, id, job, enforce, same⟩
    exact notKernel node id job enforce same

theorem StorageAt.resumed_publish_delta (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key} {permits : Usize → Row → Prop}
    (resume : storage.ResumeAt first allocated rows before after target task)
    (accepted : ∀ table held, task = .Publish table held → permits table held.row) :
    PublishDelta (pending before) (pending after) permits := by
  rcases resume with ⟨_, rfl⟩ | ⟨_, _, _, call⟩
  · exact .stable rfl
  · exact storage.admit_publish_delta call accepted

/-- A resumed job either preserves the FIFO or appends the exact work
item at the current allocation frontier. -/
theorem StorageAt.ResumeAt.newTickets {storage : StorageAt service pending}
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    {permits : Ticketed (Work Job Row Reduce Key) → Prop}
    (resume : storage.ResumeAt first allocated rows before after target task)
    (accepted : permits ⟨allocated before, task⟩) :
    RuntimeQueue.NewTickets (pending before) (pending after) permits := by
  rcases resume with ⟨_, rfl⟩ | ⟨_, _, result, call⟩
  · exact .stable rfl
  · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before) task (storage.cell before target)
    rw [call, WP.spec_ok] at receipt
    cases result with
    | Err error =>
      cases error <;> exact .stable (by simpa only [storage.aligned] using receipt.1)
    | Ok done =>
      cases done
      exact .append (by simpa only [storage.aligned] using receipt.2.1) accepted

theorem StorageAt.admit_quiet
    (storage : StorageAt service pending) {before after : S} {work : Work Job Row Reduce Key} {owner updated : Option producer.Producer}
    {result : core.result.Result Unit producer.ProducerError}
    (called : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      work owner = .ok (result, storage.storage after, storage.probe after, allocated after, updated))
    (other : ∀ slot, work ≠ .Activate slot) : QuietQueue (pending before) (pending after) := by
  have outcome := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) work owner
  rw [called, WP.spec_ok] at outcome
  cases result with
  | Err error => cases error <;> exact .same (by simpa only [storage.aligned] using outcome.1)
  | Ok done =>
    cases done
    exact .one (by simpa only [storage.aligned] using outcome.2.1) other

theorem StorageAt.publication_quiet (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row} {result : core.result.Result Unit producer.ProducerError}
    (called : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    QuietQueue (pending before) (pending after) := by
  have outcome := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at outcome
  cases result with
  | Err _ => exact .same (by simpa only [storage.aligned] using outcome.2.2.1)
  | Ok done =>
    cases done
    have appended : pending after = pending before ++ [⟨allocated before,
      .Publish target ⟨allocated before, row, 0#usize, .Width⟩⟩] := by
      simpa only [storage.aligned] using outcome.2.2.1.2.1
    exact .one appended (by intro _ impossible; cases impossible)

theorem StorageAt.kernel_quiet (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {key : Bool} {result : core.result.Result Unit producer.ProducerError}
    (called : producer.start_kernel storage.fifo target job key (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    QuietQueue (pending before) (pending after) := by
  have outcome := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job key (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at outcome
  cases result with
  | Err _ => exact .same (by simpa only [storage.aligned] using outcome.2.2.1)
  | Ok done =>
    cases done
    have appended : pending after = pending before ++ [⟨allocated before,
      .Kernel target (allocated before) job key⟩] := by
      simpa only [storage.aligned] using outcome.2.2.1.2.1
    exact .one appended (by intro _ impossible; cases impossible)

theorem StorageAt.ResumeAt.quiet {storage : StorageAt service pending}
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    (resume : storage.ResumeAt first allocated rows before after target task)
    (other : ∀ node, task ≠ .Activate node) :
    QuietQueue (pending before) (pending after) := by
  rcases resume with ⟨_, rfl⟩ | ⟨_, _, _, called⟩
  · exact .same rfl
  · exact storage.admit_quiet called other

theorem StorageAt.reduction_quiet {State : Type}
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    (storage : StorageAt service pending)
    {before after : S} {target : Usize} {state : State} {result : core.result.Result Unit producer.ProducerError}
    (called : producer.start_reduction storage.fifo target state (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    QuietQueue (pending before) (pending after) := by
  have outcome := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at outcome
  cases result with
  | Err _ => exact .same (by simpa only [storage.aligned] using outcome.2.2.1)
  | Ok done =>
    cases done
    have appended : pending after = pending before ++ [⟨allocated before,
      .Reduce target ⟨allocated before, state⟩⟩] := by
      simpa only [storage.aligned] using outcome.2.2.1.2.1
    exact .one appended (by nofun)

/-- Physical callback readouts used by the production Consume handler.
The native call results below identify the storage and producer cell
installed by the host, including when an admission is rejected. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) (rows : S → List Row) where
  native : delivery.RegisteredRead S Row Error
  hooks : delivery.RelaySink S Row Error
  read : ReadView S Row
  view : Effects S Row
  readerLaws : ReadAt native read
  routeLaws : Realizes hooks view
  storage : StorageAt service pending
  transportJob : Row → Usize → Usize → Job
  hideJob : Row → Usize → Job
  enforceKey : S → Usize → Bool
  install : ∀ before source readers,
    StableFields service pending first allocated rows before (read.install before source readers)
  record : ∀ before remaining,
    StableFields service pending first allocated rows before (read.recordDebt before remaining)
  forward : ∀ before target row, hooks.forward before target row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  transport : ∀ before target left right row, hooks.transport before target left right row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_kernel storage.fifo target (transportJob row left right) (enforceKey before target)
      (storage.cell before target) (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  hide : ∀ before target count row, hooks.hide before target count row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_kernel storage.fifo target (hideJob row count) false
      (storage.cell before target) (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  joinEq : DecidableEq Key
  copyKey : core.marker.Copy Key
  compareKey : core.cmp.PartialEq Key Key
  nativeJoin : candidates.ArrivalSink S Key Error
  joinView : RuntimeJoinIndex.ArrivalView S Key
  joinLaw : RuntimeJoinIndex.ArrivalHostAt nativeJoin joinView
  invalid : Error
  capacity : Error
  joinError : producer.ProducerError → Error
  joinAgenda : RuntimeJoinIndex.ArrivalAgendaAt nativeJoin pending first allocated (rowWork service) rows invalid joinError
  openKey : Key
  decodeKey : Key → RwLog.Runtime.HeadKey
  decodeOpen : decodeKey openKey = .openSlot
  decodeRigid : ∀ key, key ≠ openKey → decodeKey key ≠ .openSlot
  keyEquality : letI := joinEq
    ∀ key, compareKey.ne key openKey ⦃ result => result = decide (key ≠ openKey) ⦄
  joinInputs : S → Usize → Option (completion.Input × completion.Input)
  joinKey : S → Usize → Row → Option Key
  oppositeKeys : S → Usize → Bool → List RwLog.Runtime.HeadKey
  joinObservations : ∀ before target source left inputs, joinInputs before target = some inputs →
    source = (if left then inputs.1 else inputs.2).source →
    ((if left then (joinView.seen before target).2.val else (joinView.seen before target).1.val) =
      (oppositeKeys before target left).length) ∧
    ∀ key, key ≠ openKey →
      (joinView.buckets before target left key).1.val.map UScalar.val =
        RuntimeJoinIndex.bucketFor (oppositeKeys before target left) (decodeKey key) ∧
      (joinView.buckets before target left key).2.val.map UScalar.val =
        RuntimeJoinIndex.bucketFor (oppositeKeys before target left) .openSlot
  join : ∀ before target source index left row, hooks.join before target source index left row =
    match joinInputs before target with
    | none => ok (.Err invalid, before)
    | some inputs =>
      let own := if left then inputs.1 else inputs.2
      let opposite := if left then inputs.2 else inputs.1
      if source = own.source then
        candidates.admit_delivery copyKey compareKey nativeJoin before
          ⟨target, source, opposite.source, index, left⟩ (joinKey before target row) openKey invalid capacity
      else ok (.Err invalid, before)
  resume : ∀ before source reader, hooks.resume_reader before source reader ⦃ (_, after) =>
    first after = first before ∧ rows after = rows before ∧
    (∀ table, rowWork service after table = rowWork service before table) ∧
    ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      (.Consume source reader) none = .ok (result, storage.storage after, storage.probe after, allocated after, none) ⦄
  check : ∀ before target, hooks.check_target before target ⦃ (result, after) =>
    RuntimeCompletion.ClosureStep service.closure before target result after ⦄
  dispatched : ∀ before source reader result after,
    service.dispatched before (.Consume source reader) result after →
    ∃ readResult, delivery.consume_active native hooks before source reader = .ok (readResult, after)

private theorem Readout.frames (readout : Readout service pending first allocated rows)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after →
      rows after = rows before) :
    RuntimeRelay.RelayFrames readout.hooks (Frame service pending first allocated rows) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro before target row
    apply WP.spec_mono (readout.forward before target row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_publication fields called
  · intro before target left right row
    apply WP.spec_mono (readout.transport before target left right row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_kernel fields called
  · intro before target count row
    apply WP.spec_mono (readout.hide before target count row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_kernel fields called
  · intro before target source index left row
    let _ : DecidableEq Key := readout.joinEq
    exact RuntimeJoinIndex.arrive_agenda_spec readout.copyKey readout.compareKey readout.nativeJoin
      readout.joinView readout.joinLaw before target ⟨source, index⟩ left
      (readout.joinInputs before target) (readout.joinKey before target row) readout.openKey
      readout.invalid readout.capacity readout.joinError readout.joinAgenda _
      (readout.join before target source index left row) readout.keyEquality
      (readout.oppositeKeys before target left) readout.decodeKey readout.decodeOpen readout.decodeRigid
      (readout.joinObservations before target source left)
  · intro before source reader
    apply WP.spec_mono (readout.resume before source reader)
    rintro ⟨_, after⟩ ⟨sameFirst, sameRows, sameCounts, _, called⟩
    exact readout.storage.unowned rfl sameFirst sameRows sameCounts called
  · intro before target
    apply WP.spec_mono (readout.check before target)
    rintro ⟨result, after⟩ receipt
    exact ⟨RuntimeRelay.closure_agenda_steps checks receipt, closeRows before target result after receipt⟩

/-- Every routed consume, including one that fails after submitting its
row, carries its native agenda changes into the service step. -/
theorem Readout.consume_steps (readout : Readout service pending first allocated rows)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after →
      rows after = rows before)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨_, called⟩ := readout.dispatched before source reader result after dispatched
  have regulated := RuntimeRelay.consume_relay_with_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws (Frame service pending first allocated rows)
    (fun _ => ⟨.refl, rfl⟩) (by
      intro _ _ _ a b
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩)
    ⟨fun before source _ _ readers _ => (readout.install before source readers).frame,
      fun before remaining => (readout.record before remaining).frame⟩
    (readout.frames checks closeRows) before source reader
  rw [called, WP.spec_ok] at regulated
  exact regulated.1


/-- A queued publication uses the exact payload returned by the native
reader, with the Forward route installed at that reader before service. -/
def ForwardedAt {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (read : ReadView S Row) (before : S) (source reader target : Usize) (row : Row) : Prop :=
  ∃ (delivered : delivery.Delivered delivery.Consumer Row)
      (updated : alloc.vec.Vec (RuntimeDelivery.Reader delivery.Consumer)),
    native.take_payload before source reader = .ok (.Ok delivered, read.install before source updated) ∧
    RuntimeDelivery.PayloadAt (read.readers before source) (read.rows before source) reader (read.debt before)
      (.Ok delivered, updated) ∧ delivered.route = .Forward target ∧ delivered.row = row

theorem ForwardedAt.retained {S Row Error : Type} {native : delivery.RegisteredRead S Row Error}
    {read : ReadView S Row} {before : S} {source reader target : Usize} {row : Row}
    (receipt : ForwardedAt native read before source reader target row) :
    ∃ index : Usize, (read.rows before source).val[index.val]? = some row ∧
      (read.readers before source).val[reader.val]?.map delivery.Reader.route = some (.Forward target) := by
  obtain ⟨delivered, _, _, payload, route, body⟩ := receipt
  exact ⟨delivered.consumed.position.row, body ▸ payload.2.1, route ▸ payload.2.2.1⟩

/-- Pass a physical relation through the native join arrival's index,
count update, and optional candidate cursor. -/
theorem Readout.join_with_frame_spec (readout : Readout service pending first allocated rows)
    (frame : S → S → Prop) (reflexive : ∀ state, frame state state)
    (transitive : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (frames : RuntimeJoinIndex.ArrivalStepsAt readout.nativeJoin frame)
    (before : S) (target source index : Usize) (left : Bool) (row : Row) :
    readout.hooks.join before target source index left row ⦃ out => frame before out.2 ⦄ := by
  let _ : DecidableEq Key := readout.joinEq
  apply WP.spec_mono (RuntimeJoinIndex.arrive_steps_spec readout.copyKey readout.compareKey readout.nativeJoin before
    target ⟨source, index⟩ left (readout.joinInputs before target) (readout.joinKey before target row)
    readout.openKey readout.invalid readout.capacity _ (readout.join before target source index left row)
    (step := frame) (by
      intro inputs stored
      dsimp only
      intro valid
      obtain ⟨size, buckets⟩ := readout.joinObservations before target source left inputs stored valid
      exact WP.spec_mono (RuntimeJoinIndex.admit_delivery_spec readout.copyKey readout.compareKey readout.nativeJoin
        readout.joinView readout.joinLaw frames before ⟨target, source, (if left then inputs.2 else inputs.1).source,
          index, left⟩ (readout.joinKey before target row) readout.openKey readout.invalid readout.capacity
        readout.keyEquality (readout.oppositeKeys before target left) readout.decodeKey readout.decodeOpen
        readout.decodeRigid size buckets) (fun _ receipt => receipt.1)))
  rintro ⟨_, after⟩ trace
  change Relation.ReflTransGen frame before after at trace
  induction trace with
  | refl => exact reflexive _
  | tail _ next prior => exact transitive prior next

/-- A join arrival only indexes rows, writes its pair count and
possibly appends its exact Join cursor. -/
theorem Readout.join_tickets (readout : Readout service pending first allocated rows)
    (permits : Ticketed (Work Job Row Reduce Key) → Prop)
    (allowsJoin : ∀ ticket pair, permits ⟨ticket, .Join pair⟩)
    (before : S) (target source index : Usize) (left : Bool) (row : Row) :
    readout.hooks.join before target source index left row ⦃ out =>
      RuntimeQueue.NewTickets (pending before) (pending out.2) permits ⦄ := by
  let _ : DecidableEq Key := readout.joinEq
  have frames : RuntimeJoinIndex.ArrivalStepsAt readout.nativeJoin
      (fun before after => RuntimeQueue.NewTickets (pending before) (pending after) permits) := by
    refine ⟨?_, ?_, ?_⟩
    · intro state arrival key
      apply WP.spec_mono (readout.joinAgenda.index state arrival key)
      rintro ⟨_, after⟩ ⟨⟨_, _, queue, _⟩, _⟩
      exact RuntimeQueue.NewTickets.stable queue
    · intro state target update due
      apply WP.spec_mono (readout.joinAgenda.record state target update due)
      rintro after ⟨⟨_, _, queue, _⟩, _⟩
      exact RuntimeQueue.NewTickets.stable queue
    · intro state work
      apply WP.spec_mono (readout.joinAgenda.enqueue state work)
      rintro ⟨_, after⟩ ⟨effect, _⟩
      rcases effect with ⟨_, rfl⟩ | ⟨_, _, _, _, result, _, admitted, _⟩
      · exact RuntimeQueue.NewTickets.stable rfl
      cases result with
      | Err error => cases error <;> exact RuntimeQueue.NewTickets.stable admitted.1
      | Ok done =>
        cases done
        exact RuntimeQueue.NewTickets.append admitted.2.1 (allowsJoin _ _)
  exact readout.join_with_frame_spec
    (fun prior next => RuntimeQueue.NewTickets (pending prior) (pending next) permits)
    (fun _ => .stable rfl) (fun _ _ _ earliest latest => earliest.trans latest)
    frames before target source index left row

private theorem Readout.relay_publications (readout : Readout service pending first allocated rows)
    (checkPublications : ∀ before target result after, service.checked before target result after →
      PublishDelta (pending before) (pending after) (fun _ _ => False))
    {before : S} {source reader : Usize}
    {delivered : delivery.Delivered delivery.Consumer Row}
    {updated : alloc.vec.Vec (RuntimeDelivery.Reader delivery.Consumer)}
    (called : readout.native.take_payload before source reader =
      .ok (.Ok delivered, readout.read.install before source updated))
    (read : RuntimeDelivery.PayloadAt (readout.read.readers before source) (readout.read.rows before source)
      reader (readout.read.debt before) (.Ok delivered, updated)) :
    RuntimeRelay.RelayFramesFor readout.hooks (fun prior after =>
      PublishDelta (pending prior) (pending after) (ForwardedAt readout.native readout.read before source reader))
      (readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt)
      delivered.route delivered.row := by
  let prior := readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro target routed
    apply WP.spec_mono (readout.forward prior target delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    exact readout.storage.publication_delta native ⟨delivered, updated, called, read, routed, rfl⟩
  · intro target left right _
    apply WP.spec_mono (readout.transport prior target left right delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    exact readout.storage.kernel_publish_delta native
  · intro target count _
    apply WP.spec_mono (readout.hide prior target count delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    exact readout.storage.kernel_publish_delta native
  · intro target source' index left
    let accepts (ticket : Ticketed (Work Job Row Reduce Key)) :=
      match ticket.work with
      | .Publish table held => ForwardedAt readout.native readout.read before source reader table held.row
      | _ => True
    exact WP.spec_mono (readout.join_tickets accepts (fun _ _ => trivial) prior target source' index left delivered.row)
      (fun _ wrote ticket table held present => wrote ⟨ticket, .Publish table held⟩ present)
  · intro prior source' reader'
    apply WP.spec_mono (readout.resume prior source' reader')
    rintro ⟨_, after⟩ ⟨_, _, _, _, native⟩
    exact readout.storage.admit_publish_delta native (by nofun)
  · intro prior target
    apply WP.spec_mono (readout.check prior target)
    rintro ⟨result, after⟩ checked
    exact (checkPublications prior target result after checked).mono (fun _ _ forbidden => forbidden.elim)

/-- Every new Publish ticket from a consume holds the same payload the
native reader returned for its installed Forward route. The provenance
also holds if a continuation fails after the publication was admitted. -/
theorem Readout.consume_publications (readout : Readout service pending first allocated rows)
    (checkPublications : ∀ before target result after, service.checked before target result after →
      PublishDelta (pending before) (pending after) (fun _ _ => False))
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    PublishDelta (pending before) (pending after) (ForwardedAt readout.native readout.read before source reader) := by
  obtain ⟨_, executed⟩ := readout.dispatched before source reader result after dispatched
  have regulated := RuntimeRelay.consume_relay_with_payload_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws
    (fun prior after => PublishDelta (pending prior) (pending after) (ForwardedAt readout.native readout.read before source reader))
    (fun _ => PublishDelta.stable rfl) (by
      intro _ _ _ first last
      exact first.trans last)
    ⟨fun prior source _ _ readers _ => PublishDelta.stable (readout.install prior source readers).pending,
      fun prior remaining => PublishDelta.stable (readout.record prior remaining).pending⟩
    before source reader (fun _ _ called read => readout.relay_publications checkPublications called read)
  rw [executed, WP.spec_ok] at regulated
  exact regulated.1

/-- A kernel started by Consume is the exact transport or hide of the native
reader's retained payload. Its key flag is read at the submission state. -/
def Readout.ConsumeKernelOrigin (readout : Readout service pending first allocated rows)
    (before : S) (source reader : Usize) (ticket : Ticketed (Work Job Row Reduce Key)) : Prop :=
  ∃ (delivered : delivery.Delivered delivery.Consumer Row)
      (updated : alloc.vec.Vec (RuntimeDelivery.Reader delivery.Consumer)),
    readout.native.take_payload before source reader = .ok (.Ok delivered, readout.read.install before source updated) ∧
    RuntimeDelivery.PayloadAt (readout.read.readers before source) (readout.read.rows before source)
      reader (readout.read.debt before) (.Ok delivered, updated) ∧
    let prior := readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt
    let id := allocated before
    match delivered.route with
    | .Transport target left right =>
      ticket = ⟨id, .Kernel target id (readout.transportJob delivered.row left right) (readout.enforceKey prior target)⟩
    | .Hide target count => ticket = ⟨id, .Kernel target id (readout.hideJob delivered.row count) false⟩
    | _ => False

private theorem Readout.relay_kernels (readout : Readout service pending first allocated rows)
    (checkNoKernels : ∀ before target result after, service.checked before target result after →
      KernelDelta (pending before) (pending after) (fun _ => False))
    {before : S} {source reader : Usize}
    {delivered : delivery.Delivered delivery.Consumer Row}
    {updated : alloc.vec.Vec (RuntimeDelivery.Reader delivery.Consumer)}
    (called : readout.native.take_payload before source reader =
      .ok (.Ok delivered, readout.read.install before source updated))
    (read : RuntimeDelivery.PayloadAt (readout.read.readers before source) (readout.read.rows before source)
      reader (readout.read.debt before) (.Ok delivered, updated)) :
    RuntimeRelay.RelayFramesFor readout.hooks (fun prior after =>
      KernelDelta (pending prior) (pending after) (readout.ConsumeKernelOrigin before source reader))
      (readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt)
      delivered.route delivered.row := by
  let prior := readout.read.recordDebt (readout.read.install before source updated) delivered.consumed.debt
  have frontier : allocated prior = allocated before :=
    (readout.record _ _).allocated.trans (readout.install before source updated).allocated
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro target _
    apply WP.spec_mono (readout.forward prior target delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    exact (readout.storage.publication_no_kernels native).mono (fun _ forbidden kernel => (forbidden kernel).elim)
  · intro target left right routed
    apply WP.spec_mono (readout.transport prior target left right delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    refine (readout.storage.kernel_tickets native).mono ?_
    rintro _ rfl _
    exact ⟨delivered, updated, called, read, by rw [routed, ← frontier]⟩
  · intro target count routed
    apply WP.spec_mono (readout.hide prior target count delivered.row)
    rintro ⟨_, after⟩ ⟨_, _, native⟩
    refine (readout.storage.kernel_tickets native).mono ?_
    rintro _ rfl _
    exact ⟨delivered, updated, called, read, by rw [routed, ← frontier]⟩
  · intro target source' index left
    exact readout.join_tickets _ (by rintro _ _ ⟨_, _, _, _, impossible⟩; cases impossible)
      prior target source' index left delivered.row
  · intro next source' reader'
    apply WP.spec_mono (readout.resume next source' reader')
    rintro ⟨_, after⟩ ⟨_, _, _, _, native⟩
    refine (readout.storage.admit_tickets native).mono ?_
    rintro _ rfl ⟨_, _, _, _, impossible⟩
    cases impossible
  · intro next target
    apply WP.spec_mono (readout.check next target)
    rintro ⟨result, after⟩ checked
    exact (checkNoKernels next target result after checked).mono (fun _ forbidden kernel => (forbidden kernel).elim)

/-- Transport and hide are the only direct kernel admissions from Consume.
This holds across the reader continuation, including native errors. -/
theorem Readout.consume_kernel_tickets (readout : Readout service pending first allocated rows)
    (checkNoKernels : ∀ before target result after, service.checked before target result after →
      KernelDelta (pending before) (pending after) (fun _ => False))
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    KernelDelta (pending before) (pending after) (readout.ConsumeKernelOrigin before source reader) := by
  obtain ⟨_, executed⟩ := readout.dispatched before source reader result after dispatched
  have regulated := RuntimeRelay.consume_relay_with_payload_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws
    (fun prior after => KernelDelta (pending prior) (pending after) (readout.ConsumeKernelOrigin before source reader))
    (fun _ => RuntimeQueue.NewTickets.stable rfl) (fun _ _ _ early late => RuntimeQueue.NewTickets.trans early late)
    ⟨fun prior source _ _ readers _ => RuntimeQueue.NewTickets.stable (readout.install prior source readers).pending,
      fun prior remaining => RuntimeQueue.NewTickets.stable (readout.record prior remaining).pending⟩
    before source reader (fun _ _ called read => readout.relay_kernels checkNoKernels called read)
  rw [executed, WP.spec_ok] at regulated
  exact regulated.1

/-- Consume can admit a publication, a matcher, or another reader or join
cursor. The final closure check preserves the reduction-ticket frame. -/
theorem Readout.consume_no_reductions (readout : Readout service pending first allocated rows)
    (checkNoReduction : ∀ before target result after, service.checked before target result after →
      NoReduction (pending before) (pending after))
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    NoReduction (pending before) (pending after) := by
  obtain ⟨_, executed⟩ := readout.dispatched before source reader result after dispatched
  let frame := fun prior after => NoReduction (pending prior) (pending after)
  have frames : RuntimeRelay.RelayFrames readout.hooks frame := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro prior target row
      apply WP.spec_mono (readout.forward prior target row)
      rintro ⟨_, after⟩ ⟨_, _, native⟩
      exact NoReduction.of_exact (readout.storage.publication_tickets native) (by nofun)
    · intro prior target left right row
      apply WP.spec_mono (readout.transport prior target left right row)
      rintro ⟨_, after⟩ ⟨_, _, native⟩
      exact NoReduction.of_exact (readout.storage.kernel_tickets native) (by nofun)
    · intro prior target count row
      apply WP.spec_mono (readout.hide prior target count row)
      rintro ⟨_, after⟩ ⟨_, _, native⟩
      exact NoReduction.of_exact (readout.storage.kernel_tickets native) (by nofun)
    · intro prior target source index left row
      exact readout.join_tickets (fun ticket => ¬ IsReductionTicket ticket) (by nofun) prior target source index left row
    · intro prior source reader
      apply WP.spec_mono (readout.resume prior source reader)
      rintro ⟨_, after⟩ ⟨_, _, _, _, native⟩
      exact NoReduction.of_exact (readout.storage.admit_tickets native) (by nofun)
    · intro prior target
      apply WP.spec_mono (readout.check prior target)
      rintro ⟨result, after⟩ checked
      exact checkNoReduction prior target result after checked
  have regulated := RuntimeRelay.consume_relay_with_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws frame
    (fun _ => RuntimeQueue.NewTickets.stable rfl) (fun _ _ _ early late => early.trans late)
    ⟨fun prior source _ _ readers _ => RuntimeQueue.NewTickets.stable (readout.install prior source readers).pending,
      fun prior remaining => RuntimeQueue.NewTickets.stable (readout.record prior remaining).pending⟩
    frames before source reader
  rw [executed, WP.spec_ok] at regulated
  exact regulated.1

end Consume

end RwLogVerified.RuntimeConsume
