import RwLogVerified.RuntimeDelivery
import RwLogVerified.RuntimeProducer
import Mathlib.Logic.Relation

/-! The native delivery controller passes the retained row to the installed consumer,
then resumes that reader or schedules its target's closure check. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda

namespace RwLogVerified.RuntimeRelay

open RuntimeDelivery (Fallible PayloadAt Reader consume_payload_spec)

def target (route : delivery.Consumer) : Usize :=
  match route with
  | .Probe id | .Forward id | .Transport id _ _ | .Hide id _ | .JoinLeft id | .JoinRight id => id

theorem target_spec (route : delivery.Consumer) :
    delivery.Consumer.target route ⦃ id => id = target route ⦄ := by
  cases route <;> rw [delivery.Consumer.target, WP.spec_ok] <;> rfl

def SealAt {Work : Type} (notice : Usize → Usize → Usize → Work) (source readers rowWork : Usize)
    (closed : Bool) (before after : List (queue.Ticketed Work)) (ticket next : U64)
    (result : Fallible Unit delivery.DeliveryError) (sealed : Bool) : Prop :=
  if rowWork ≠ 0#usize then
    result = .Err .Invalid ∧ sealed = closed ∧ after = before ∧ next = ticket
  else if closed ∨ readers = 0#usize then
    result = .Ok () ∧ sealed = true ∧ after = before ∧ next = ticket
  else
    match result with
    | .Ok _ => sealed = true ∧
        after = before ++ [⟨ticket, notice source 0#usize readers⟩] ∧ next.val = ticket.val + 1
    | .Err error => error = .Capacity ∧ sealed = false ∧
        after = before ∧ next = ticket ∧ U64.max < ticket.val + 1

/-- Native sealing checks for zero row work and captures the reader
prefix. A busy producer or exhausted ticket leaves the seal bit and
queue unchanged. -/
theorem seal_active_spec {Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (storage : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (fifo : RuntimeQueue.FifoAt storage view) (notice : Usize → Usize → Usize → Work)
    (readers source rowWork : Usize) (closed : Bool) (pending : Queue) (ticket : U64)
    (constructs : construct.close_readers source 0#usize readers ⦃ out =>
      out = notice source 0#usize readers ⦄) :
    delivery.seal_active construct storage closed rowWork readers source pending ticket
      ⦃ (result, sealed, after, next) =>
        SealAt notice source readers rowWork closed (view pending) (view after) ticket next result sealed ⦄ := by
  by_cases busy : rowWork ≠ 0#usize
  · have rejected : (rowWork != 0#usize) = true := by simpa using busy
    simp [delivery.seal_active, SealAt, WP.spec_ok, busy, rejected]
  have idle : rowWork = 0#usize := not_ne_iff.mp busy
  subst rowWork
  have uncharged : (0#usize != 0#usize) = false := by decide
  cases closed with
  | true => simp [delivery.seal_active, WP.spec_ok, SealAt]
  | false =>
    by_cases empty : readers = 0#usize
    · simp [delivery.seal_active, WP.spec_ok, SealAt, empty]
    · have notify : (readers != 0#usize) = true := by simpa using empty
      simp only [delivery.seal_active, ↓reduceIte, empty, notify, SealAt,
        Bool.false_eq_true, false_or, ne_self_iff_false, uncharged]
      step with constructs as ⟨work, named⟩
      step with RuntimeQueue.schedule_spec storage view fifo pending ticket work as ⟨allocated, updated, effect⟩
      cases allocated with
      | none =>
        simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
          And.intro effect.2 effect.1
      | some next =>
        simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, named] using
          And.intro effect.2 effect.1

/-- A successful seal witnesses zero row work at the seal point. -/
theorem SealAt.idle {Work : Type} {notice : Usize → Usize → Usize → Work}
    {source readers rowWork : Usize} {closed sealed : Bool} {before after : List (queue.Ticketed Work)}
    {ticket next : U64} (receipt : SealAt notice source readers rowWork closed before after ticket next (.Ok ()) sealed) :
    rowWork = 0#usize := by
  by_contra busy
  simp [SealAt, busy] at receipt

theorem SealAt.closed_after {Work : Type} {notice : Usize → Usize → Usize → Work}
    {source readers rowWork : Usize} {closed sealed : Bool} {before after : List (queue.Ticketed Work)}
    {ticket next : U64} (receipt : SealAt notice source readers rowWork closed before after ticket next (.Ok ()) sealed) :
    sealed = true := by
  have idle := receipt.idle
  simp only [SealAt, idle, ne_self_iff_false, ite_false] at receipt
  split at receipt
  · exact receipt.2.1
  · exact receipt.1

theorem SealAt.queued_notice {Work : Type} {notice : Usize → Usize → Usize → Work}
    {source readers rowWork : Usize} {before after : List (queue.Ticketed Work)} {ticket next : U64}
    {sealed : Bool} (nonempty : readers ≠ 0#usize)
    (step : SealAt notice source readers rowWork false before after ticket next (.Ok ()) sealed) :
    sealed = true ∧ notice source 0#usize readers ∈ after.map (·.work) := by
  have idle := step.idle
  simp only [SealAt, idle, ne_self_iff_false, Bool.false_eq_true, false_or, nonempty, ↓reduceIte] at step
  exact ⟨step.1, by simp [step.2.1]⟩

/-- A successful seal either preserves the agenda or appends its one
notice. Both branches preserve every old ticket in order. -/
theorem SealAt.queue_prefix {Work : Type} {notice : Usize → Usize → Usize → Work}
    {source readers rowWork : Usize} {closed sealed : Bool} {before after : List (queue.Ticketed Work)}
    {ticket next : U64} (receipt : SealAt notice source readers rowWork closed before after ticket next (.Ok ()) sealed) :
    before <+: after := by
  have idle := receipt.idle
  simp only [SealAt, idle, ne_self_iff_false, ite_false] at receipt
  split at receipt
  · rw [receipt.2.2.1]
  · exact ⟨_, receipt.2.1.symm⟩

/-- A seal appends only an unowned reader notice. Producer charges for
both the queued work and the current dispatch stay fixed. -/
theorem SealAt.preserves_owed {Job Publish Reduce Key : Type}
    {source readers rowWork : Usize} {before after : List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
    {closed sealed : Bool} {ticket next : U64} (target : Usize) (running : Option Usize)
    (receipt : SealAt producer.Work.CloseReaders source readers rowWork closed before after ticket next (.Ok ()) sealed) :
    RuntimeProducer.Owed RuntimeProducer.workOwner target after running =
      RuntimeProducer.Owed RuntimeProducer.workOwner target before running := by
  have idle := receipt.idle
  simp only [SealAt, idle, ne_self_iff_false, ite_false] at receipt
  split at receipt
  · rw [receipt.2.2.1]
  · rw [receipt.2.1]
    simp [RuntimeProducer.Owed, RuntimeProducer.queuedFor, RuntimeProducer.workOwner]

/-- Native seal success and exact accounting exclude owned tickets for
this producer in the queue and in service. -/
theorem SealAt.accounted_idle {Job Publish Reduce Key : Type}
    {source readers rowWork : Usize} {before after : List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
    {closed sealed : Bool} {ticket next : U64} {running : Option Usize}
    (receipt : SealAt producer.Work.CloseReaders source readers rowWork closed before after ticket next (.Ok ()) sealed)
    (count : rowWork.val = RuntimeProducer.Owed RuntimeProducer.workOwner source before running) :
    sealed = true ∧ rowWork = 0#usize ∧ running ≠ some source ∧
      ∀ job ∈ after, RuntimeProducer.workOwner job.work ≠ some source := by
  have idle := receipt.idle
  have zero := (receipt.preserves_owed source running).trans (count.symm.trans (congrArg UScalar.val idle))
  have notRunning : running ≠ some source := by
    intro active
    simp [RuntimeProducer.Owed, active] at zero
  exact ⟨receipt.closed_after, idle, notRunning, (RuntimeProducer.zero_owed _ _ _).mp
    (by simpa [RuntimeProducer.Owed, notRunning] using zero)⟩

open RuntimeCompletion (ClosureView ClosureStep)

/-- Queue frames of the native closure callbacks, including the actual
seal receipt at the selected producer. -/
structure ClosureQueueAt {S Work Error : Type} (view : ClosureView S Error)
    (pending : S → List (queue.Ticketed Work)) : Prop where
  root : ∀ state target owned after, view.observeRoot state target (.Ok owned) after →
    pending state <+: pending after
  activation : ∀ state target instruction after, view.resume state target instruction (.Ok ()) after →
    pending state <+: pending after
  sealTable : ∀ state target after, view.sealTable state target (.Ok ()) after →
    ∃ notice readers closed ticket next sealed,
      SealAt notice target readers (view.pending state target) closed
        (pending state) (pending after) ticket next (.Ok ()) sealed
  component : ∀ state target after, view.component state target (.Ok ()) after →
    pending state <+: pending after

theorem closure_queue_prefix {S Work Error : Type} {view : ClosureView S Error}
    {pending : S → List (queue.Ticketed Work)}
    (frames : ClosureQueueAt view pending) {state after : S} {target : Usize}
    (checked : ClosureStep view state target (.Ok ()) after) :
    pending state <+: pending after := by
  cases checked with
  | alreadySealed => exact List.prefix_rfl
  | rootOwns _ observed => exact frames.root _ _ _ _ observed
  | localCheck _ observed localCheck =>
    apply (frames.root _ _ _ _ observed).trans
    cases localCheck with
    | pending | probeWait => exact List.prefix_rfl
    | resume _ _ _ activated => exact frames.activation _ _ _ _ activated
    | sealedReady _ _ _ sealed =>
      obtain ⟨_, _, _, _, _, _, actual⟩ := frames.sealTable _ _ _ sealed
      exact actual.queue_prefix
    | component _ _ _ _ requested => exact frames.component _ _ _ requested

section ClosureAccounting

open RuntimeProducer (AdmissionAt Owed queuedFor workOwner)

variable {State Job Publish Reduce Key : Type}

/-- The allocation interval and producer charges at a dispatch snapshot.
A closure check may run inside an unrelated producer's dispatch. -/
def AgendaAccounting {S Work : Type} (owner : Work → Option Usize)
    (pending : S → List (queue.Ticketed Work))
    (first allocated : S → U64) (rowWork : S → Usize → Nat)
    (running : Option Usize) (state : S) : Prop :=
  RuntimeQueue.Contiguous (first state).val (allocated state).val (pending state) ∧
    ∀ table, rowWork state table = Owed owner table (pending state) running

/-- The physical changes a dispatch can make to the shared agenda,
apart from its other table and controller fields. -/
inductive AgendaStep (pending : State → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (first allocated : State → U64) (rowWork : State → Usize → Nat) : State → State → Prop where
  | stable {before after} :
      first after = first before → allocated after = allocated before → pending after = pending before →
      (∀ table, rowWork after table = rowWork before table) →
      AgendaStep pending first allocated rowWork before after
  | enqueue {before after} (work : (producer.Work Job Publish Reduce Key)) :
      first after = first before → (allocated after).val = (allocated before).val + 1 →
      pending after = pending before ++ [⟨allocated before, work⟩] →
      (∀ table, rowWork after table = rowWork before table + if workOwner work = some table then 1 else 0) →
      AgendaStep pending first allocated rowWork before after
  | batch {before after} (suffix : List (queue.Ticketed (producer.Work Job Publish Reduce Key))) :
      first after = first before →
      RuntimeQueue.Contiguous (allocated before).val (allocated after).val suffix →
      pending after = pending before ++ suffix →
      (∀ table, rowWork after table = rowWork before table + queuedFor workOwner table suffix) →
      AgendaStep pending first allocated rowWork before after
  | sealTable {before after source readers count closed sealed} :
      SealAt producer.Work.CloseReaders source readers count closed (pending before) (pending after)
        (allocated before) (allocated after) (.Ok ()) sealed →
      first after = first before → (∀ table, rowWork after table = rowWork before table) →
      AgendaStep pending first allocated rowWork before after

variable {pending : State → List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
variable {first allocated : State → U64} {rowWork : State → Usize → Nat}

/-- Read the appended ticket and the updated producer cell from the
actual admission, with a frame for the other counts. -/
theorem AgendaStep.of_admission {before after : State}
    {work : (producer.Work Job Publish Reduce Key)} {owner nextOwner : Option producer.Producer}
    {probe nextProbe : Option completion.ComponentProbe}
    (receipt : AdmissionAt (pending before) (allocated before) work owner probe (.Ok ())
      (pending after) nextProbe (allocated after) nextOwner)
    (sameFirst : first after = first before)
    (ownerRead : owner.map (fun cell => cell.outstanding.val) = (workOwner work).map (rowWork before))
    (written : ∀ table, rowWork after table = if workOwner work = some table then
      (nextOwner.map (fun cell => cell.outstanding.val)).getD (rowWork before table)
      else rowWork before table) :
    AgendaStep pending first allocated rowWork before after := by
  obtain ⟨allocation, append, updated⟩ := receipt
  refine .enqueue work sameFirst allocation append (fun table => ?_)
  by_cases belongs : workOwner work = some table
  · cases owner with
    | none => simp [belongs] at ownerRead
    | some cell =>
      obtain ⟨_, ⟨owed, next, increased⟩, _⟩ := updated
      have oldCount : cell.outstanding.val = rowWork before table := by simpa [belongs] using ownerRead
      simpa [belongs, next, increased, oldCount] using written table
  · simp [belongs, written table]

/-- A failed native seal neither appends a notice nor issues a ticket. -/
theorem SealAt.failed_unchanged {Work : Type}
    {notice : Usize → Usize → Usize → Work} {before after : List (queue.Ticketed Work)}
    {source readers count : Usize} {closed sealed : Bool} {ticket next : U64} {error : delivery.DeliveryError}
    (receipt : SealAt notice source readers count closed before after ticket next (.Err error) sealed) :
    after = before ∧ next = ticket := by
  unfold SealAt at receipt
  split at receipt
  · exact receipt.2.2
  · split at receipt
    · cases receipt.1
    · exact ⟨receipt.2.2.1, receipt.2.2.2.1⟩

/-- A successful seal either keeps the allocation frontier or appends
its notice at that frontier. -/
theorem SealAt.preserves_contiguous {Work : Type}
    {notice : Usize → Usize → Usize → Work} {before after : List (queue.Ticketed Work)}
    {front : Nat} {source readers count : Usize} {closed sealed : Bool} {ticket next : U64}
    (receipt : SealAt notice source readers count closed before after ticket next (.Ok ()) sealed)
    (aligned : RuntimeQueue.Contiguous front ticket.val before) :
    RuntimeQueue.Contiguous front next.val after := by
  have idle := receipt.idle
  simp only [SealAt, idle, ne_self_iff_false, ite_false] at receipt
  split at receipt
  · rw [receipt.2.2.1, receipt.2.2.2]
    exact aligned
  · rw [receipt.2.1, receipt.2.2]
    exact aligned.append ⟨ticket, notice source 0#usize readers⟩ rfl

theorem AgendaStep.accounted {before after : State} {running : Option Usize}
    (effect : AgendaStep pending first allocated rowWork before after)
    (prior : AgendaAccounting workOwner pending first allocated rowWork running before) :
    AgendaAccounting workOwner pending first allocated rowWork running after := by
  obtain ⟨aligned, charge⟩ := prior
  cases effect with
  | stable sameFirst sameAllocated sameQueue sameWork =>
    exact ⟨by simpa only [sameFirst, sameAllocated, sameQueue] using aligned,
      fun table => by rw [sameWork table, sameQueue]; exact charge table⟩
  | enqueue work sameFirst issued appended writes =>
    refine ⟨by rw [sameFirst, issued, appended]; exact aligned.append ⟨allocated before, work⟩ rfl, ?_⟩
    intro table
    rw [writes table, charge table, appended]
    simp [Owed, queuedFor, Nat.add_left_comm, Nat.add_comm]
  | batch suffix sameFirst issued appended writes =>
    refine ⟨by rw [sameFirst, appended]; exact aligned.concat issued, ?_⟩
    intro table
    rw [writes table, charge table, appended]
    simp [Owed, queuedFor, List.countP_append, Nat.add_left_comm, Nat.add_comm]
  | sealTable receipt sameFirst sameWork =>
    exact ⟨by rw [sameFirst]; exact receipt.preserves_contiguous aligned,
      fun table => (sameWork table).trans ((charge table).trans (receipt.preserves_owed table running).symm)⟩

theorem agenda_steps_accounted {before after : State} {running : Option Usize}
    (effects : Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after)
    (prior : AgendaAccounting workOwner pending first allocated rowWork running before) :
    AgendaAccounting workOwner pending first allocated rowWork running after := by
  induction effects with
  | refl => exact prior
  | tail _ effect preserved => exact effect.accounted preserved

theorem agenda_steps_prefix {before after : State}
    (effects : Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after) :
    pending before <+: pending after := by
  induction effects with
  | refl => exact List.prefix_rfl
  | tail _ effect previous =>
    apply previous.trans
    cases effect with
    | stable _ _ same _ => exact same.symm ▸ List.prefix_rfl
    | enqueue _ _ _ appended _ => rw [appended]; exact List.prefix_append _ _
    | batch _ _ _ appended _ => rw [appended]; exact List.prefix_append _ _
    | sealTable receipt _ _ => exact receipt.queue_prefix

/-- The closure callbacks expose the ticket writes they actually make.
An observer can perform several writes while installing its next watch,
whereas the ordinary table seal uses the single native seal receipt. -/
structure ClosureAgendaAt {Error : Type} (view : ClosureView State Error)
    (pending : State → List (queue.Ticketed (producer.Work Job Publish Reduce Key))) (first allocated : State → U64)
    (rowWork : State → Usize → Nat) : Prop where
  activation : ∀ before table instruction result after, view.resume before table instruction result after →
    Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after
  sealTable : ∀ before table result after, view.sealTable before table result after →
    Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after
  component : ∀ before table result after, view.component before table result after →
    Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after
  root : ∀ before table result after, view.observeRoot before table result after →
    Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after

/-- The extracted close retains the agenda effects of every callback
that ran, including writes before a later callback reports an error. -/
theorem closure_agenda_steps {Error : Type} {view : ClosureView State Error}
    (frames : ClosureAgendaAt view pending first allocated rowWork)
    {before after : State} {table : Usize} {result : Fallible Unit Error}
    (checked : ClosureStep view before table result after) :
    Relation.ReflTransGen (AgendaStep pending first allocated rowWork) before after := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact .refl
  | rootFailed _ observed | rootOwns _ observed => exact frames.root _ _ _ _ observed
  | localCheck _ observed localStep =>
    apply (frames.root _ _ _ _ observed).trans
    cases localStep with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .refl
    | resume _ _ _ scheduled => exact frames.activation _ _ _ _ _ scheduled
    | sealedReady _ _ _ sealed => exact frames.sealTable _ _ _ _ sealed
    | component _ _ _ _ requested => exact frames.component _ _ _ _ requested

/-- The close preserves the allocated interval and all producer charges
through the native agenda writes, even when its result is an error. -/
theorem closure_preserves_accounting {Error : Type} {view : ClosureView State Error}
    (frames : ClosureAgendaAt view pending first allocated rowWork)
    {before after : State} {table : Usize} {running : Option Usize} {result : Fallible Unit Error}
    (checked : ClosureStep view before table result after)
    (prior : AgendaAccounting workOwner pending first allocated rowWork running before) :
    AgendaAccounting workOwner pending first allocated rowWork running after :=
  agenda_steps_accounted (closure_agenda_steps frames checked) prior

end ClosureAccounting

def CloseNoticeAt (readers : Slice (Reader delivery.Consumer)) (closed : Bool)
    (next limit : Usize) (result : Option (Usize × Option Usize)) : Prop :=
  match result with
  | none => closed = false ∨ limit.val ≤ next.val ∨ readers.val.length < limit.val
  | some (node, resume) =>
      closed = true ∧ next.val < limit.val ∧ limit.val ≤ readers.val.length ∧
      (∃ reader, readers.val[next.val]? = some reader ∧ node = target reader.route) ∧
      match resume with
      | none => next.val + 1 = limit.val
      | some after => after.val = next.val + 1 ∧ after.val < limit.val

/-- A close ticket checks the original installed consumer and moves by
one position in the captured reader prefix. -/
theorem close_notice_spec (readers : Slice (Reader delivery.Consumer)) (closed : Bool)
    (next limit : Usize) :
    delivery.close_notice readers closed next limit ⦃ result =>
      CloseNoticeAt readers closed next limit result ⦄ := by
  unfold delivery.close_notice
  cases closed with
  | false => simp [WP.spec_ok, CloseNoticeAt]
  | true =>
    simp only [↓reduceIte]
    split
    · rename_i bound
      exact (WP.spec_ok _).mpr (Or.inr (Or.inl (by scalar_tac)))
    · rename_i scheduled
      have index : next.val < limit.val := by scalar_tac
      split
      · rename_i outside
        exact (WP.spec_ok _).mpr (Or.inr (Or.inr (by scalar_tac)))
      · rename_i within
        have fits : limit.val ≤ readers.val.length := by scalar_tac
        have inside := index.trans_le fits
        step with Slice.index_usize_spec readers next inside as ⟨reader, found⟩
        step with target_spec reader.route as ⟨node, named⟩
        step with RuntimeAgenda.resume_prefix_spec next limit as ⟨resume, moved⟩
        refine ⟨rfl, index, fits, ⟨reader, List.getElem?_eq_some_iff.mpr ⟨inside, found.symm⟩, named⟩, ?_⟩
        cases resume with
        | none => omega
        | some => exact moved

structure Effects (S Row : Type) where
  closed : S → Usize → Bool
  forward : S → Usize → Row → S → Prop
  transport : S → Usize → Usize → Usize → Row → S → Prop
  hide : S → Usize → Usize → Row → S → Prop
  join : S → Usize → Usize → Usize → Bool → Row → delivery.Arrival → S → Prop
  resume : S → Usize → Usize → S → Prop
  check : S → Usize → S → Prop

def OnSuccess {Value Error : Type} (result : Fallible Value Error) (post : Value → Prop) : Prop :=
  match result with
  | .Ok value => post value
  | .Err _ => True

structure Realizes {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) : Prop where
  closed : ∀ s id, hooks.closed s id ⦃ out => OnSuccess out (· = view.closed s id) ⦄
  forward : ∀ s id row, hooks.forward s id row ⦃ out =>
    OnSuccess out.1 fun _ => view.forward s id row out.2 ⦄
  transport : ∀ s id left right row, hooks.transport s id left right row ⦃ out =>
    OnSuccess out.1 fun _ => view.transport s id left right row out.2 ⦄
  hide : ∀ s id count row, hooks.hide s id count row ⦃ out =>
    OnSuccess out.1 fun _ => view.hide s id count row out.2 ⦄
  join : ∀ s id source index left row, hooks.join s id source index left row ⦃ out =>
    OnSuccess out.1 fun arrival => view.join s id source index left row arrival out.2 ⦄
  resume : ∀ s source reader, hooks.resume_reader s source reader ⦃ out =>
    OnSuccess out.1 fun _ => view.resume s source reader out.2 ⦄
  check : ∀ s id, hooks.check_target s id ⦃ out =>
    OnSuccess out.1 fun _ => view.check s id out.2 ⦄

/-- Physical effects of every mutating relay callback, including native
errors after a callback has already changed the host. -/
structure RelayFrames {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (frame : S → S → Prop) : Prop where
  forward : ∀ s id row, hooks.forward s id row ⦃ out => frame s out.2 ⦄
  transport : ∀ s id left right row, hooks.transport s id left right row ⦃ out => frame s out.2 ⦄
  hide : ∀ s id count row, hooks.hide s id count row ⦃ out => frame s out.2 ⦄
  join : ∀ s id source index left row, hooks.join s id source index left row ⦃ out => frame s out.2 ⦄
  resume : ∀ s source reader, hooks.resume_reader s source reader ⦃ out => frame s out.2 ⦄
  check : ∀ s id, hooks.check_target s id ⦃ out => frame s out.2 ⦄

/-- Bind submission callbacks to the actual initial host, installed route and
payload. Continuation callbacks operate on the resulting host. -/
structure RelayFramesFor {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (frame : S → S → Prop) (start : S) (route : delivery.Consumer) (row : Row) : Prop where
  forward : ∀ id, route = .Forward id → hooks.forward start id row ⦃ out => frame start out.2 ⦄
  transport : ∀ id left right, route = .Transport id left right →
    hooks.transport start id left right row ⦃ out => frame start out.2 ⦄
  hide : ∀ id count, route = .Hide id count → hooks.hide start id count row ⦃ out => frame start out.2 ⦄
  join : ∀ id source index left, hooks.join start id source index left row ⦃ out => frame start out.2 ⦄
  resume : ∀ s source reader, hooks.resume_reader s source reader ⦃ out => frame s out.2 ⦄
  check : ∀ s id, hooks.check_target s id ⦃ out => frame s out.2 ⦄

/-- The submission part of a relay cannot invoke the table check. -/
structure SubmitFramesFor {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (frame : S → S → Prop) (start : S) (route : delivery.Consumer) (row : Row) : Prop where
  forward : ∀ id, route = .Forward id → hooks.forward start id row ⦃ out => frame start out.2 ⦄
  transport : ∀ id left right, route = .Transport id left right →
    hooks.transport start id left right row ⦃ out => frame start out.2 ⦄
  hide : ∀ id count, route = .Hide id count → hooks.hide start id count row ⦃ out => frame start out.2 ⦄
  join : ∀ id source index left, hooks.join start id source index left row ⦃ out => frame start out.2 ⦄

private theorem RelayFramesFor.submission {S Row Error : Type} {hooks : delivery.RelaySink S Row Error}
    {frame : S → S → Prop} {start : S} {route : delivery.Consumer} {row : Row}
    (frames : RelayFramesFor hooks frame start route row) : SubmitFramesFor hooks frame start route row :=
  ⟨frames.forward, frames.transport, frames.hide, frames.join⟩

structure RelayCheckFramesFor {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (steady frame : S → S → Prop) (start : S) (route : delivery.Consumer) (row : Row) : Prop where
  submission : SubmitFramesFor hooks steady start route row
  resume : ∀ state source reader, hooks.resume_reader state source reader ⦃ out => steady state out.2 ⦄
  check : ∀ state id, hooks.check_target state id ⦃ out => frame state out.2 ⦄

private theorem RelayFrames.forInput {S Row Error : Type} {hooks : delivery.RelaySink S Row Error}
    {frame : S → S → Prop} (frames : RelayFrames hooks frame) (start : S) (route : delivery.Consumer) (row : Row) :
    RelayFramesFor hooks frame start route row :=
  ⟨fun id _ => frames.forward start id row, fun id left right _ => frames.transport start id left right row,
    fun id count _ => frames.hide start id count row, fun id source index left => frames.join start id source index left row,
    frames.resume, frames.check⟩

private theorem trivial_relay_frames {S Row Error : Type} {hooks : delivery.RelaySink S Row Error}
    {view : Effects S Row} (laws : Realizes hooks view) : RelayFrames hooks (fun _ _ => True) where
  forward := fun s id row => WP.spec_mono (laws.forward s id row) (fun _ _ => trivial)
  transport := fun s id left right row => WP.spec_mono (laws.transport s id left right row) (fun _ _ => trivial)
  hide := fun s id count row => WP.spec_mono (laws.hide s id count row) (fun _ _ => trivial)
  join := fun s id source index left row => WP.spec_mono (laws.join s id source index left row) (fun _ _ => trivial)
  resume := fun s source reader => WP.spec_mono (laws.resume s source reader) (fun _ _ => trivial)
  check := fun s id => WP.spec_mono (laws.check s id) (fun _ _ => trivial)

def SubmittedAt {S Row : Type} (view : Effects S Row) (s : S) (source index : Usize)
    (route : delivery.Consumer) (row : Row) (arrival : Option delivery.Arrival) (next : S) : Prop :=
  if view.closed s (target route) then arrival = none ∧ next = s
  else
    match route with
    | .Probe _ => arrival = none ∧ next = s
    | .Forward id => arrival = none ∧ view.forward s id row next
    | .Transport id left right => arrival = none ∧ view.transport s id left right row next
    | .Hide id count => arrival = none ∧ view.hide s id count row next
    | .JoinLeft id => ∃ work, arrival = some work ∧ view.join s id source index true row work next
    | .JoinRight id => ∃ work, arrival = some work ∧ view.join s id source index false row work next

theorem submit_with_submission_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s) (s : S) (source index : Usize) (route : delivery.Consumer) (row : Row)
    (frames : SubmitFramesFor hooks frame s route row) :
    delivery.submit hooks s (target route) source index route row ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => SubmittedAt view s source index route row arrival out.2) ⦄ := by
  unfold delivery.submit
  apply WP.spec_bind (laws.closed s (target route))
  intro result correct
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, frameRefl]
  | Ok closed =>
    change closed = view.closed s (target route) at correct
    subst closed
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    · rename_i sealed
      rw [WP.spec_ok]
      simp [OnSuccess, SubmittedAt, sealed, frameRefl]
    · rename_i openTarget
      cases route
      case' Probe id => simp [WP.spec_ok, OnSuccess, SubmittedAt, target, frameRefl]
      case' Forward id => refine WP.spec_bind (WP.spec_and (frames.forward id rfl) (laws.forward s id row)) ?_
      case' Transport id left right =>
        refine WP.spec_bind (WP.spec_and (frames.transport id left right rfl) (laws.transport s id left right row)) ?_
      case' Hide id count => refine WP.spec_bind (WP.spec_and (frames.hide id count rfl) (laws.hide s id count row)) ?_
      case' JoinLeft id =>
        refine WP.spec_bind (WP.spec_and (frames.join id source index true) (laws.join s id source index true row)) ?_
      case' JoinRight id =>
        refine WP.spec_bind (WP.spec_and (frames.join id source index false) (laws.join s id source index false row)) ?_
      all_goals
        rintro ⟨effect, next⟩ ⟨acted, complete⟩
        cases effect
        · simp_all [WP.spec_ok, OnSuccess, SubmittedAt, target]
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, acted]

theorem submit_with_input_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s) (s : S) (source index : Usize) (route : delivery.Consumer) (row : Row)
    (frames : RelayFramesFor hooks frame s route row) :
    delivery.submit hooks s (target route) source index route row ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => SubmittedAt view s source index route row arrival out.2) ⦄ :=
  submit_with_submission_frame_spec hooks view laws frame frameRefl s source index route row frames.submission

theorem submit_with_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s) (frames : RelayFrames hooks frame)
    (s : S) (source index : Usize) (route : delivery.Consumer) (row : Row) :
    delivery.submit hooks s (target route) source index route row ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => SubmittedAt view s source index route row arrival out.2) ⦄ :=
  submit_with_input_frame_spec hooks view laws frame frameRefl s source index route row (frames.forInput s route row)

theorem submit_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (s : S) (source index : Usize)
    (route : delivery.Consumer) (row : Row) :
    delivery.submit hooks s (target route) source index route row ⦃ out =>
      OnSuccess out.1 fun arrival => SubmittedAt view s source index route row arrival out.2 ⦄ :=
  WP.spec_mono
    (submit_with_frame_spec hooks view laws (fun _ _ => True) (fun _ => trivial) (trivial_relay_frames laws)
      s source index route row)
    (fun _ receipt => receipt.2)

def RelayedAt {S Row : Type} (view : Effects S Row) (s : S) (source reader : Usize)
    (delivered : delivery.Delivered delivery.Consumer Row) (arrival : Option delivery.Arrival)
    (next : S) : Prop :=
  ∃ submitted,
    SubmittedAt view s source delivered.consumed.position.row delivered.route delivered.row
      arrival submitted ∧
    if delivered.consumed.position.more then view.resume submitted source reader next
    else view.check submitted (target delivered.route) next

/-- Submission and resumption are steady writes. The native relay can
enter the checked relation only at its last callback. -/
theorem relay_with_input_check_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (steady frame : S → S → Prop)
    (steadyRefl : ∀ s, steady s s) (lift : ∀ ⦃before after⦄, steady before after → frame before after)
    (compose : ∀ ⦃before between after⦄, steady before between → frame between after → frame before after)
    (s : S) (source reader : Usize) (delivered : delivery.Delivered delivery.Consumer Row)
    (frames : RelayCheckFramesFor hooks steady frame s delivered.route delivered.row) :
    delivery.relay hooks s source reader delivered ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => RelayedAt view s source reader delivered arrival out.2) ⦄ := by
  unfold delivery.relay
  step with target_spec delivered.route as ⟨id, exactId⟩
  subst id
  step with submit_with_submission_frame_spec hooks view laws steady steadyRefl s source delivered.consumed.position.row
    delivered.route delivered.row frames.submission as ⟨result, submitted, acted, dispatched⟩
  cases result with
  | Err error =>
    have unchanged := lift acted
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, unchanged]
  | Ok arrival =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    · rename_i moreRows
      step with WP.spec_and (frames.resume submitted source reader) (laws.resume submitted source reader) as
        ⟨effect, next, advanced, queued⟩
      have composed := compose acted (lift advanced)
      cases effect with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
        exact ⟨composed, submitted, dispatched, by simpa only [OnSuccess, moreRows, ite_true] using queued⟩
    · rename_i caughtUp
      step with WP.spec_and (frames.check submitted (target delivered.route))
        (laws.check submitted (target delivered.route)) as ⟨effect, next, inspected, checked⟩
      have composed := compose acted inspected
      cases effect with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
        exact ⟨composed, submitted, dispatched, by simpa only [OnSuccess, ite_eq_right caughtUp] using checked⟩

theorem relay_with_input_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (s : S) (source reader : Usize) (delivered : delivery.Delivered delivery.Consumer Row)
    (frames : RelayFramesFor hooks frame s delivered.route delivered.row) :
    delivery.relay hooks s source reader delivered ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => RelayedAt view s source reader delivered arrival out.2) ⦄ :=
  relay_with_input_check_frame_spec hooks view laws frame frame frameRefl (by intros; assumption) frameTrans s source reader delivered
    ⟨frames.submission, frames.resume, frames.check⟩

theorem relay_with_frame_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after) (frames : RelayFrames hooks frame)
    (s : S) (source reader : Usize) (delivered : delivery.Delivered delivery.Consumer Row) :
    delivery.relay hooks s source reader delivered ⦃ out =>
      frame s out.2 ∧ OnSuccess out.1 (fun arrival => RelayedAt view s source reader delivered arrival out.2) ⦄ :=
  relay_with_input_frame_spec hooks view laws frame frameRefl frameTrans s source reader delivered
    (frames.forInput s delivered.route delivered.row)

theorem relay_spec {S Row Error : Type} (hooks : delivery.RelaySink S Row Error)
    (view : Effects S Row) (laws : Realizes hooks view) (s : S) (source reader : Usize)
    (delivered : delivery.Delivered delivery.Consumer Row) :
    delivery.relay hooks s source reader delivered ⦃ out =>
      OnSuccess out.1 fun arrival => RelayedAt view s source reader delivered arrival out.2 ⦄ :=
  WP.spec_mono
    (relay_with_frame_spec hooks view laws (fun _ _ => True) (fun _ => trivial) (by intros; trivial)
      (trivial_relay_frames laws) s source reader delivered)
    (fun _ receipt => receipt.2)

structure ReadView (S Row : Type) where
  readers : S → Usize → Vec (Reader delivery.Consumer)
  rows : S → Usize → Slice Row
  debt : S → Usize
  install : S → Usize → Vec (Reader delivery.Consumer) → S
  recordDebt : S → Usize → S

/-- The source adapter uses the native payload reader on one retained
buffer and installs precisely its reader update. -/
structure ReadAt {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (view : ReadView S Row) : Prop where
  take : ∀ s source reader, native.take_payload s source reader ⦃ (result, after) =>
    match result with
    | .Err _ => after = s
    | .Ok delivered => ∃ updated,
        PayloadAt (view.readers s source) (view.rows s source) reader (view.debt s) (.Ok delivered, updated) ∧
        after = view.install s source updated ⦄
  record : ∀ s remaining, native.record_deliveries s remaining ⦃ after => after = view.recordDebt s remaining ⦄

/-- Frames for successful reader and debt updates. The read adapter
already guarantees a failed payload read is inert. -/
structure ReadFrames {S Row : Type} (view : ReadView S Row) (frame : S → S → Prop) : Prop where
  install : ∀ s source reader delivered updated,
    PayloadAt (view.readers s source) (view.rows s source) reader (view.debt s) (.Ok delivered, updated) →
    frame s (view.install s source updated)
  record : ∀ s remaining, frame s (view.recordDebt s remaining)

/-- Compose the reader update, debt write, submission and continuation.
The host relation survives each native error branch as well as success. -/
theorem consume_relay_with_payload_check_frame_spec {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (hooks : delivery.RelaySink S Row Error) (readView : ReadView S Row) (view : Effects S Row)
    (readerLaw : ReadAt native readView) (laws : Realizes hooks view) (steady frame : S → S → Prop)
    (steadyRefl : ∀ s, steady s s) (lift : ∀ ⦃before after⦄, steady before after → frame before after)
    (compose : ∀ ⦃before between after⦄, steady before between → frame between after → frame before after)
    (readFrames : ReadFrames readView steady) (s : S) (source reader : Usize)
    (frames : ∀ delivered updated,
      native.take_payload s source reader = .ok (.Ok delivered, readView.install s source updated) →
      PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) →
      RelayCheckFramesFor hooks steady frame (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
        delivered.route delivered.row) :
    delivery.consume_active native hooks s source reader ⦃ (result, after) =>
      frame s after ∧
      OnSuccess result (fun (position, arrival) => ∃ delivered updated,
        position = delivered.consumed.position ∧
        PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) ∧
        RelayedAt view (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
          source reader delivered arrival after) ⦄ := by
  unfold delivery.consume_active
  have exactRead : native.take_payload s source reader ⦃ out =>
      native.take_payload s source reader = .ok out ⦄ := by
    have reads := readerLaw.take s source reader
    cases called : native.take_payload s source reader using Result.cases with
    | ret out => exact (WP.spec_ok _).mpr rfl
    | vis effect next => exact ((WP.spec_vis _ _).mp (called ▸ reads)).elim
    | div => exact (WP.spec_div.mp (called ▸ reads)).elim
  step with WP.spec_and (readerLaw.take s source reader) exactRead as ⟨result, installed, read, called⟩
  cases result with
  | Err error =>
    have unchanged := lift (steadyRefl s)
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, read, unchanged]
  | Ok delivered =>
    obtain ⟨updated, stored, rfl⟩ := read
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with readerLaw.record (readView.install s source updated) delivered.consumed.debt as ⟨recorded, same⟩
    subst recorded
    step with relay_with_input_check_frame_spec hooks view laws steady frame steadyRefl lift compose _ source reader delivered
      (frames delivered updated called stored) as
      ⟨result, after, advanced, routed⟩
    have composed := compose (readFrames.install _ _ _ _ _ stored)
      (compose (readFrames.record _ delivered.consumed.debt) advanced)
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
    | Ok arrival =>
      simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
      exact ⟨composed, delivered, updated, rfl, stored, routed⟩

theorem consume_relay_with_payload_frame_spec {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (hooks : delivery.RelaySink S Row Error) (readView : ReadView S Row) (view : Effects S Row)
    (readerLaw : ReadAt native readView) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (readFrames : ReadFrames readView frame) (s : S) (source reader : Usize)
    (frames : ∀ delivered updated,
      native.take_payload s source reader = .ok (.Ok delivered, readView.install s source updated) →
      PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) →
      RelayFramesFor hooks frame (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
        delivered.route delivered.row) :
    delivery.consume_active native hooks s source reader ⦃ (result, after) =>
      frame s after ∧
      OnSuccess result (fun (position, arrival) => ∃ delivered updated,
        position = delivered.consumed.position ∧
        PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) ∧
        RelayedAt view (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
          source reader delivered arrival after) ⦄ :=
  consume_relay_with_payload_check_frame_spec native hooks readView view readerLaw laws frame frame frameRefl
    (by intros; assumption) frameTrans readFrames s source reader (fun delivered updated read selected =>
      let callbacks := frames delivered updated read selected
      ⟨callbacks.submission, callbacks.resume, callbacks.check⟩)

theorem consume_relay_with_frame_spec {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (hooks : delivery.RelaySink S Row Error) (readView : ReadView S Row) (view : Effects S Row)
    (readerLaw : ReadAt native readView) (laws : Realizes hooks view) (frame : S → S → Prop)
    (frameRefl : ∀ s, frame s s)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (readFrames : ReadFrames readView frame) (frames : RelayFrames hooks frame) (s : S) (source reader : Usize) :
    delivery.consume_active native hooks s source reader ⦃ (result, after) =>
      frame s after ∧
      OnSuccess result (fun (position, arrival) => ∃ delivered updated,
        position = delivered.consumed.position ∧
        PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) ∧
        RelayedAt view (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
          source reader delivered arrival after) ⦄ :=
  consume_relay_with_payload_frame_spec native hooks readView view readerLaw laws frame frameRefl frameTrans
    readFrames s source reader (fun delivered updated _ _ => frames.forInput
      (readView.recordDebt (readView.install s source updated) delivered.consumed.debt) delivered.route delivered.row)

/-- A successful consume reports the same cursor step that advanced
its installed reader, then routes its retained payload. -/
theorem consume_relay_spec {S Row Error : Type} (native : delivery.RegisteredRead S Row Error)
    (hooks : delivery.RelaySink S Row Error) (readView : ReadView S Row) (view : Effects S Row)
    (readerLaw : ReadAt native readView) (laws : Realizes hooks view) (s : S) (source reader : Usize) :
    delivery.consume_active native hooks s source reader ⦃ (result, after) =>
      OnSuccess result fun (position, arrival) => ∃ delivered updated,
        position = delivered.consumed.position ∧
        PayloadAt (readView.readers s source) (readView.rows s source) reader (readView.debt s) (.Ok delivered, updated) ∧
        RelayedAt view (readView.recordDebt (readView.install s source updated) delivered.consumed.debt)
          source reader delivered arrival after ⦄ :=
  WP.spec_mono
    (consume_relay_with_frame_spec native hooks readView view readerLaw laws (fun _ _ => True)
      (fun _ => trivial) (by intros; trivial) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => trivial⟩
      (trivial_relay_frames laws) s source reader)
    (fun _ receipt => receipt.2)

/-- The live resume admits an unowned consume ticket. The caught-up branch
calls the same native table completion controller as other dispatches. -/
structure ContinuationQueueAt {S Row Storage Work Error : Type}
    (view : Effects S Row) (closure : ClosureView S Error)
    (native : queue.Fifo Storage (queue.Ticketed Work)) (waiting : S → Storage)
    (probe : S → Option completion.ComponentProbe) (allocated : S → U64)
    (consume : Usize → Usize → Work) : Prop where
  resume : ∀ before source reader after, view.resume before source reader after →
    producer.admit native (waiting before) (probe before) (allocated before) (consume source reader) none =
      .ok (.Ok (), waiting after, probe after, allocated after, none)
  check : ∀ before target after, view.check before target after →
    ClosureStep closure before target (.Ok ()) after

section QueueContinuation

variable {S Row Storage Work Error : Type} {view : Effects S Row} {closure : ClosureView S Error}
variable {native : queue.Fifo Storage (queue.Ticketed Work)} {waiting : S → Storage}
variable {probe : S → Option completion.ComponentProbe} {allocated : S → U64} {consume : Usize → Usize → Work}
variable {entries : Storage → List (queue.Ticketed Work)}

private theorem ContinuationQueueAt.resume_append
    (effects : ContinuationQueueAt view closure native waiting probe allocated consume)
    (fifo : RuntimeQueue.FifoAt native entries)
    {before after : S} {source reader : Usize} (resumed : view.resume before source reader after) :
    entries (waiting after) = entries (waiting before) ++ [⟨allocated before, consume source reader⟩] := by
  have ran := effects.resume before source reader after resumed
  have receipt := RuntimeProducer.admit_spec native entries fifo (waiting before) (probe before)
    (allocated before) (consume source reader) none
  rw [ran, WP.spec_ok] at receipt
  exact receipt.2.1

/-- A successful relay continuation leaves the submission's queue intact.
If the reader has more rows, its consume is the exact suffix. -/
theorem continuation_queue_prefix
    (effects : ContinuationQueueAt view closure native waiting probe allocated consume)
    (fifo : RuntimeQueue.FifoAt native entries)
    (closureFrames : ClosureQueueAt closure (fun s => entries (waiting s)))
    {submitted after : S} {source reader target : Usize} {more : Bool}
    (continued : if more then view.resume submitted source reader after else view.check submitted target after) :
    entries (waiting submitted) <+: entries (waiting after) ∧
      (more = true → entries (waiting after) =
        entries (waiting submitted) ++ [⟨allocated submitted, consume source reader⟩]) := by
  cases more with
  | false =>
    exact ⟨closure_queue_prefix closureFrames (effects.check submitted target after continued), by simp⟩
  | true =>
    have appended := effects.resume_append fifo continued
    exact ⟨⟨_, appended.symm⟩, fun _ => appended⟩

/-- The cursor enqueued by admission is still in the actual FIFO at the end
of the consume dispatch. The continuation need only frame its native
submission state, even if closure queues additional work. -/
theorem continuation_retains_work
    (effects : ContinuationQueueAt view closure native waiting probe allocated consume)
    (fifo : RuntimeQueue.FifoAt native entries)
    (closureFrames : ClosureQueueAt closure (fun s => entries (waiting s)))
    {submitted after : S} {source reader target : Usize} {more : Bool}
    (continued : if more then view.resume submitted source reader after else view.check submitted target after)
    {work : Work} (queued : work ∈ (entries (waiting submitted)).map (·.work)) :
    work ∈ (entries (waiting after)).map (·.work) := by
  obtain ⟨⟨added, appended⟩, _⟩ := continuation_queue_prefix effects fifo closureFrames continued
  rw [← appended, List.map_append]
  exact List.mem_append_left _ queued

theorem RelayedAt.queue_prefix
    {state after : S} {source reader : Usize} {delivered : delivery.Delivered delivery.Consumer Row}
    {arrival : Option delivery.Arrival}
    (relayed : RelayedAt view state source reader delivered arrival after)
    (effects : ContinuationQueueAt view closure native waiting probe allocated consume)
    (fifo : RuntimeQueue.FifoAt native entries) (closureFrames : ClosureQueueAt closure (fun s => entries (waiting s))) :
    ∃ submitted,
      SubmittedAt view state source delivered.consumed.position.row delivered.route delivered.row arrival submitted ∧
      entries (waiting submitted) <+: entries (waiting after) ∧
      (delivered.consumed.position.more = true → entries (waiting after) =
        entries (waiting submitted) ++ [⟨allocated submitted, consume source reader⟩]) := by
  obtain ⟨submitted, sent, continued⟩ := relayed
  exact ⟨submitted, sent, continuation_queue_prefix effects fifo closureFrames continued⟩

/-- The successful native consume identifies the retained payload and the
submission whose queue is an exact prefix of the dispatch's final queue. -/
theorem consume_relay_queue_spec {ReadError : Type}
    (nativeRead : delivery.RegisteredRead S Row ReadError) (hooks : delivery.RelaySink S Row ReadError)
    (readView : ReadView S Row) (readerLaw : ReadAt nativeRead readView) (laws : Realizes hooks view)
    (effects : ContinuationQueueAt view closure native waiting probe allocated consume)
    (fifo : RuntimeQueue.FifoAt native entries) (closureFrames : ClosureQueueAt closure (fun s => entries (waiting s)))
    (state : S) (source reader : Usize) :
    delivery.consume_active nativeRead hooks state source reader ⦃ (result, after) =>
      OnSuccess result fun (position, arrival) => ∃ delivered updated submitted,
        position = delivered.consumed.position ∧
        PayloadAt (readView.readers state source) (readView.rows state source) reader (readView.debt state)
          (.Ok delivered, updated) ∧
        SubmittedAt view (readView.recordDebt (readView.install state source updated) delivered.consumed.debt)
          source delivered.consumed.position.row delivered.route delivered.row arrival submitted ∧
        entries (waiting submitted) <+: entries (waiting after) ∧
        (delivered.consumed.position.more = true → entries (waiting after) =
          entries (waiting submitted) ++ [⟨allocated submitted, consume source reader⟩]) ⦄ := by
  refine WP.spec_mono (consume_relay_spec nativeRead hooks readView view readerLaw laws state source reader) ?_
  rintro ⟨result, after⟩ read
  cases result with
  | Err _ => trivial
  | Ok result =>
    obtain ⟨position, arrival⟩ := result
    obtain ⟨delivered, updated, moved, payload, relayed⟩ := read
    obtain ⟨submitted, sent, appended⟩ := relayed.queue_prefix effects fifo closureFrames
    exact ⟨delivered, updated, submitted, moved, payload, sent, appended⟩

end QueueContinuation

end RwLogVerified.RuntimeRelay
