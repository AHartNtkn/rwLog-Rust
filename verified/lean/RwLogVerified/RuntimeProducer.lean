import RwLogVerified.RuntimeQueue
import RwLogVerified.RuntimeComponent
import RwLogVerified.RuntimeRegistry

/-! One per-table count includes both queued row-producing work and the
current item until it has queued its successors. -/

open Aeneas Aeneas.Std Result rwlog_agenda

namespace RwLogVerified.RuntimeProducer

def UpdatedAt (owner : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (nextOwner : Option producer.Producer) (after : Option completion.ComponentProbe) : Prop :=
  match owner with
  | none => nextOwner = none ∧ after = probe
  | some producer =>
    producer.closed = false ∧
    (∃ owed, nextOwner = some { producer with outstanding := owed } ∧ owed.val = producer.outstanding.val + 1) ∧
    after = probe.map fun visit => { visit with dirty := visit.dirty || decide (producer.mark = visit.stamp) }

def AdmissionAt {T : Type} (queued : List (queue.Ticketed T)) (allocated : U64) (work : T)
    (owner : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (receipt : core.result.Result Unit producer.ProducerError)
    (after : List (queue.Ticketed T)) (newProbe : Option completion.ComponentProbe)
    (nextAllocated : U64) (nextOwner : Option producer.Producer) : Prop :=
  match receipt with
  | .Err .Invalid => after = queued ∧ newProbe = probe ∧ nextAllocated = allocated ∧ nextOwner = owner ∧
      ∃ table, owner = some table ∧ table.closed = true
  | .Err .Capacity => after = queued ∧ newProbe = probe ∧ nextAllocated = allocated ∧ nextOwner = owner ∧
      (U64.max < allocated.val + 1 ∨ ∃ table, owner = some table ∧ Usize.max < table.outstanding.val + 1)
  | .Ok () =>
    nextAllocated.val = allocated.val + 1 ∧ after = queued ++ [⟨allocated, work⟩] ∧
      UpdatedAt owner probe nextOwner newProbe

/-- The production admission appends exactly one ticket and writes its
allocation frontier and producer count through their actual borrows.
A failed admission changes neither cell, the queue, nor the probe. -/
theorem admit_spec {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) (work : T)
    (owner : Option producer.Producer) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe, nextAllocated, nextOwner) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe nextAllocated nextOwner ⦄ := by
  unfold producer.admit
  cases owner with
  | none =>
    step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
    cases next with
    | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, rfl, rfl, .inl effect.1⟩
    | some _ => exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, rfl, rfl⟩
  | some table =>
    cases sealed : table.closed with
    | true =>
      simp only [sealed, ite_true, WP.spec_ok]
      exact ⟨rfl, rfl, rfl, rfl, ⟨table, rfl, sealed⟩⟩
    | false =>
      simp only [sealed, Bool.false_eq_true, ite_false, lift, Std.bind_ok]
      have increase := Usize.checked_add_bv_spec table.outstanding 1#usize
      cases added : table.outstanding.checked_add 1#usize with
      | none =>
        rw [added] at increase
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, .inr ⟨table, rfl, increase⟩⟩
      | some owed =>
        rw [added] at increase
        step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
        cases next with
        | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, rfl, rfl, .inl effect.1⟩
        | some ticket =>
          cases probe with
          | none =>
            exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, sealed, ⟨owed, by rw [sealed], increase.2.1⟩, rfl⟩
          | some active =>
            step with RuntimeComponent.note_row_work_spec active table.mark as ⟨marked, changed⟩
            exact ⟨effect.1, effect.2, sealed, ⟨owed, by rw [sealed], increase.2.1⟩, congrArg some changed⟩

private theorem start_owned_spec {Work Queue : Type}
    (native : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (laws : RuntimeQueue.FifoAt native view) (work : Work) (owner : Option producer.Producer)
    (outstanding : Usize) (storage : Queue) (probe : Option completion.ComponentProbe) (ticket : U64) :
    producer.start_owned native work owner outstanding storage probe ticket
      ⦃ (result, nextOwner, debt, after, nextProbe, next) =>
        match result with
        | .Err _ => nextOwner = owner ∧ debt = outstanding ∧ view after = view storage ∧ nextProbe = probe ∧ next = ticket
        | .Ok () => owner.isSome ∧ debt.val = outstanding.val + 1 ∧
          AdmissionAt (view storage) ticket work owner probe (.Ok ()) (view after) nextProbe next nextOwner ⦄ := by
  unfold producer.start_owned
  simp only [lift, Std.bind_ok]
  have increase := Usize.checked_add_bv_spec outstanding 1#usize
  cases increased : outstanding.checked_add 1#usize with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some count =>
    rw [increased] at increase
    cases owner with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some old =>
      step with admit_spec native view laws storage probe ticket
        work (some old) as
        ⟨result, after, nextProbe, next, returned, admitted⟩
      cases result with
      | Err error =>
        have framed : view after = view storage ∧ nextProbe = probe ∧ next = ticket ∧ returned = some old := by
          cases error <;> exact ⟨admitted.1, admitted.2.1, admitted.2.2.1, admitted.2.2.2.1⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, framed.2.2.2, WP.spec_ok]
        exact ⟨rfl, rfl, framed.1, framed.2.1, framed.2.2.1⟩
      | Ok done =>
        cases done
        obtain ⟨owed, actual, _⟩ := admitted.2.2.2.1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, actual, WP.spec_ok]
        rw [actual] at admitted
        exact ⟨rfl, increase.2.1, admitted⟩

/-- Publication admission keeps the original payload and assigns the
allocated ticket as its identity. The row charge and queue update occur
together, and failure leaves the scheduler state intact. -/
theorem start_publication_spec {Job Row Reduce Key Queue : Type}
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job (publication.RowPublication Row) Reduce Key)))
    (view : Queue → List (queue.Ticketed (producer.Work Job (publication.RowPublication Row) Reduce Key)))
    (laws : RuntimeQueue.FifoAt native view) (target : Usize) (row : Row) (owner : Option producer.Producer)
    (outstanding : Outstanding) (storage : Queue) (probe : Option completion.ComponentProbe) (ticket : U64) :
    producer.start_publication native target row owner outstanding storage probe ticket
      ⦃ (result, nextOwner, debt, after, nextProbe, next) =>
        match result with
        | .Err _ => nextOwner = owner ∧ debt = outstanding ∧ view after = view storage ∧ nextProbe = probe ∧ next = ticket
        | .Ok () =>
          debt = { outstanding with publications := debt.publications } ∧
          debt.publications.val = outstanding.publications.val + 1 ∧
          AdmissionAt (view storage) ticket (.Publish target ⟨ticket, row, 0#usize, .Width⟩)
            owner probe (.Ok ()) (view after) nextProbe next nextOwner ∧ owner.isSome ⦄ := by
  unfold producer.start_publication
  step with start_owned_spec native view laws (.Publish target ⟨ticket, row, 0#usize, .Width⟩)
    owner outstanding.publications storage probe ticket as ⟨result, nextOwner, debt, after, nextProbe, next, admitted⟩
  cases result with
  | Err _ => exact ⟨admitted.1, by rw [admitted.2.1], admitted.2.2⟩
  | Ok done =>
    cases done
    exact ⟨admitted.2.1, admitted.2.2, admitted.1⟩

/-- A started native answer job keeps its exact payload and key flag.
Failure preserves the owner, debt and agenda. -/
theorem start_kernel_spec {Job Publish Reduce Key Queue : Type}
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (laws : RuntimeQueue.FifoAt native view) (target : Usize) (job : Job) (enforce : Bool)
    (owner : Option producer.Producer) (outstanding : Outstanding) (storage : Queue)
    (probe : Option completion.ComponentProbe) (ticket : U64) :
    producer.start_kernel native target job enforce owner outstanding storage probe ticket
      ⦃ (result, nextOwner, debt, after, nextProbe, next) =>
        match result with
        | .Err _ => nextOwner = owner ∧ debt = outstanding ∧ view after = view storage ∧ nextProbe = probe ∧ next = ticket
        | .Ok () =>
          debt = { outstanding with kernels := debt.kernels } ∧ debt.kernels.val = outstanding.kernels.val + 1 ∧
          AdmissionAt (view storage) ticket (.Kernel target ticket job enforce)
            owner probe (.Ok ()) (view after) nextProbe next nextOwner ∧ owner.isSome ⦄ := by
  unfold producer.start_kernel
  step with start_owned_spec native view laws (.Kernel target ticket job enforce)
    owner outstanding.kernels storage probe ticket as ⟨result, nextOwner, debt, after, nextProbe, next, admitted⟩
  cases result with
  | Err _ => exact ⟨admitted.1, by rw [admitted.2.1], admitted.2.2⟩
  | Ok done =>
    cases done
    exact ⟨admitted.2.1, admitted.2.2, admitted.1⟩

/-- A constraint reduction is charged together with its first ticket. -/
theorem start_reduction_spec {Job Publish State Key Queue : Type}
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish (reduction.ReductionJob State) Key)))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish (reduction.ReductionJob State) Key)))
    (laws : RuntimeQueue.FifoAt native view) (target : Usize) (state : State)
    (owner : Option producer.Producer) (outstanding : Outstanding) (storage : Queue)
    (probe : Option completion.ComponentProbe) (ticket : U64) :
    producer.start_reduction native target state owner outstanding storage probe ticket
      ⦃ (result, nextOwner, debt, after, nextProbe, next) =>
        match result with
        | .Err _ => nextOwner = owner ∧ debt = outstanding ∧ view after = view storage ∧ nextProbe = probe ∧ next = ticket
        | .Ok () =>
          debt = { outstanding with reductions := debt.reductions } ∧ debt.reductions.val = outstanding.reductions.val + 1 ∧
          AdmissionAt (view storage) ticket (.Reduce target ⟨ticket, state⟩)
            owner probe (.Ok ()) (view after) nextProbe next nextOwner ∧ owner.isSome ⦄ := by
  unfold producer.start_reduction
  step with start_owned_spec native view laws (.Reduce target ⟨ticket, state⟩)
    owner outstanding.reductions storage probe ticket as ⟨result, nextOwner, debt, after, nextProbe, next, admitted⟩
  cases result with
  | Err _ => exact ⟨admitted.1, by rw [admitted.2.1], admitted.2.2⟩
  | Ok done =>
    cases done
    exact ⟨admitted.2.1, admitted.2.2, admitted.1⟩

/-- A watch on a closed source admits its unowned check on the shared
agenda. An open source has no immediate notification. -/
theorem notify_closed_source_spec {Job Publish Reduce Key Queue : Type}
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (laws : RuntimeQueue.FifoAt native view) (closed : Bool) (target : Usize)
    (storage : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) :
    producer.notify_closed_source native closed target storage probe allocated
      ⦃ (result, after, nextProbe, next) =>
        nextProbe = probe ∧
        if closed then
          AdmissionAt (view storage) allocated (.CheckClose target) none probe result (view after) probe next none
        else result = .Ok () ∧ after = storage ∧ next = allocated ⦄ := by
  cases closed with
  | false => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    unfold producer.notify_closed_source
    simp only [ite_true]
    refine WP.spec_bind (admit_spec native view laws storage probe allocated (.CheckClose target) none) ?_
    rintro ⟨result, after, nextProbe, next, owner⟩ admitted
    have unchanged : nextProbe = probe ∧ owner = none := by
      cases result with
      | Ok _ => exact ⟨admitted.2.2.2, admitted.2.2.1⟩
      | Err error =>
        cases error <;> exact ⟨admitted.2.1, admitted.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := unchanged
    exact (WP.spec_ok _).mpr ⟨rfl, admitted⟩

def ProbeSubscribedAt {Job Publish Reduce Key Demand Table Row Queue : Type}
    (demandOf : Table → Demand) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → alloc.vec.Vec (delivery.Reader delivery.Consumer))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (before after : List Table) (demand : Demand) (target : Usize) (receipt : registry.Registration)
    (probe : Option completion.ComponentProbe) (finalQueue : Queue) (finalTicket : U64) : Prop :=
  RuntimeRegistry.SubscribedAt demandOf rowsOf closedOf readersOf before after demand (.Probe target) receipt ∧
    ∃ selected queued issued, after[receipt.source.val]? = some selected ∧
      if closedOf selected then AdmissionAt (view queued) issued (.CheckClose target) none probe
        (.Ok ()) (view finalQueue) probe finalTicket none
      else finalQueue = queued ∧ finalTicket = issued

/-- A probe notification either leaves the registry agenda intact or
appends the exact unowned close check after the subscription. -/
def ProbeAgendaAt {Job Publish Reduce Key Queue : Type}
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (target : Usize) (probe : Option completion.ComponentProbe) (queued : Queue) (issued : U64)
    (after : Queue) (next : U64) : Prop :=
  (view after = view queued ∧ next = issued) ∨
    AdmissionAt (view queued) issued (.CheckClose target) none probe (.Ok ()) (view after) probe next none

/-- Success preserves the selected keyed reader and connects the closed
bit of that exact table to the notification on the same agenda. -/
theorem subscribe_probe_with_agenda_spec {Job Publish Reduce Key Demand Table Row Index Queue : Type}
    (copy : core.marker.Copy Demand) (entry : registry.TableEntry Table Demand)
    (ports : registry.TableReaders Table) (directory : registry.DemandMap Index Demand)
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (demandOf : Table → Demand) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → alloc.vec.Vec (delivery.Reader delivery.Consumer))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (fifoLaw : RuntimeQueue.FifoAt native view)
    (mapping : Index → Demand → Option Usize)
    (demand : Demand) (target : Usize) (tables : alloc.vec.Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (probe : Option completion.ComponentProbe) (ticket : U64)
    (closedRead : ∀ table, ports.closed table ⦃ flag => flag = closedOf table ⦄)
    (frame : alloc.vec.Vec Table → Index → Outstanding → Queue → U64 → Prop)
    (subscription : registry.subscribe copy entry ports directory
      (producer.Work.Insts.Rwlog_agendaRegistryActivateWork Job Publish Reduce Key)
      (producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job Publish Reduce Key)
      native demand (.Probe target) tables ids outstanding pending ticket
      ⦃ (result, finalTables, finalIds, finalDebt, queued, issued) =>
        (RuntimeRegistry.At (mapping finalIds) (finalTables.val.map demandOf) ∧
        (match result with
        | .Err _ => True
        | .Ok receipt => RuntimeRegistry.SubscribedAt demandOf rowsOf closedOf readersOf
            tables.val finalTables.val demand (.Probe target) receipt)) ∧
        frame finalTables finalIds finalDebt queued issued ⦄) :
    producer.subscribe_probe copy entry ports directory native demand target tables ids outstanding pending probe ticket
      ⦃ (result, finalTables, finalIds, finalDebt, finalQueue, finalProbe, finalTicket) =>
        (RuntimeRegistry.At (mapping finalIds) (finalTables.val.map demandOf) ∧ finalProbe = probe ∧
        (match result with
        | .Err _ => True
        | .Ok receipt =>
          ProbeSubscribedAt demandOf rowsOf closedOf readersOf view tables.val finalTables.val demand target
            receipt probe finalQueue finalTicket)) ∧
        ∃ queued issued, frame finalTables finalIds finalDebt queued issued ∧
          ProbeAgendaAt view target probe queued issued finalQueue finalTicket ⦄ := by
  unfold producer.subscribe_probe
  step with subscription as ⟨result, finalTables, finalIds, debt, queued, issued, valid, registered, savedAgenda⟩
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨valid, rfl, trivial, queued, issued, savedAgenda, .inl ⟨rfl, rfl⟩⟩
  | Ok receipt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨selected, exactSlot, _, _, _⟩ := registered.selected
    have within := (List.getElem?_eq_some_iff.mp exactSlot).1
    step with alloc.vec.Vec.index_usize_spec finalTables receipt.source within as ⟨table, atSlot⟩
    have exactRead : finalTables.val[receipt.source.val] = selected := (List.getElem?_eq_some_iff.mp exactSlot).2
    rw [atSlot, exactRead]
    step with closedRead selected as ⟨closed, exactClosed⟩
    subst closed
    step with notify_closed_source_spec native view fifoLaw (closedOf selected) target queued probe issued as
      ⟨notified, finalQueue, finalProbe, finalTicket, sameProbe, notice⟩
    cases notified with
    | Err err =>
      have kept : ProbeAgendaAt view target probe queued issued finalQueue finalTicket := by
        cases closed : closedOf selected
        · simp only [closed, Bool.false_eq_true, ite_false] at notice
          cases notice.1
        · simp only [closed, ite_true] at notice
          cases err <;> exact .inl ⟨notice.1, notice.2.2.1⟩
      cases err <;> exact (WP.spec_ok _).mpr ⟨valid, sameProbe, trivial, queued, issued, savedAgenda, kept⟩
    | Ok value =>
      cases value
      have kept : ProbeAgendaAt view target probe queued issued finalQueue finalTicket := by
        cases closed : closedOf selected
        · simp only [closed, Bool.false_eq_true, ite_false] at notice
          exact .inl ⟨congrArg view notice.2.1, notice.2.2⟩
        · exact .inr (by simpa only [closed, ite_true] using notice)
      exact (WP.spec_ok _).mpr ⟨valid, sameProbe, ⟨registered, selected, queued, issued, exactSlot, by
        cases closed : closedOf selected
        · simp only [closed, Bool.false_eq_true, ite_false] at notice ⊢
          exact notice.2
        · simpa only [closed, ite_true] using notice⟩, queued, issued, savedAgenda, kept⟩

/-- Success preserves the selected keyed reader and connects the closed
bit of that exact table to the notification on the same agenda. -/
theorem subscribe_probe_spec {Job Publish Reduce Key Demand Table Row Index Queue : Type}
    (copy : core.marker.Copy Demand) (entry : registry.TableEntry Table Demand)
    (ports : registry.TableReaders Table) (directory : registry.DemandMap Index Demand)
    (native : queue.Fifo Queue (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (demandOf : Table → Demand) (rowsOf : Table → List Row) (closedOf : Table → Bool)
    (readersOf : Table → alloc.vec.Vec (delivery.Reader delivery.Consumer))
    (view : Queue → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (fifoLaw : RuntimeQueue.FifoAt native view)
    (mapping : Index → Demand → Option Usize)
    (demand : Demand) (target : Usize) (tables : alloc.vec.Vec Table) (ids : Index)
    (outstanding : Outstanding) (pending : Queue) (probe : Option completion.ComponentProbe) (ticket : U64)
    (closedRead : ∀ table, ports.closed table ⦃ flag => flag = closedOf table ⦄)
    (subscription : registry.subscribe copy entry ports directory
      (producer.Work.Insts.Rwlog_agendaRegistryActivateWork Job Publish Reduce Key)
      (producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job Publish Reduce Key)
      native demand (.Probe target) tables ids outstanding pending ticket
      ⦃ (result, finalTables, finalIds, _, _, _) =>
        RuntimeRegistry.At (mapping finalIds) (finalTables.val.map demandOf) ∧
        match result with
        | .Err _ => True
        | .Ok receipt => RuntimeRegistry.SubscribedAt demandOf rowsOf closedOf readersOf
            tables.val finalTables.val demand (.Probe target) receipt ⦄) :
    producer.subscribe_probe copy entry ports directory native demand target tables ids outstanding pending probe ticket
      ⦃ (result, finalTables, finalIds, _, finalQueue, finalProbe, finalTicket) =>
        RuntimeRegistry.At (mapping finalIds) (finalTables.val.map demandOf) ∧ finalProbe = probe ∧
        match result with
        | .Err _ => True
        | .Ok receipt =>
          ProbeSubscribedAt demandOf rowsOf closedOf readersOf view tables.val finalTables.val demand target
            receipt probe finalQueue finalTicket ⦄ :=
  WP.spec_mono
    (subscribe_probe_with_agenda_spec copy entry ports directory native demandOf rowsOf closedOf readersOf
      view fifoLaw mapping demand target tables ids outstanding pending probe ticket closedRead
      (fun _ _ _ _ _ => True) (WP.spec_mono subscription (fun _ receipt => ⟨receipt, trivial⟩)))
    (fun _ receipt => receipt.1)

theorem retire_spec (outstanding : Usize) :
    producer.retire outstanding ⦃ (result, remaining) =>
      match result with
      | .Err error => error = .Invalid ∧ outstanding.val = 0 ∧ remaining = outstanding
      | .Ok _ => remaining.val + 1 = outstanding.val ⦄ := by
  unfold producer.retire
  simp only [lift, Std.bind_ok]
  have checked := Usize.checked_sub_bv_spec outstanding 1#usize
  cases removed : outstanding.checked_sub 1#usize with
  | none =>
    rw [removed] at checked
    exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, rfl⟩
  | some remaining =>
    rw [removed] at checked
    apply (WP.spec_ok _).mpr
    change remaining.val + 1 = outstanding.val
    have positive : 1 ≤ outstanding.val := checked.1
    have reduced : remaining.val = outstanding.val - 1 := checked.2.1
    rw [reduced, Nat.sub_add_cancel positive]

structure ServiceView (S Work Effect Error : Type) where
  owner : Work → Option Usize
  outstanding : S → Usize → Option Usize
  dispatched : S → Work → core.result.Result Effect Error → S → Prop
  installed : S → Usize → Usize → S → Prop
  closure : RuntimeCompletion.ClosureView S Error

abbrev ServiceView.checked {S Work Effect Error : Type} (view : ServiceView S Work Effect Error) :=
  RuntimeCompletion.ClosureStep view.closure

def CountUpdate {S Work Effect Error : Type} (view : ServiceView S Work Effect Error)
    (before after : S) (owner remaining : Usize) : Prop :=
  ∀ table, view.outstanding after table =
    if table = owner then some remaining else view.outstanding before table

def afterCheck {Effect Error : Type} (effect : Effect) : core.result.Result Unit Error → core.result.Result Effect Error
  | .Ok _ => .Ok effect
  | .Err error => .Err error

/-- Each handler supplies its own state transition. The extracted
dispatcher selects the appropriate handler and forwards the ticket's
exact payload. The closure callback also services unowned notices. -/
structure ServiceLaws {S Job Publish Reduce Key Effect Error : Type}
    (native : producer.Service S Job Publish Reduce Key Effect Error)
    (closing : completion.TableClosure S Error)
    (view : ServiceView S (producer.Work Job Publish Reduce Key) Effect Error)
    (valid : S → Prop) (notified : Effect) : Prop where
  activate : ∀ state node instruction, valid state → native.activate state node instruction ⦃ (result, after) =>
    valid after ∧ view.dispatched state
      (match instruction with | none => .Activate node | some pc => .ResumeActivation node pc) result after ⦄
  kernel : ∀ state node id job enforce, valid state → native.kernel state node id job enforce ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Kernel node id job enforce) result after ⦄
  publish : ∀ state node job, valid state → native.publish state node job ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Publish node job) result after ⦄
  reduce : ∀ state node job, valid state → native.reduce state node job ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Reduce node job) result after ⦄
  join : ∀ state pair, valid state → native.join state pair ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Join pair) result after ⦄
  wake : ∀ state source next limit, valid state → native.wake state source next limit ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Wake source next limit) result after ⦄
  consume : ∀ state source reader, valid state → native.consume state source reader ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.Consume source reader) result after ⦄
  closeReaders : ∀ state source next limit, valid state → native.close_readers state source next limit ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.CloseReaders source next limit) result after ⦄
  closure : ∀ state, valid state → native.service_closure state ⦃ (result, after) =>
    valid after ∧ view.dispatched state .Closure result after ⦄
  build : ∀ state, valid state → native.build_completion state ⦃ (result, after) =>
    valid after ∧ view.dispatched state .BuildCompletion result after ⦄
  copy : ∀ state node, valid state → native.copy_completion state node ⦃ (result, after) =>
    valid after ∧ view.dispatched state (.CopyCompletion node) result after ⦄
  borrow : ∀ state owner, valid state → native.producer_mut state owner ⦃ (cell, release) =>
    cell.map producer.Producer.outstanding = view.outstanding state owner ∧ release cell = state ∧
    ∀ producer remaining, cell = some producer → remaining.val + 1 = producer.outstanding.val →
      let after := release (some { producer with outstanding := remaining })
      valid after ∧ view.installed state owner remaining after ∧ CountUpdate view state after owner remaining ⦄
  check : RuntimeCompletion.ClosureLaws closing view.closure valid
  notice : ∀ state node reported after,
    view.dispatched state (.CheckClose node) reported after ↔
      ∃ result, view.checked state node result after ∧ afterCheck notified result = reported

/-- A service receipt records which callbacks ran, including the exact
intermediate host states for a successful dispatch and its retirement. -/
inductive ServiceStep {S Work Effect Error : Type} (view : ServiceView S Work Effect Error)
    (state : S) (work : Work) (invalid : Error) : core.result.Result Effect Error → S → Prop where
  | dispatchFailed {error after} :
      view.dispatched state work (.Err error) after →
      ServiceStep view state work invalid (.Err error) after
  | unowned {effect after} :
      view.owner work = none →
      view.dispatched state work (.Ok effect) after →
      ServiceStep view state work invalid (.Ok effect) after
  | missingOwner {effect after owner} :
      view.owner work = some owner →
      view.dispatched state work (.Ok effect) after →
      view.outstanding after owner = none →
      ServiceStep view state work invalid (.Err invalid) after
  | underflow {effect after owner outstanding} :
      view.owner work = some owner →
      view.dispatched state work (.Ok effect) after →
      view.outstanding after owner = some outstanding →
      outstanding.val = 0 →
      ServiceStep view state work invalid (.Err invalid) after
  | retired {effect dispatched owner previous remaining retired checked after} :
      view.owner work = some owner →
      view.dispatched state work (.Ok effect) dispatched →
      view.outstanding dispatched owner = some previous →
      remaining.val + 1 = previous.val →
      view.installed dispatched owner remaining retired →
      CountUpdate view dispatched retired owner remaining →
      view.checked retired owner checked after →
      ServiceStep view state work invalid (afterCheck effect checked) after

/-- Work that can extend a table charges that table. Independent notices
and the root's layer construction do not own a table's row work. -/
def workOwner {Job Publish Reduce Key : Type} : producer.Work Job Publish Reduce Key → Option Usize
  | .Activate node | .ResumeActivation node _ | .Kernel node _ _ _
  | .Publish node _ | .Reduce node _ | .CopyCompletion node => some node
  | .Join pair => some pair.arrival.target
  | .Wake _ _ _ | .Consume _ _ | .CloseReaders _ _ _ | .Closure
  | .CheckClose _ | .BuildCompletion => none

theorem work_owner_spec {Job Publish Reduce Key : Type} (work : producer.Work Job Publish Reduce Key) :
    producer.Work.owner work ⦃ owner => owner = workOwner work ⦄ := by
  cases work <;> exact (WP.spec_ok _).mpr rfl

section NativeService

variable {Job Publish Reduce Key : Type}
local notation "NativeWork" => producer.Work Job Publish Reduce Key

/-- The live dispatcher reads the native work constructor and passes its
unchanged fields to the corresponding operation. -/
theorem dispatch_spec {S Effect Error : Type}
    {native : producer.Service S Job Publish Reduce Key Effect Error}
    {closing : completion.TableClosure S Error}
    {view : ServiceView S NativeWork Effect Error} {valid : S → Prop} {notified : Effect}
    (laws : ServiceLaws native closing view valid notified) (state : S) (work : NativeWork) (ready : valid state) :
    producer.dispatch native closing state work notified ⦃ (result, after) =>
      valid after ∧ view.dispatched state work result after ⦄ := by
  unfold producer.dispatch
  cases work with
  | Activate node => exact laws.activate state node none ready
  | ResumeActivation node pc => exact laws.activate state node (some pc) ready
  | Kernel node id job enforce => exact laws.kernel state node id job enforce ready
  | Publish node job => exact laws.publish state node job ready
  | Reduce node job => exact laws.reduce state node job ready
  | Join pair => exact laws.join state pair ready
  | Wake source next limit => exact laws.wake state source next limit ready
  | Consume source reader => exact laws.consume state source reader ready
  | CloseReaders source next limit => exact laws.closeReaders state source next limit ready
  | Closure => exact laws.closure state ready
  | BuildCompletion => exact laws.build state ready
  | CopyCompletion node => exact laws.copy state node ready
  | CheckClose node =>
    refine WP.spec_bind (RuntimeCompletion.check_table_spec laws.check state node ready) ?_
    rintro ⟨result, after⟩ ⟨safe, checked⟩
    change Std.bind _ _ ⦃ _ => _ ⦄
    cases result with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨safe, (laws.notice state node (.Err error) after).mpr ⟨.Err error, checked, rfl⟩⟩
    | Ok done =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      exact ⟨safe, (laws.notice state node (.Ok notified) after).mpr ⟨.Ok done, checked, rfl⟩⟩

/-- Each live handler runs once. An owned handler stays charged until its
dispatch has finished queuing successors. The closure check sees exactly
the retired count and can report its own error after retirement. -/
theorem service_spec {S Effect Error : Type} {native : producer.Service S Job Publish Reduce Key Effect Error}
    {closing : completion.TableClosure S Error}
    {view : ServiceView S NativeWork Effect Error} {valid : S → Prop} {notified : Effect}
    (laws : ServiceLaws native closing view valid notified) (state : S) (work : NativeWork) (invalid : Error) (ready : valid state)
    (owns : view.owner work = workOwner work) :
    producer.service native closing state work invalid notified ⦃ (result, after) =>
      valid after ∧ ServiceStep view state work invalid result after ⦄ := by
  unfold producer.service
  step with work_owner_spec work as ⟨owner, classified⟩
  have readsOwner := classified.trans owns.symm
  refine WP.spec_bind (dispatch_spec laws state work ready) ?_
  rintro ⟨result, dispatched⟩ ⟨dispatchValid, dispatchedAt⟩
  change Std.bind _ _ ⦃ _ => _ ⦄
  cases result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨dispatchValid, .dispatchFailed dispatchedAt⟩
  | Ok effect =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases owner with
    | none =>
      exact (WP.spec_ok _).mpr ⟨dispatchValid, .unowned readsOwner.symm dispatchedAt⟩
    | some target =>
      step with laws.borrow dispatched target dispatchValid as ⟨cell, release, readsCount, same, write⟩
      cases cell with
      | none =>
        rw [same]
        exact (WP.spec_ok _).mpr ⟨dispatchValid, .missingOwner readsOwner.symm dispatchedAt readsCount.symm⟩
      | some producer =>
        step with retire_spec producer.outstanding as ⟨result, remaining, retiredCount⟩
        cases result with
        | Err error =>
          rw [retiredCount.2.2, same]
          exact (WP.spec_ok _).mpr ⟨dispatchValid,
            .underflow readsOwner.symm dispatchedAt readsCount.symm retiredCount.2.1⟩
        | Ok done =>
          let retired := release (some { producer with outstanding := remaining })
          obtain ⟨retireValid, installed, counts⟩ := write producer remaining rfl retiredCount
          refine WP.spec_bind (RuntimeCompletion.check_table_spec laws.check retired target retireValid) ?_
          rintro ⟨checked, after⟩ ⟨afterValid, checkedAt⟩
          change Std.bind _ _ ⦃ _ => _ ⦄
          cases checked with
          | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok, Std.bind_ok, WP.spec_ok]
            exact ⟨afterValid, .retired readsOwner.symm dispatchedAt readsCount.symm retiredCount installed counts checkedAt⟩
          | Ok closed =>
            simp only [Std.bind_ok, WP.spec_ok]
            exact ⟨afterValid, .retired readsOwner.symm dispatchedAt readsCount.symm retiredCount installed counts checkedAt⟩

/-- Follow the physical agenda and retained rows through dispatch,
retirement and checking, including a reported failure. -/
theorem ServiceStep.appends {S Work Entry Effect Error Row : Type}
    {view : ServiceView S Work Effect Error} {state final : S} {work : Work}
    {error : Error} {result : core.result.Result Effect Error}
    (receipt : ServiceStep view state work error result final) (agenda : S → List Entry) (rows : S → List Row)
    (ran : ∀ result after, view.dispatched state work result after →
      agenda state <+: agenda after ∧ rows state <+: rows after)
    (installed : ∀ before owner remaining after, view.installed before owner remaining after →
      agenda after = agenda before ∧ rows after = rows before)
    (checked : ∀ before owner result after, view.checked before owner result after →
      agenda before <+: agenda after ∧ rows after = rows before) :
    agenda state <+: agenda final ∧ rows state <+: rows final := by
  cases receipt with
  | dispatchFailed workAt | unowned _ workAt | missingOwner _ workAt _ | underflow _ workAt _ _ =>
    exact ran _ _ workAt
  | retired _ workAt _ _ stored _ closeAt =>
    obtain ⟨nextAgenda, nextRows⟩ := ran _ _ workAt
    obtain ⟨sameAgenda, sameRows⟩ := installed _ _ _ _ stored
    obtain ⟨closeAgenda, closeRows⟩ := checked _ _ _ _ closeAt
    exact ⟨nextAgenda.trans (sameAgenda ▸ closeAgenda), (closeRows.trans sameRows).symm ▸ nextRows⟩

end NativeService

/-- When an owned dispatch leaves zero work, its closure check ran with a
retired count of zero. The closure callbacks can queue work but do not
retire any of it. -/
theorem ServiceStep.checks_idle {S Work Effect Error : Type}
    {view : ServiceView S Work Effect Error} {state after : S} {work : Work}
    {invalid : Error} {result : core.result.Result Effect Error} {target : Usize}
    (receipt : ServiceStep view state work invalid result after)
    (healthy : ∃ effect, result = .Ok effect) (owned : view.owner work = some target)
    (idle : view.outstanding after target = some 0#usize)
    (countGrows : ∀ retired last count next,
      view.outstanding retired target = some count → view.checked retired target (.Ok ()) last →
      view.outstanding last target = some next → count.val ≤ next.val) :
    ∃ retired, view.outstanding retired target = some 0#usize ∧
      view.checked retired target (.Ok ()) after := by
  obtain ⟨event, succeeded⟩ := healthy
  cases receipt with
  | dispatchFailed _ | missingOwner _ _ _ | underflow _ _ _ _ => cases succeeded
  | unowned notOurs _ => simp [owned] at notOurs
  | @retired effect dispatched owner previous remaining retired checked after owns _ _ _ _ update ran =>
    have same : owner = target := Option.some.inj (owns.symm.trans owned)
    subst owner
    have before : view.outstanding retired target = some remaining := by
      rw [update target, ite_eq_left rfl]
    cases checked with
    | Err _ => cases succeeded
    | Ok status =>
      cases status
      have empty := countGrows retired after remaining 0#usize before ran idle
      have zero : remaining = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
      exact ⟨retired, zero ▸ before, ran⟩

def queuedFor {T : Type} (owns : T → Option Usize) (table : Usize)
    (waiting : List (queue.Ticketed T)) : Nat :=
  waiting.countP fun ticket => owns ticket.work == some table

def Owed {T : Type} (owns : T → Option Usize) (table : Usize)
    (waiting : List (queue.Ticketed T)) (running : Option Usize) : Nat :=
  queuedFor owns table waiting + if running = some table then 1 else 0

/-- Moving the FIFO head into service preserves every table's count. -/
theorem offered_preserves_owed {T : Type} (owns : T → Option Usize) (target : Usize)
    (ticket : queue.Ticketed T) (remaining : List (queue.Ticketed T)) :
    Owed owns target (ticket :: remaining) none = Owed owns target remaining (owns ticket.work) := by
  simp [Owed, queuedFor, List.countP_cons]

/-- The updated borrowed cell is the charge for the exact native
queue, including the running item. The allocation frontier stays aligned
on both success and failure. -/
theorem admit_preserves_owed {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (first allocated : U64) (work : T)
    (owner : Option producer.Producer) (owns : T → Option Usize) (running : Option Usize)
    (target : Usize) (corresponds : owner.isSome = (owns work).isSome)
    (counts : ∀ producer, owner = some producer → owns work = some target →
      producer.outstanding.val = Owed owns target (view queue) running)
    (aligned : RuntimeQueue.Contiguous first.val allocated.val (view queue)) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe, nextAllocated, nextOwner) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe nextAllocated nextOwner ∧
      RuntimeQueue.Contiguous first.val nextAllocated.val (view after) ∧
      (if owns work = some target then
        (nextOwner.map fun producer => producer.outstanding.val).getD (Owed owns target (view queue) running)
      else Owed owns target (view queue) running) = Owed owns target (view after) running ⦄ := by
  refine WP.spec_mono (admit_spec native view laws queue probe allocated work owner) ?_
  rintro ⟨result, after, active, nextAllocated, nextOwner⟩ transition
  refine ⟨transition, ?_⟩
  cases result with
  | Err error =>
    have unchanged : view after = view queue ∧ nextAllocated = allocated ∧ nextOwner = owner := by
      cases error <;> exact ⟨transition.1, transition.2.2.1, transition.2.2.2.1⟩
    obtain ⟨stable, allocatedAt, ownerAt⟩ := unchanged
    rw [stable, allocatedAt, ownerAt]
    refine ⟨aligned, ?_⟩
    split
    · rename_i label
      cases owner with
      | none => rfl
      | some producer => exact counts producer rfl label
    · rfl
  | Ok receipt =>
    cases receipt
    obtain ⟨advances, appended, producerAt⟩ := transition
    refine ⟨?_, ?_⟩
    · rw [advances, appended]
      exact aligned.append ⟨allocated, work⟩ rfl
    · rw [appended]
      by_cases here : owns work = some target
      · cases owner with
        | none => simp [here] at corresponds
        | some producer =>
          obtain ⟨_, ⟨count, updated, increased⟩, _⟩ := producerAt
          have charged := counts producer rfl here
          simp [here, updated, increased, charged, Owed, queuedFor]
          omega
      · simp [here, Owed, queuedFor]

/-- Retiring an item only after its successors have been admitted leaves
the producer with exactly the number of queued obligations. -/
theorem retire_leaves_queue {T : Type} (owns : T → Option Usize) (target outstanding : Usize)
    (waiting : List (queue.Ticketed T))
    (accounted : outstanding.val = Owed owns target waiting (some target)) :
    producer.retire outstanding ⦃ (result, remaining) =>
      result = .Ok () ∧ remaining.val = Owed owns target waiting none ⦄ := by
  refine WP.spec_mono (retire_spec outstanding) ?_
  rintro ⟨result, remaining⟩ exactCount
  have positive : outstanding.val = queuedFor owns target waiting + 1 := by simpa [Owed] using accounted
  cases result with
  | Err error =>
    have zero : outstanding.val = 0 := exactCount.2.1
    omega
  | Ok done =>
    cases done
    refine ⟨rfl, ?_⟩
    have paid : remaining.val + 1 = outstanding.val := exactCount
    simpa [Owed] using Nat.add_right_cancel (paid.trans positive)

/-- Between work items, a zero count is exact absence of row-producing
tickets for this table. Unrelated work may still be queued. -/
theorem zero_owed {T : Type} (owns : T → Option Usize) (target : Usize)
    (waiting : List (queue.Ticketed T)) :
    Owed owns target waiting none = 0 ↔ ∀ ticket ∈ waiting, owns ticket.work ≠ some target := by
  simp [Owed, queuedFor]

theorem accounted_close_exact {T A B C : Type} (owns : T → Option Usize) (target pending : Usize)
    (waiting : List (queue.Ticketed T)) (accounted : pending.val = Owed owns target waiting none)
    (join : Bool) (left right : completion.InputProgress)
    {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C)
    (lhs : RuntimeCompletion.InputAt leftFull leftSeen left)
    (rhs : RuntimeCompletion.InputAt rightFull rightSeen right)
    (ran : (∀ ticket ∈ waiting, owns ticket.work ≠ some target) → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    completion.can_close pending join left right ⦃ sealed =>
      sealed = true → output = combine leftFull rightFull ⦄ := by
  apply RuntimeCompletion.can_close_exact pending join left right combine lhs rhs _ leftZero rightZero
  intro idle
  exact ran ((zero_owed owns target waiting).mp (accounted.symm.trans idle))

end RwLogVerified.RuntimeProducer
