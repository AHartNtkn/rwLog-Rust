import RwLogVerified.RuntimeDeliveryInvariant
import RwLogVerified.RuntimePublicationKey
import RwLog.Runtime.ScopedFairService

/-! The native queue and reader receipts justify fair service of one
registered producer/reader pair across the full runtime agenda. -/

namespace RwLogVerified.RuntimeDeliveryInvariant

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda
open RwLog.Runtime DeliveryInvariant SchedulerInvariant
open RuntimeDelivery

private def cursorView {Route : Type} (reader : Reader Route) : Cursor :=
  ⟨reader.next.val, reader.queued⟩

private theorem raw_cursor {Route : Type} (rows source : Nat) (readers : Vec (Reader Route))
    (pending : List GlobalJob) (index : Nat) (seen : Cursor)
    (observed : (snapshot rows readers.val source pending).readers index = some seen) :
    ∃ raw, readers.val[index]? = some raw ∧ cursorView raw = seen := by
  change readers.val[index]?.map cursorView = some seen at observed
  cases read : readers.val[index]? with
  | none => simp [read] at observed
  | some raw => exact ⟨raw, rfl, by simpa [read] using observed⟩

private theorem snapshot_cursor {Route : Type} (rows source : Nat) (readers : Vec (Reader Route))
    (pending : List GlobalJob) (index : Nat) (raw : Reader Route) (read : readers.val[index]? = some raw) :
    (snapshot rows readers.val source pending).readers index = some (cursorView raw) := by
  change readers.val[index]?.map cursorView = some (cursorView raw)
  simp [read]

private def wakes (source next limit : Nat) (record : delivery.Woken) : List GlobalJob :=
  (if record.armed then [some (source, .consume next)] else []) ++
  (record.successor.toList.map fun after => some (source, .wake after.val limit))

def WakeServiceAt {Route Work Queue : Type} (readers : Vec (Reader Route)) (rows source next limit : Usize)
    (view : Queue → List (queue.Ticketed Work)) (project : Work → GlobalJob) (pending : Queue) (ticket : U64)
    (out : Fallible delivery.Woken delivery.DeliveryError × Vec (Reader Route) × Queue × U64) : Prop :=
  match out.1 with
  | .Err _ => out.2.1.val = readers.val ∧ view out.2.2.1 = view pending ∧ out.2.2.2 = ticket
  | .Ok record => WakeAt readers rows next limit (.Ok record, out.2.1) ∧
      (view out.2.2.1).map (fun entry => project entry.work) =
      (view pending).map (fun entry => project entry.work) ++ wakes source.val next.val limit.val record

/-- Exact posts of the native queue writes, including both ticket values
when one wake admits a reader and advances its scanner. -/
inductive WakeAgendaAt {Work : Type} (construct : delivery.DeliveryWork Work)
    (source next limit : Usize) (before after : List (queue.Ticketed Work)) (ticket issued : U64) : Prop where
  | stable : after = before → issued = ticket → WakeAgendaAt construct source next limit before after ticket issued
  | consume (work : Work) : construct.consume source next = .ok work →
      after = before ++ [⟨ticket, work⟩] → issued.val = ticket.val + 1 →
      WakeAgendaAt construct source next limit before after ticket issued
  | wake (cursor : Usize) (work : Work) : construct.wake source cursor limit = .ok work →
      after = before ++ [⟨ticket, work⟩] → issued.val = ticket.val + 1 →
      WakeAgendaAt construct source next limit before after ticket issued
  | both (cursor : Usize) (consume wake : Work) (middle : U64) :
      construct.consume source next = .ok consume → construct.wake source cursor limit = .ok wake →
      after = before ++ [⟨ticket, consume⟩] ++ [⟨middle, wake⟩] →
      middle.val = ticket.val + 1 → issued.val = middle.val + 1 →
      WakeAgendaAt construct source next limit before after ticket issued

private theorem with_result {T : Type} {call : Result T} {P : T → Prop}
    (checked : call ⦃ value => P value ⦄) :
    call ⦃ value => P value ∧ call = .ok value ⦄ := by
  cases returned : call using Result.cases with
  | ret value =>
    rw [returned, WP.spec_ok] at checked
    exact (WP.spec_ok _).mpr ⟨checked, rfl⟩
  | vis effect next => exact ((WP.spec_vis _ _).mp (returned ▸ checked)).elim
  | div => exact (WP.spec_div.mp (returned ▸ checked)).elim

/-- The live wake changes the reader and appends exactly its reader and
scanner successors in the order used by the FIFO service proof. -/
theorem service_wake_spec {Route Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → GlobalJob) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (readers : Vec (Reader Route)) (rows source next limit : Usize) (pending : Queue) (ticket : U64) :
    delivery.service_wake construct queueLaw readers rows source next limit pending ticket ⦃ out =>
      WakeServiceAt readers rows source next limit view project pending ticket out ∧
      WakeAgendaAt construct source next limit (view pending) (view out.2.2.1) ticket out.2.2.2 ⦄ := by
  unfold delivery.service_wake
  step with wake_reader_checked_spec readers rows next limit ticket as ⟨outcome, installed, checked⟩
  cases outcome with
  | Err error =>
    have same : installed.val = readers.val := by
      cases error with
      | Invalid => exact checked.2.1
      | Capacity => exact checked.1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WakeServiceAt, same, WP.spec_ok, WakeAgendaAt.stable]
  | Ok record =>
    obtain ⟨receipt, budget⟩ := checked
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    · rename_i armed
      have positive : 1 ≤ wakeCount record.armed record.successor := by simp [wakeCount, armed]
      step with with_result (constructs.consume source next) as ⟨consume, consumeTag, actualConsume⟩
      step with RuntimeQueue.schedule_spec queueLaw view law pending ticket consume as ⟨t1, q1, scheduled⟩
      cases t1 with
      | none =>
        have exhausted : U64.max < ticket.val + 1 := scheduled.1
        exact False.elim (by omega)
      | some issued =>
        have consumeQueue : view q1 = view pending ++ [⟨ticket, consume⟩] := scheduled.2
        have nextTicket : issued.val = ticket.val + 1 := scheduled.1
        simp only [core.option.Option.ok_or, Std.bind_ok]
        split
        · rename_i done
          rw [WP.spec_ok]
          exact ⟨⟨receipt, by simp [consumeQueue, wakes, armed, done, consumeTag]⟩,
            .consume consume actualConsume consumeQueue nextTicket⟩
        · rename_i after more
          step with with_result (constructs.wake source after limit) as ⟨wake, wakeTag, actualWake⟩
          step with RuntimeQueue.schedule_spec queueLaw view law q1 issued wake as ⟨t2, q2, scanner⟩
          cases t2 with
          | none =>
            have exhausted : U64.max < issued.val + 1 := scanner.1
            have two : wakeCount record.armed record.successor = 2 := by simp [wakeCount, armed, more]
            exact False.elim (by omega)
          | some resumed =>
            have wakeQueue : view q2 = view q1 ++ [⟨issued, wake⟩] := scanner.2
            simp only [Std.bind_ok, WP.spec_ok]
            exact ⟨⟨receipt, by simp [wakeQueue, consumeQueue, wakes, armed, more, consumeTag, wakeTag,
              List.append_assoc]⟩,
              .both after consume wake issued actualConsume actualWake (wakeQueue.trans (by rw [consumeQueue]))
                nextTicket scanner.1⟩
    · rename_i idle
      split
      · rename_i done
        rw [WP.spec_ok]
        exact ⟨⟨receipt, by simp [wakes, idle, done]⟩, .stable rfl rfl⟩
      · rename_i after more
        step with with_result (constructs.wake source after limit) as ⟨wake, wakeTag, actualWake⟩
        step with RuntimeQueue.schedule_spec queueLaw view law pending ticket wake as ⟨t1, q1, scanner⟩
        cases t1 with
        | none =>
          have exhausted : U64.max < ticket.val + 1 := scanner.1
          have one : wakeCount record.armed record.successor = 1 := by simp [wakeCount, idle, more]
          exact False.elim (by omega)
        | some resumed =>
          have wakeQueue : view q1 = view pending ++ [⟨ticket, wake⟩] := scanner.2
          simp only [core.option.Option.ok_or, Std.bind_ok, WP.spec_ok]
          exact ⟨⟨receipt, by simp [wakeQueue, wakes, idle, more, wakeTag]⟩,
            .wake after wake actualWake wakeQueue scanner.1⟩

theorem service_wake_healthy {Route Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → GlobalJob) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (readers : Vec (Reader Route)) (rows source next limit : Usize) (pending : Queue) (ticket : U64)
    (healthy : Healthy (snapshot rows.val readers.val source.val
      (some (source.val, .wake next.val limit.val) :: (view pending).map (fun entry => project entry.work)))) :
    delivery.service_wake construct queueLaw readers rows source next limit pending ticket ⦃ out =>
      ∀ record, out.1 = .Ok record →
        Healthy (snapshot rows.val out.2.1.val source.val
          ((view out.2.2.1).map (fun entry => project entry.work))) ⦄ := by
  apply WP.spec_mono (service_wake_spec construct project constructs queueLaw view law readers rows source next limit pending ticket)
  rintro ⟨outcome, after, queued, issued⟩ checked record produced
  change outcome = .Ok record at produced
  subst outcome
  obtain ⟨receipt, successors⟩ := checked.1
  change (view queued).map (fun entry => project entry.work) =
    (view pending).map (fun entry => project entry.work) ++ wakes source.val next.val limit.val record at successors
  change Healthy (snapshot rows.val after.val source.val ((view queued).map (fun entry => project entry.work)))
  rw [successors]
  exact woke_healthy source.val rows next limit readers after _ record receipt healthy

/-- Successful registration preserves reader coverage and updates the
delivery count by exactly the unread prefix of the new cursor. -/
theorem register_active_healthy {Route Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → GlobalJob) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (readers : Vec (Reader Route)) (retained source : Usize) (route : Route) (debt : Usize)
    (pending : Queue) (ticket : U64) (other : Nat)
    (healthy : Healthy (snapshot retained.val readers.val source.val
      ((view pending).map (fun entry => project entry.work))))
    (exactBefore : debt.val = owed retained.val readers.val + other) :
    delivery.register_active construct queueLaw readers retained source route debt pending ticket ⦃ out =>
      ∀ record, out.1 = .Ok record →
        out.2.2.1.val = owed retained.val out.2.1.val + other ∧
        Healthy (snapshot retained.val out.2.1.val source.val
          ((view out.2.2.2.1).map (fun entry => project entry.work))) ⦄ := by
  apply WP.spec_mono
    (register_active_spec construct project constructs queueLaw view law readers retained source route debt pending ticket)
  rintro ⟨outcome, installed, updated, queued, issued⟩ checked record produced
  change outcome = .Ok record at produced
  subst outcome
  obtain ⟨receipt, changed, scheduled⟩ := checked
  change updated = record.debt at changed
  change (view queued).map (fun entry => project entry.work) =
    (view pending).map (fun entry => project entry.work) ++
      if record.queued then [some (source.val, .consume record.reader.val)] else [] at scheduled
  change updated.val = owed retained.val installed.val + other ∧
    Healthy (snapshot retained.val installed.val source.val ((view queued).map (fun entry => project entry.work)))
  rw [changed, scheduled]
  exact ⟨registration_debt readers installed retained route debt record other receipt exactBefore,
    registered_healthy source.val retained readers installed _ route debt record receipt healthy⟩

def publicationWake (source : Nat) : delivery.Publication → List GlobalJob
  | .Duplicate => []
  | .Appended _ readers => if 0 < readers.val then [some (source, .wake 0 readers.val)] else []

private theorem blocks_publication_spec (leaves : Slice (Option Usize)) (path readers publications : Usize)
    (ticket : U64) :
    publication.blocks_publication leaves path readers publications ticket ⦃ blocked =>
      blocked = true ↔ ticket = core.num.U64.MAX ∧ 0 < readers.val ∧ 0 < publications.val ∧
        leaves.val[path.val]? = some none ⦄ := by
  unfold publication.blocks_publication
  split
  · rename_i exhausted
    split
    · rename_i hasReaders
      have positive : 0 < readers.val := by scalar_tac
      split
      · rename_i inService
        have owed : 0 < publications.val := by scalar_tac
        change (if path < leaves.len then _ else _) ⦃ blocked =>
          blocked = true ↔ ticket = core.num.U64.MAX ∧ 0 < readers.val ∧ 0 < publications.val ∧
            leaves.val[path.val]? = some none ⦄
        split
        · rename_i found
          have inside : path.val < leaves.val.length := by scalar_tac
          step with Slice.index_usize_spec leaves path inside as ⟨leaf, read⟩
          have seen : leaves.val[path.val]? = some leaf := List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩
          cases leaf <;> simp [exhausted, positive, owed, seen]
        · rename_i missing
          have outside : leaves.val[path.val]? = none := List.getElem?_eq_none (by scalar_tac)
          simp [exhausted, positive, owed, outside, WP.spec_ok]
      · rename_i noService
        have zero : publications.val = 0 := by scalar_tac
        simp [zero, WP.spec_ok]
    · rename_i noReaders
      have zero : readers.val = 0 := by scalar_tac
      simp [zero, WP.spec_ok]
  · rename_i room
    simp [room, WP.spec_ok]

def PublicationServiceAt {Row Work Queue : Type} (leaves : Vec (Option Usize))
    (path : Usize) (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (view : Queue → List (queue.Ticketed Work)) (project : Work → GlobalJob) (pending : Queue) (ticket : U64)
    (out : Fallible delivery.Publication delivery.DeliveryError × Vec (Option Usize) × Vec Row ×
      Outstanding × Queue × U64) : Prop :=
  (out.2.2.1.val = rows.val ∨ out.2.2.1.val = rows.val ++ [row]) ∧
  (∀ error, out.1 = .Err error → out.2.1.val = leaves.val ∧ out.2.2.1.val = rows.val ∧
    out.2.2.2.1 = debt ∧ view out.2.2.2.2.1 = view pending ∧ out.2.2.2.2.2 = ticket) ∧
  ∀ published, out.1 = .Ok published →
    ∃ (before after : Option Usize) (record : delivery.Committed), leaves.val[path.val]? = some before ∧
      out.2.1.val = leaves.val.set path.val after ∧
      PublicationAt rows before readers row debt (.Ok record, out.2.2.1, after) ∧
      record.publication = published ∧ out.2.2.2.1 = record.updated ∧
      (view out.2.2.2.2.1).map (fun entry => project entry.work) =
        (view pending).map (fun entry => project entry.work) ++ publicationWake source.val published

/-- The leaf either appends its exact wake at the allocation frontier or
leaves both the physical queue and allocation frontier as they were. -/
def LeafAgendaAt {Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (source : Usize) (view : Queue → List (queue.Ticketed Work))
    (before : Queue) (ticket : U64) (result : Fallible delivery.Publication delivery.DeliveryError)
    (after : Queue) (next : U64) : Prop :=
  match result with
  | .Ok (.Appended _ readers) =>
    if 0 < readers.val then
      ∃ wake, construct.wake source 0#usize readers = .ok wake ∧
        view after = view before ++ [⟨ticket, wake⟩] ∧ next.val = ticket.val + 1
    else view after = view before ∧ next = ticket
  | _ => view after = view before ∧ next = ticket

/-- A sealed table refuses a publication before touching its retained
rows, leaf index, outstanding work, or agenda. -/
theorem publish_leaf_closed {Row Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64) :
    publication.publish_leaf construct queueLaw true leaves path rows readers row debt source pending ticket =
      .ok (.Err .Invalid, leaves, rows, debt, pending, ticket) := rfl

/-- The production publication step commits a row and schedules a wake
over exactly the readers present at the commit. Duplicate keys keep the
retained prefix and create no wake work. -/
theorem publish_leaf_service_spec {Row Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → GlobalJob) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view) (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64) :
    publication.publish_leaf construct queueLaw closed leaves path rows readers row debt source pending ticket ⦃ out =>
      PublicationServiceAt leaves path rows readers row debt source view project pending ticket out ∧
      LeafAgendaAt construct source view pending ticket out.1 out.2.2.2.2.1 out.2.2.2.2.2 ⦄ := by
  cases closed
  case true => simp [publish_leaf_closed, PublicationServiceAt, LeafAgendaAt, WP.spec_ok]
  unfold publication.publish_leaf
  simp only [Bool.false_eq_true, ite_false]
  step with blocks_publication_spec leaves.deref path readers debt.publications ticket as ⟨blocked, decision⟩
  cases blocked
  case true => simp [PublicationServiceAt, LeafAgendaAt, WP.spec_ok]
  simp only [Bool.false_eq_true, ite_false]
  have room (vacant : leaves.val[path.val]? = some none) (hasReaders : 0 < readers.val)
      (hasProducer : 0 < debt.publications.val) : ticket.val < U64.max := by
    have maximum : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; decide
    refine Nat.lt_of_le_of_ne (U64.max_eq ▸ U64.le_max ticket) ?_
    intro full
    have exhausted := UScalar.val_eq_imp ticket core.num.U64.MAX (full.trans maximum.symm)
    exact Bool.noConfusion (decision.mpr ⟨exhausted, hasReaders, hasProducer, by simpa [Vec.deref] using vacant⟩)

  by_cases inside : path.val < leaves.val.length
  case neg =>
    have outside : path ≥ leaves.len := by scalar_tac
    have reject : publication.commit_leaf leaves path rows readers row debt =
        .ok (.Err .Invalid, leaves, rows) := by
      simp [publication.commit_leaf, outside]
    simp [reject, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      PublicationServiceAt, LeafAgendaAt, WP.spec_ok]
  step with RuntimePublicationKey.commit_leaf_spec leaves path rows readers row debt inside as
    ⟨outcome, installed, retained, before, after, oldAt, written, committed⟩
  cases outcome with
  | Err error =>
    have rowsEq : retained.val = rows.val := committed.1
    have sameLeaf : after = before := committed.2.1
    have leavesEq : installed.val = leaves.val := by
      rw [written, sameLeaf, ← (List.getElem?_eq_some_iff.mp oldAt).2, List.set_getElem_self inside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      PublicationServiceAt, LeafAgendaAt, rowsEq, leavesEq, WP.spec_ok]
  | Ok record =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have shape := committed.2.2
    cases event : record.publication with
    | Duplicate =>
      rw [event] at shape
      have rowsEq : retained.val = rows.val := shape.2.2.1
      rw [WP.spec_ok]
      refine ⟨⟨Or.inl rowsEq, fun _ failed => (by cases failed), ?_⟩, ⟨rfl, rfl⟩⟩
      intro tag returned
      have duplicate : tag = .Duplicate := by cases returned; rfl
      subst tag
      exact ⟨before, after, record, oldAt, written, committed, event, rfl, by simp [publicationWake]⟩
    | Appended index limit =>
      rw [event] at shape
      have rowsEq : retained.val = rows.val ++ [row] := shape.2.2.2.2.1
      simp only
      split
      · rename_i nonempty
        have positive : 0 < limit.val := by scalar_tac
        step with with_result (constructs.wake source 0#usize limit) as ⟨wake, tag, actualWake⟩
        step with RuntimeQueue.schedule_spec queueLaw view law pending ticket wake as ⟨issued, queued, scheduled⟩
        cases issued with
        | none =>
          have vacant := shape.1 ▸ oldAt
          have limitAt : limit = readers := shape.2.2.1
          have hasProducer : 0 < debt.publications.val := by
            have paid := committed.1
            omega
          have kept := room vacant (limitAt ▸ positive) hasProducer
          have exhausted : U64.max < ticket.val + 1 := scheduled.1
          exact False.elim (by omega)
        | some next =>
          have append : view queued = view pending ++ [⟨ticket, wake⟩] := scheduled.2
          simp only [core.option.Option.ok_or, Std.bind_ok, WP.spec_ok]
          refine ⟨⟨Or.inr rowsEq, fun _ failed => (by cases failed), fun published available => ?_⟩, ?_⟩
          · have actual : record.publication = published := by cases available; exact event
            refine ⟨before, after, record, oldAt, written, committed, actual, rfl, ?_⟩
            simp [append, ← actual, event, publicationWake, positive, tag]
          · simpa [LeafAgendaAt, positive] using
              (show ∃ item, construct.wake source 0#usize limit = .ok item ∧
                view queued = view pending ++ [⟨ticket, item⟩] ∧ next.val = ticket.val + 1 from
                ⟨wake, actualWake, append, scheduled.1⟩)
      · rename_i noReaders
        have empty : ¬ 0 < limit.val := by scalar_tac
        rw [WP.spec_ok]
        refine ⟨⟨Or.inr rowsEq, fun _ failed => (by cases failed), fun published available => ?_⟩,
          by simp [LeafAgendaAt, empty]⟩
        have actual : record.publication = published := by cases available; exact event
        exact ⟨before, after, record, oldAt, written, committed, actual, rfl,
          by simp [← actual, event, publicationWake, empty]⟩

/-- A successful live publication preserves reader coverage and the
exact delivery count, including when its structural key was already retained. -/
theorem publish_leaf_healthy {Route Row Work Queue : Type} (construct : delivery.DeliveryWork Work)
    (project : Work → GlobalJob) (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view) (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Vec (Reader Route)) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64) (other : Nat)
    (healthy : Healthy (snapshot rows.val.length readers.val source.val
      ((view pending).map (fun entry => project entry.work))))
    (exactBefore : debt.deliveries.val = owed rows.val.length readers.val + other) :
    publication.publish_leaf construct queueLaw closed leaves path rows readers.len row debt source pending ticket ⦃ out =>
      ∀ published, out.1 = .Ok published →
        out.2.2.2.1.deliveries.val = owed out.2.2.1.val.length readers.val + other ∧
        Healthy (snapshot out.2.2.1.val.length readers.val source.val
          ((view out.2.2.2.2.1).map (fun entry => project entry.work))) ⦄ := by
  apply WP.spec_mono
    (publish_leaf_service_spec construct project constructs queueLaw view law closed leaves path rows readers.len row debt
      source pending ticket)
  rintro ⟨outcome, installed, retained, updated, queued, issued⟩ checked published produced
  obtain ⟨before, after, record, _, _, receipt, event, changed, scheduled⟩ := checked.1.2.2 published produced
  change updated = record.updated at changed
  change (view queued).map (fun entry => project entry.work) =
    (view pending).map (fun entry => project entry.work) ++ publicationWake source.val published at scheduled
  change record.publication = published at event
  change updated.deliveries.val = owed retained.val.length readers.val + other ∧
    Healthy (snapshot retained.val.length readers.val source.val ((view queued).map (fun entry => project entry.work)))
  rw [changed, scheduled]
  cases published with
  | Duplicate =>
    obtain ⟨sameDebt, sameRows, _⟩ := duplicate_debt rows retained before after readers.len row debt record receipt event
    simpa only [sameDebt, sameRows, publicationWake, List.append_nil] using And.intro exactBefore healthy
  | Appended index limit =>
    exact ⟨publication_debt source.val readers rows retained before after row debt _ record index limit
      receipt event healthy other exactBefore, published_healthy source.val readers rows retained before after
      row debt _ record index limit receipt event healthy⟩

/-- The concrete adapter observations left by successful live operations.
The receipts are the postconditions of extracted calls. Only the snapshot
and storage projection laws cross the native storage boundary. -/
structure NativeReaderRun {Route Row : Type} (source : Nat) (index : Usize)
    (readers : Nat → Vec (Reader Route)) (rows : Nat → Vec Row)
    (pending : Nat → List GlobalJob) (offered : Nat → Option GlobalJob) : Prop where
  fifo : Continues pending offered
  healthy : ∀ clock, Healthy (snapshot (rows clock).val.length (readers clock).val source (pending clock))
  row_append : ∀ clock, ∃ added, (rows (clock + 1)).val = (rows clock).val ++ added
  consume : ∀ clock, offered clock = some (some (source, .consume index.val)) →
    ∃ debt delivered, PayloadAt (readers clock) (rows clock).slice index debt
      (.Ok delivered, readers (clock + 1))
  frame : ∀ clock, offered clock ≠ some (some (source, .consume index.val)) →
    ∀ old, (readers clock).val[index.val]? = some old →
      ∃ after, (readers (clock + 1)).val[index.val]? = some after ∧ after.next = old.next ∧ after.route = old.route
  wake : ∀ clock next limit, offered clock = some (some (source, .wake next limit)) →
    ∃ low high : Usize, ∃ receipt tail,
      low.val = next ∧ high.val = limit ∧
      pending clock = some (source, .wake next limit) :: tail ∧
      WakeAt (readers clock) (rows clock).len low high (.Ok receipt, readers (clock + 1)) ∧
      pending (clock + 1) = tail ++ wakes source next limit receipt

variable {Route Row : Type} {source : Nat} {index : Usize}
variable {readers : Nat → Vec (Reader Route)} {rows : Nat → Vec Row}
variable {pending : Nat → List GlobalJob} {offered : Nat → Option GlobalJob}

private theorem cursor_receipt (run : NativeReaderRun source index readers rows pending offered)
    {clock : Nat} (consumes : offered clock = some (some (source, .consume index.val))) :
    ∃ debt receipt, ConsumeAt (readers clock) (rows clock).len index debt (.Ok receipt, readers (clock + 1)) := by
  obtain ⟨debt, delivered, actual⟩ := run.consume clock consumes
  exact ⟨debt, delivered.consumed, actual.1⟩

private theorem wake_arms {clock next limit : Nat} {receipt : delivery.Woken} {tail : List GlobalJob}
    {low high : Usize} (lo : low.val = next)
    (native : WakeAt (readers clock) (rows clock).len low high (.Ok receipt, readers (clock + 1)))
    (before : pending clock = some (source, .wake next limit) :: tail)
    (after : pending (clock + 1) = tail ++ wakes source next limit receipt)
    (healthy : Healthy (snapshot (rows clock).val.length (readers clock).val source (pending clock)))
    (cursor : Cursor)
    (located : (snapshot (rows clock).val.length (readers clock).val source (pending clock)).readers next = some cursor)
    (unread : cursor.next < (rows clock).val.length) :
    some (source, .consume next) ∈ pending (clock + 1) := by
  obtain ⟨_, _, ⟨old, stored, armed, _⟩, _⟩ := native
  rw [lo] at stored
  have exactView := snapshot_cursor (rows clock).val.length source (readers clock) (pending clock)
    next old stored
  have equal := Option.some.inj (exactView.symm.trans located)
  subst cursor
  have remaining : old.next.val < (rows clock).val.length := unread
  cases queued : old.queued
  · have fires : receipt.armed = true := by simpa [queued, remaining] using armed
    rw [after]
    exact List.mem_append.mpr (Or.inr (by simp [wakes, fires]))
  · have waiting := (healthy next (cursorView old) exactView).2.1 queued
    change some (source, .consume next) ∈ pending clock at waiting
    rw [before, List.mem_cons] at waiting
    rw [after]
    exact List.mem_append.mpr (Or.inl (waiting.resolve_left (by intro e; cases e)))

/-- A successful wake and consume on the native cursor suffice for the
pure reader-service obligations. Unrelated work never removes that reader. -/
theorem NativeReaderRun.toReaderTrace
    (run : NativeReaderRun source index readers rows pending offered) :
    ReaderTrace source index.val
      (fun clock => snapshot (rows clock).val.length (readers clock).val source (pending clock))
      pending offered := by
  refine ⟨run.fifo, run.healthy, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro clock
    obtain ⟨added, rowsEq⟩ := run.row_append clock
    change (rows clock).val.length ≤ (rows (clock + 1)).val.length
    rw [rowsEq, List.length_append]
    omega
  · intro clock old stored
    obtain ⟨raw, rawAt, rfl⟩ := raw_cursor _ _ _ _ _ _ stored
    by_cases consumes : offered clock = some (some (source, .consume index.val))
    · obtain ⟨debt, receipt, native⟩ := cursor_receipt run consumes
      obtain ⟨_, previous, atPrevious, _, _, _, advanced, _, changed⟩ := native
      have same := Option.some.inj (atPrevious.symm.trans rawAt)
      subst previous
      let next := { raw with next := receipt.position.next, queued := receipt.position.more }
      have nextAt : (readers (clock + 1)).val[index.val]? = some next := by
        rw [changed, List.getElem?_set_self (List.getElem?_eq_some_iff.mp rawAt).1]
      exact ⟨cursorView next, snapshot_cursor _ _ _ _ _ next nextAt, fun _ => advanced, fun never => (never consumes).elim⟩
    · obtain ⟨next, nextAt, same, _⟩ := run.frame clock consumes raw rawAt
      exact ⟨cursorView next, snapshot_cursor _ _ _ _ _ next nextAt, fun e => (consumes e).elim,
        fun _ => congrArg UScalar.val same⟩
  · intro clock next limit observed suffix
    obtain ⟨lo, hi, receipt, tail, low, high, _, native, after⟩ := run.wake clock next limit observed
    have later := native.2.2.2
    cases choice : receipt.successor with
    | none =>
      rw [choice, low, high] at later
      omega
    | some resumed =>
      rw [choice, low, high] at later
      rw [after]
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (by simp [choice, later.1]))))
  · intro clock limit old observed present unread
    obtain ⟨lo, hi, receipt, tail, low, high, before, native, after⟩ :=
      run.wake clock index.val limit observed
    exact wake_arms low native before after (run.healthy clock) old present unread

private theorem grow_row {source : Nat} {index : Usize}
    (run : NativeReaderRun source index readers rows pending offered) {clock delta slot : Nat}
    {payload : Row} (visible : (rows clock).val[slot]? = some payload) :
    (rows (clock + delta)).val[slot]? = some payload := by
  induction delta with
  | zero => exact visible
  | succ delta ih =>
    obtain ⟨added, exactRows⟩ := run.row_append (clock + delta)
    simp only [Nat.add_assoc] at exactRows
    rw [exactRows, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1]
    exact ih

private theorem preserves_route (run : NativeReaderRun source index readers rows pending offered)
    {clock delta : Nat} {initial : Reader Route} (registered : (readers clock).val[index.val]? = some initial) :
    ∃ current, (readers (clock + delta)).val[index.val]? = some current ∧ current.route = initial.route := by
  induction delta with
  | zero => exact ⟨initial, registered, rfl⟩
  | succ delta ih =>
    obtain ⟨previous, before, same⟩ := ih
    by_cases consumes : offered (clock + delta) = some (some (source, .consume index.val))
    · obtain ⟨_, receipt, native⟩ := cursor_receipt run consumes
      obtain ⟨_, actual, old, _, _, _, _, _, changed⟩ := native
      have equal := Option.some.inj (old.symm.trans before)
      subst actual
      let current := {previous with next := receipt.position.next, queued := receipt.position.more}
      refine ⟨current, ?_, same⟩
      change (readers ((clock + delta) + 1)).val[index.val]? = some current
      rw [changed, List.getElem?_set_self (List.getElem?_eq_some_iff.mp before).1]
    · obtain ⟨current, atNow, _, exactRoute⟩ := run.frame (clock + delta) consumes previous before
      exact ⟨current, atNow, exactRoute.trans same⟩

/-- Actual indexed consume selects exactly the retained row and the
registered route, after finite continued native service. -/
theorem NativeReaderRun.retained_payload_is_serviced
    (run : NativeReaderRun source index readers rows pending offered)
    {clock slot : Nat} {payload : Row} {initial : Reader Route}
    (registered : (readers clock).val[index.val]? = some initial)
    (visible : (rows clock).val[slot]? = some payload)
    (unread : initial.next.val ≤ slot) :
    ∃ (event : Nat) (delivered : delivery.Delivered Route Row), clock ≤ event ∧
      offered event = some (some (source, .consume index.val)) ∧
      delivered.consumed.position.row.val = slot ∧ delivered.row = payload ∧
      delivered.route = initial.route ∧
      ∃ debt, PayloadAt (readers event) (rows event).slice index debt (.Ok delivered, readers (event + 1)) := by
  have trace := run.toReaderTrace
  have atStart := snapshot_cursor (rows clock).val.length source (readers clock) (pending clock)
    index.val initial registered
  obtain ⟨event, prior, after, stored, exactSlot, consumes⟩ :=
    trace.retained_row_serviced atStart unread (List.getElem?_eq_some_iff.mp visible).1
  obtain ⟨debt, delivered, native⟩ := run.consume event consumes
  have readout := native
  obtain ⟨raw, payloadRead, routeRead, _⟩ := readout
  obtain ⟨_, old, atOld, _, _, rowEq, _, _, _⟩ := raw
  have decoded := snapshot_cursor (rows event).val.length source (readers event) (pending event)
    index.val old atOld
  have equal := Option.some.inj (decoded.symm.trans stored)
  subst prior
  have indexEq : delivered.consumed.position.row.val = slot := (congrArg UScalar.val rowEq).trans exactSlot
  have available := grow_row run (delta := event - clock) visible
  rw [Nat.add_sub_of_le after] at available
  change (rows event).val[delivered.consumed.position.row.val]? = some delivered.row at payloadRead
  rw [indexEq] at payloadRead
  have samePayload : delivered.row = payload := Option.some.inj (payloadRead.symm.trans available)
  obtain ⟨current, currentAt, originalRoute⟩ := preserves_route run (delta := event - clock) registered
  rw [Nat.add_sub_of_le after] at currentAt
  change (readers event).val[index.val]?.map delivery.Reader.route = some delivered.route at routeRead
  rw [currentAt] at routeRead
  have kept : delivered.route = initial.route := (Option.some.inj routeRead).symm.trans originalRoute
  exact ⟨event, delivered, after, consumes, indexEq, samePayload, kept, debt, native⟩

/-- Every position below a reader's final cursor has a matching native
consume since registration. The finite prefix suffices even when the
query stops immediately after the final boundary. -/
theorem payload_consumed_before_cursor
    {start final slot : Nat} {initial current : Reader Route} {payload : Row}
    (within : start ≤ final)
    (registered : (readers start).val[index.val]? = some initial) (initialCursor : initial.next.val = 0)
    (atEnd : (readers final).val[index.val]? = some current) (passed : slot < current.next.val)
    (stored : (rows final).val[slot]? = some payload)
    (effect : Nat → delivery.Delivered Route Row → Prop)
    (consume : ∀ tick, start ≤ tick → tick < final → offered tick = some (some (source, .consume index.val)) →
      ∃ debt delivered, PayloadAt (readers tick) (rows tick).slice index debt
        (.Ok delivered, readers (tick + 1)) ∧ effect tick delivered)
    (frame : ∀ tick, start ≤ tick → tick < final → offered tick ≠ some (some (source, .consume index.val)) →
      ∀ old, (readers tick).val[index.val]? = some old →
        ∃ next, (readers (tick + 1)).val[index.val]? = some next ∧ next.next = old.next ∧ next.route = old.route)
    (retains : ∀ tick, start ≤ tick → tick ≤ final → (rows tick).val <+: (rows final).val) :
    ∃ (event : Nat) (delivered : delivery.Delivered Route Row) (debt : Usize), start ≤ event ∧ event < final ∧
      offered event = some (some (source, .consume index.val)) ∧ delivered.route = initial.route ∧
      delivered.consumed.position.row.val = slot ∧ delivered.row = payload ∧
      PayloadAt (readers event) (rows event).slice index debt (.Ok delivered, readers (event + 1)) ∧ effect event delivered := by
  let ReadBy (endAt pos : Nat) :=
    ∃ (event : Nat) (delivered : delivery.Delivered Route Row) (debt : Usize), start ≤ event ∧ event < endAt ∧
      offered event = some (some (source, .consume index.val)) ∧ delivered.route = initial.route ∧
      delivered.consumed.position.row.val = pos ∧
      PayloadAt (readers event) (rows event).slice index debt (.Ok delivered, readers (event + 1)) ∧ effect event delivered
  have history (elapsed : Nat) : start + elapsed ≤ final →
      ∃ seen, (readers (start + elapsed)).val[index.val]? = some seen ∧
        seen.route = initial.route ∧ ∀ pos, pos < seen.next.val → ReadBy (start + elapsed) pos := by
    induction elapsed with
    | zero => exact fun _ => ⟨initial, registered, rfl, fun pos passed => (by omega)⟩
    | succ elapsed ih =>
      intro bounded
      have beforeFinal : start + elapsed < final := by omega
      have afterStart : start ≤ start + elapsed := by omega
      obtain ⟨old, oldAt, originalRoute, covered⟩ := ih (by omega)
      rw [Nat.add_succ]
      by_cases reads : offered (start + elapsed) = some (some (source, .consume index.val))
      · obtain ⟨debt, delivered, receipt, relayed⟩ := consume _ afterStart beforeFinal reads
        obtain ⟨_, atRead, readAt, _, _, rowIndex, moved, _, written⟩ := receipt.1
        have sameReader := Option.some.inj (readAt.symm.trans oldAt)
        subst atRead
        let after := { old with next := delivered.consumed.position.next, queued := delivered.consumed.position.more }
        have afterAt : (readers (start + elapsed + 1)).val[index.val]? = some after := by
          rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldAt).1]
        refine ⟨after, afterAt, originalRoute, fun pos reached => ?_⟩
        change pos < delivered.consumed.position.next.val at reached
        by_cases wasRead : pos < old.next.val
        · obtain ⟨tick, emitted, pay, since, earlier, offer, route, indexEq, consumed⟩ := covered pos wasRead
          exact ⟨tick, emitted, pay, since, by omega, offer, route, indexEq, consumed⟩
        · have samePosition : delivered.consumed.position.row.val = pos := by
            rw [rowIndex]
            omega
          have routeRead := receipt.2.2.1
          rw [oldAt] at routeRead
          have sameRoute : old.route = delivered.route := Option.some.inj routeRead
          exact ⟨start + elapsed, delivered, debt, afterStart, by omega, reads,
            sameRoute.symm.trans originalRoute, samePosition, receipt, relayed⟩
      · obtain ⟨after, afterAt, sameCursor, sameRoute⟩ := frame _ afterStart beforeFinal reads old oldAt
        refine ⟨after, afterAt, sameRoute.trans originalRoute, fun pos reached => ?_⟩
        rw [sameCursor] at reached
        obtain ⟨tick, emitted, debt, since, earlier, offer, route, indexEq, consumed⟩ := covered pos reached
        exact ⟨tick, emitted, debt, since, by omega, offer, route, indexEq, consumed⟩
  have elapsed := history (final - start) (by omega)
  rw [Nat.add_sub_of_le within] at elapsed
  obtain ⟨seen, seenAt, _, readBy⟩ := elapsed
  obtain rfl := Option.some.inj (seenAt.symm.trans atEnd)
  obtain ⟨event, delivered, debt, since, earlier, offer, route, indexEq, receipt, relayed⟩ := readBy slot passed
  have original : (rows event).val[slot]? = some delivered.row := by
    have found := receipt.2.1
    rw [indexEq] at found
    exact found
  obtain ⟨extra, extended⟩ := retains event since earlier.le
  have exactRow : (rows final).val[slot]? = some delivered.row := by
    rw [← extended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp original).1, original]
  exact ⟨event, delivered, debt, since, earlier, offer, route, indexEq,
    Option.some.inj (exactRow.symm.trans stored), receipt, relayed⟩

/-- A whole prefix has a common service horizon, even if the producer
publishes more rows during that interval. -/
theorem NativeReaderRun.retained_prefix_is_serviced
    (run : NativeReaderRun source index readers rows pending offered)
    {clock limit : Nat} {initial : Reader Route}
    (registered : (readers clock).val[index.val]? = some initial)
    (retained : limit ≤ (rows clock).val.length) :
    ∃ later current, clock ≤ later ∧
      (readers later).val[index.val]? = some current ∧ current.route = initial.route ∧
      limit ≤ current.next.val := by
  have starting := snapshot_cursor (rows clock).val.length source (readers clock) (pending clock)
    index.val initial registered
  obtain ⟨later, view, after, readView, drained⟩ := run.toReaderTrace.prefix_drains starting retained
  obtain ⟨current, readCurrent, decoded⟩ :=
    raw_cursor (rows later).val.length source (readers later) (pending later) index.val view readView
  obtain ⟨framed, sameReader, sameRoute⟩ := preserves_route run (delta := later - clock) registered
  rw [Nat.add_sub_of_le after] at sameReader
  have same : framed = current := Option.some.inj (sameReader.symm.trans readCurrent)
  subst framed
  rw [← decoded] at drained
  exact ⟨later, current, after, readCurrent, sameRoute, drained⟩

/-- A sealed producer's fixed prefix is eventually drained at its
registered cursor and remains drained through later scheduler work. -/
theorem NativeReaderRun.sealed_prefix_drains
    (run : NativeReaderRun source index readers rows pending offered)
    {clock : Nat} {initial : Reader Route}
    (registered : (readers clock).val[index.val]? = some initial)
    (sealed : ∀ later, clock ≤ later → (rows later).val.length = (rows clock).val.length) :
    ∃ horizon, clock ≤ horizon ∧ ∀ later, horizon ≤ later →
      ∃ current, (readers later).val[index.val]? = some current ∧ current.route = initial.route ∧
        current.next.val = (rows later).val.length := by
  obtain ⟨horizon, drained, after, read, _, consumed⟩ :=
    run.retained_prefix_is_serviced registered (Nat.le_refl (rows clock).val.length)
  refine ⟨horizon, after, fun later further => ?_⟩
  have exactRead := snapshot_cursor (rows horizon).val.length source (readers horizon)
    (pending horizon) index.val drained read
  obtain ⟨cursor, framed, didNotRewind⟩ :=
    run.toReaderTrace.retains_registered (budget := later - horizon) exactRead
  rw [Nat.add_sub_of_le further] at framed
  have bound := (run.healthy later _ _ framed).1
  obtain ⟨current, atLater, nextAt⟩ := raw_cursor (rows later).val.length source
    (readers later) (pending later) index.val cursor framed
  have since := after.trans further
  obtain ⟨kept, keptAt, routeAt⟩ := preserves_route run (delta := later - clock) registered
  rw [Nat.add_sub_of_le since] at keptAt
  have same : kept = current := Option.some.inj (keptAt.symm.trans atLater)
  rw [← nextAt] at didNotRewind bound
  exact ⟨current, atLater, same ▸ routeAt, Nat.le_antisymm bound
    ((sealed later since).le.trans (consumed.trans didNotRewind))⟩

/-- Once a sealed input has drained, no queued or subsequent consume can
submit more work through its installed reader. -/
theorem NativeReaderRun.sealed_reader_stops
    (run : NativeReaderRun source index readers rows pending offered)
    {clock : Nat} {initial : Reader Route}
    (registered : (readers clock).val[index.val]? = some initial)
    (sealed : ∀ later, clock ≤ later → (rows later).val.length = (rows clock).val.length) :
    ∃ horizon, clock ≤ horizon ∧ ∀ later, horizon ≤ later →
      (∃ current, (readers later).val[index.val]? = some current ∧ current.route = initial.route ∧
        current.next.val = (rows later).val.length) ∧
      some (source, .consume index.val) ∉ pending later ∧
      offered later ≠ some (some (source, .consume index.val)) := by
  obtain ⟨horizon, since, stable⟩ := run.sealed_prefix_drains registered sealed
  have noService (later : Nat) (past : horizon ≤ later) :
      offered later ≠ some (some (source, .consume index.val)) := by
    intro offeredRead
    obtain ⟨cursor, stored, _, drained⟩ := stable later past
    obtain ⟨_, _, ran⟩ := cursor_receipt run offeredRead
    obtain ⟨_, old, exactRead, _, unread, _⟩ := ran
    have same : old = cursor := Option.some.inj (exactRead.symm.trans stored)
    subst old
    exact (Nat.not_lt.mpr drained.ge) unread
  refine ⟨horizon, since, fun later past => ⟨stable later past, ?_, noService later past⟩⟩
  intro queued
  obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
  exact noService (later + offset) (by omega) (services_position run.fifo later offset atPosition)

/-- The installed inputs of a producer share one finite horizon after all
their sources have sealed. The reader identities stay fixed from installation. -/
theorem sealed_inputs_stop {Route Row : Type}
    (readers : Nat → Nat → Vec (Reader Route)) (rows : Nat → Nat → Vec Row)
    (pending : Nat → List GlobalJob) (offered : Nat → Option GlobalJob)
    (inputs : List (Nat × Usize)) (installed sealed : Nat) (afterInstall : installed ≤ sealed)
    (runs : ∀ source index, (source, index) ∈ inputs →
      NativeReaderRun source index (fun tick => readers tick source) (fun tick => rows tick source)
        pending offered)
    (registered : ∀ source index, (source, index) ∈ inputs →
      ∃ original, (readers installed source).val[index.val]? = some original)
    (fixed : ∀ source index, (source, index) ∈ inputs →
      ∀ tick, sealed ≤ tick → (rows tick source).val.length = (rows sealed source).val.length) :
    ∃ horizon, sealed ≤ horizon ∧ ∀ tick, horizon ≤ tick → ∀ source index, (source, index) ∈ inputs →
      (∃ current, (readers tick source).val[index.val]? = some current ∧
        current.next.val = (rows tick source).val.length) ∧
      some (source, .consume index.val) ∉ pending tick ∧
      offered tick ≠ some (some (source, .consume index.val)) := by
  have each (source : Nat) (index : Usize) (input : (source, index) ∈ inputs) :
      ∃ horizon, sealed ≤ horizon ∧ ∀ tick, horizon ≤ tick →
        (∃ current, (readers tick source).val[index.val]? = some current ∧
          current.next.val = (rows tick source).val.length) ∧
        some (source, .consume index.val) ∉ pending tick ∧
        offered tick ≠ some (some (source, .consume index.val)) := by
    have run := runs source index input
    obtain ⟨original, stored⟩ := registered source index input
    obtain ⟨retained, present, _⟩ := preserves_route run (delta := sealed - installed) stored
    rw [Nat.add_sub_of_le afterInstall] at present
    obtain ⟨horizon, afterSeal, quiet⟩ := run.sealed_reader_stops present (fixed source index input)
    refine ⟨horizon, afterSeal, fun tick later => ?_⟩
    obtain ⟨⟨current, exactRead, _, drained⟩, unqueued, unoffered⟩ := quiet tick later
    exact ⟨⟨current, exactRead, drained⟩, unqueued, unoffered⟩
  let settled (input : Nat × Usize) (tick : Nat) :=
    (∃ current, (readers tick input.1).val[input.2.val]? = some current ∧
      current.next.val = (rows tick input.1).val.length) ∧
      some (input.1, .consume input.2.val) ∉ pending tick ∧
      offered tick ≠ some (some (input.1, .consume input.2.val))
  have together (ports : List (Nat × Usize))
      (eventually : ∀ input ∈ ports, ∃ horizon, sealed ≤ horizon ∧
        ∀ tick, horizon ≤ tick → settled input tick) :
      ∃ horizon, sealed ≤ horizon ∧ ∀ tick, horizon ≤ tick →
        ∀ input ∈ ports, settled input tick := by
    induction ports with
    | nil => exact ⟨sealed, le_rfl, by simp⟩
    | cons first rest ih =>
      obtain ⟨left, leftBound, leftDone⟩ := eventually first List.mem_cons_self
      obtain ⟨right, _, rightDone⟩ := ih (fun input member => eventually input (List.mem_cons_of_mem _ member))
      refine ⟨max left right, leftBound.trans (Nat.le_max_left _ _), fun tick past input member => ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact leftDone tick ((Nat.le_max_left _ _).trans past)
      · exact rightDone tick ((Nat.le_max_right _ _).trans past) input later
  obtain ⟨horizon, afterSeal, quiet⟩ := together inputs (fun input member => each _ _ member)
  exact ⟨horizon, afterSeal, fun tick past source index member => quiet tick past (source, index) member⟩

end RwLogVerified.RuntimeDeliveryInvariant
