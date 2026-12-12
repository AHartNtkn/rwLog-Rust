import RwlogEngine.Pump
import RwLogVerified.NativePublication
import RwLogVerified.NativeCompletion
import RwLogVerified.NativeDirectory

open Aeneas Aeneas.Std Result alloc.vec
namespace RwLogVerified.NativeProducerDebt

open rwlog_engine
open _root_.rwlog_engine.rwlog_agenda
open _root_.rwlog_engine.rwlog_agenda.producer (Work)

noncomputable section

/-- Count tickets whose actual native owner is this physical producer slot. -/
def owned (slot : Usize) (work : StartupWork) : Bool :=
  @decide (Work.owner work = .ok (some slot)) (Classical.propDecidable _)

def ownedCount (slot : Usize) (pending : List StartupTicket) : Nat :=
  pending.countP (fun ticket => owned slot ticket.work)

def inService (slot : Usize) (running : Option StartupWork) : Nat :=
  match running with
  | none => 0
  | some work => (owned slot work).toNat

/-- An absent physical table has zero producer work. -/
def owedAt (tables : List engine.Table) (slot : Usize) : Nat :=
  ((tables[slot.val]?).map fun table => table.producer.outstanding.val).getD 0

/-- A pump first offers the head, then retires it. The offered owner's credit
stays in its physical table until retirement; all other credits are queued. -/
def Aligned (state : NativeEngine) (running : Option StartupWork := none) : Prop :=
  ∀ slot, owedAt state.tables.val slot = ownedCount slot state.pending + inService slot running

theorem Aligned.accounted {state : NativeEngine} {slot : Usize} {table : engine.Table}
    (aligned : Aligned state) (read : state.tables.val[slot.val]? = some table) :
    table.producer.outstanding.val =
      state.pending.countP (fun job =>
        @decide (Work.owner job.work = .ok (some slot)) (Classical.propDecidable _)) := by
  simpa only [owedAt, read, Option.map_some, Option.getD_some, ownedCount, owned, inService,
    Nat.add_zero] using aligned slot

private theorem owned_of_owner {work : StartupWork} {target : Usize}
    (owner : Work.owner work = .ok (some target)) (slot : Usize) :
    owned slot work = @decide (target = slot) (Classical.propDecidable _) := by
  simp [owned, owner]

private theorem owned_of_no_owner {work : StartupWork} (owner : Work.owner work = .ok none)
    (slot : Usize) : owned slot work = false := by
  simp [owned, owner]

private theorem count_cons (slot : Usize) (head : StartupTicket) (tail : List StartupTicket) :
    ownedCount slot (head :: tail) = ownedCount slot tail + (owned slot head.work).toNat := by
  simp only [ownedCount, List.countP_cons]
  cases owned slot head.work <;> rfl

private theorem count_snoc (slot : Usize) (pending : List StartupTicket) (new : StartupTicket) :
    ownedCount slot (pending ++ [new]) = ownedCount slot pending + (owned slot new.work).toNat := by
  simp only [ownedCount, List.countP_append, List.countP_cons, List.countP_nil]
  cases owned slot new.work <;> rfl

private theorem read_owed {tables : List engine.Table} {slot : Usize} {table : engine.Table}
    (read : tables[slot.val]? = some table) :
    owedAt tables slot = table.producer.outstanding.val := by
  simp [owedAt, read]

private theorem set_owed {tables : List engine.Table} {slot : Usize} {old : engine.Table}
    (read : tables[slot.val]? = some old) (table : engine.Table) :
    owedAt (tables.set slot.val table) slot = table.producer.outstanding.val :=
  read_owed (List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1)

private theorem set_owed_other (tables : List engine.Table) {slot other : Usize}
    (distinct : slot ≠ other) (table : engine.Table) :
    owedAt (tables.set slot.val table) other = owedAt tables other := by
  unfold owedAt
  rw [List.getElem?_set_ne (fun same => distinct (UScalar.eq_of_val_eq same))]

/-- The native initialization charges precisely the initial Activate ticket;
its optional BuildCompletion has no owner. -/
theorem opened_aligned {state : NativeEngine} (opened : OpenStartup state) : Aligned state := by
  obtain ⟨table, tables, initialized⟩ := opened.table
  have agenda := opened.agenda
  change state.pending =
      [⟨0#u64, .Activate 0#usize⟩] ++
        (if state.completion.isSome then [⟨1#u64, .BuildCompletion⟩] else []) at agenda
  intro slot
  by_cases root : slot = 0#usize
  · subst slot
    rw [agenda, read_owed (by rw [tables]; rfl), initialized.producer]
    cases state.completion <;> simp [ownedCount, owned, Work.owner, inService]
  · have nonzero : slot.val ≠ 0 := fun zero => root (UScalar.eq_of_val_eq zero)
    have vacant : state.tables.val[slot.val]? = none := by
      rw [tables, List.getElem?_eq_none_iff]
      simpa using (Nat.one_le_iff_ne_zero.mpr nonzero)
    have noOwnership : (0#usize : Usize) ≠ slot := fun same => root same.symm
    rw [agenda]
    cases state.completion <;> simp [ownedCount, owned, Work.owner, inService, owedAt, vacant, noOwnership]

/-- A vacant startup has neither physical work debt nor queued credit. -/
theorem vacant_aligned {state : NativeEngine} {error : engine.EngineError}
    (vacant : VacantStartup state error) : Aligned state := by
  intro slot
  simp [owedAt, vacant.tables, ownedCount, vacant.agenda, inService]

/-- Offer consumes the head ticket and transfers precisely its credit from
the concrete FIFO into the native service argument. -/
theorem offer_aligned {before : NativeEngine} {head : StartupTicket} {tail : List StartupTicket}
    (atHead : ActiveHead before head tail) (cursor : U64) (aligned : Aligned before) :
    Aligned { before with pending := tail, first_ticket := cursor } (some head.work) := by
  intro slot
  have exactDebt := aligned slot
  rw [atHead.queue, count_cons] at exactDebt
  simpa only [inService, Nat.add_zero] using exactDebt

private theorem append_owned {state next : NativeEngine} {running : Option StartupWork}
    {target : Usize} {table : engine.Table} {owed : Usize} {work : StartupWork}
    (aligned : Aligned state running)
    (read : state.tables.val[target.val]? = some table)
    (owner : Work.owner work = .ok (some target))
    (added : table.producer.outstanding.checked_add 1#usize = some owed)
    (tables : next.tables.val = state.tables.val.set target.val
      { table with producer := { table.producer with outstanding := owed } })
    (queued : next.pending = state.pending ++ [⟨state.next_ticket, work⟩]) :
    Aligned next running := by
  have increased := Usize.checked_add_bv_spec table.producer.outstanding 1#usize
  rw [added] at increased
  have inc : owed.val = table.producer.outstanding.val + 1 := by scalar_tac
  intro slot
  rw [tables, queued, count_snoc, owned_of_owner owner]
  by_cases same : target = slot
  · subst slot
    rw [set_owed read]
    have before := aligned target
    rw [read_owed read] at before
    have yes : (@decide (target = target) (Classical.propDecidable _)) = true := by simp
    rw [yes]
    change owed.val = ownedCount target state.pending + 1 + inService target running
    omega
  · rw [set_owed_other _ same]
    have no : (@decide (target = slot) (Classical.propDecidable _)) = false := by simp [same]
    simpa only [no, Bool.toNat_false, Nat.add_zero] using aligned slot

/-- Native push performs one matching local charge for the exact appended
owned ticket, including a resumed publication cursor. -/
theorem owned_push_aligned {state next : NativeEngine} {running : Option StartupWork}
    {target : Usize} {work : StartupWork}
    (aligned : Aligned state running) (owner : Work.owner work = .ok (some target))
    (called : engine.Engine.push nativeStorage state work = .ok (.Ok (), next)) :
    Aligned next running := by
  obtain ⟨table, owed, read, _, added, tables, queued, _, _, _⟩ :=
    NativePublication.owned_push_queued owner called
  exact append_owned aligned read owner added tables queued

/-- Starting native publication adds exactly its first ticket and a matching
local producer credit, even when an earlier work item is in service. -/
theorem start_publication_aligned {state next : NativeEngine} {running : Option StartupWork}
    {target : Usize} {table : engine.Table} {row : rwlog_native_answers.Answer}
    (aligned : Aligned state running) (read : state.tables.val[target.val]? = some table)
    (called : engine.Engine.start_publication nativeStorage state target row = .ok (.Ok (), next)) :
    Aligned next running := by
  obtain ⟨owed, added, _, tables, queued, _, _, _, _⟩ := NativePublication.start_publication_queued read called
  exact append_owned aligned read rfl added tables queued

/-- The exact native retirement equation discharges the offered item's single
local credit at the physical table written by service. -/
theorem retire_aligned {state : NativeEngine} {target remaining : Usize}
    {table : engine.Table} {work : StartupWork}
    (aligned : Aligned state (some work))
    (read : state.tables.val[target.val]? = some table)
    (owner : Work.owner work = .ok (some target))
    (retired : table.producer.outstanding.checked_sub 1#usize = some remaining) :
    Aligned { state with
      tables := state.tables.set target { table with producer := { table.producer with outstanding := remaining } } } := by
  have decreased := Usize.checked_sub_bv_spec table.producer.outstanding 1#usize
  rw [retired] at decreased
  have dec : remaining.val + 1 = table.producer.outstanding.val := by scalar_tac
  intro slot
  change owedAt (state.tables.set target
    { table with producer := { table.producer with outstanding := remaining } }).val slot =
    ownedCount slot state.pending + inService slot none
  rw [Vec.set_val_eq]
  by_cases same : target = slot
  · subst slot
    rw [set_owed read]
    have prior : table.producer.outstanding.val = ownedCount target state.pending + 1 := by
      simpa [owedAt, read, inService, owned, owner] using aligned target
    change remaining.val = ownedCount target state.pending + 0
    omega
  · rw [set_owed_other _ same]
    simpa [inService, owned, owner, same] using aligned slot

/-- Service without an owner holds no credit after dispatch. -/
theorem release_unowned {state : NativeEngine} {work : StartupWork}
    (aligned : Aligned state (some work)) (owner : Work.owner work = .ok none) : Aligned state := by
  intro slot
  simpa only [inService, owned_of_no_owner owner, Bool.toNat_false] using aligned slot

private abbrev fifo :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

private abbrev deliveryWriter : _root_.rwlog_engine.rwlog_agenda.delivery.DeliveryWork StartupWork :=
  _root_.rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork _ _ _ _

private theorem schedule_ready {before after : List StartupTicket} {work : StartupWork}
    {ticket next : U64} (scheduled : _root_.rwlog_engine.rwlog_agenda.queue.schedule fifo before ticket work = .ok (some next, after)) :
    after = before ++ [⟨ticket, work⟩] := by
  unfold _root_.rwlog_engine.rwlog_agenda.queue.schedule at scheduled
  simp only [lift, Std.bind_ok] at scheduled
  cases more : ticket.checked_add 1#u64 with
  | none => simp [more] at scheduled
  | some fresh =>
    simp [more, alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back] at scheduled
    exact scheduled.2.symm

private theorem seal_notice {closed : Bool} {debt readers source : Usize}
    {before after : List StartupTicket} {ticket cursor : U64}
    (idle : debt = 0#usize)
    (sealed : _root_.rwlog_engine.rwlog_agenda.delivery.seal_active deliveryWriter fifo closed debt readers source before ticket =
      .ok (.Ok (), true, after, cursor)) :
    after = before ∨ after = before ++ [⟨ticket, .CloseReaders source 0#usize readers⟩] := by
  unfold _root_.rwlog_engine.rwlog_agenda.delivery.seal_active at sealed
  simp only [idle, bne_self_eq_false, Bool.false_eq_true, ite_false] at sealed
  cases closed
  case true =>
    simp only [ite_true] at sealed
    cases Result.ok_injective sealed
    exact Or.inl rfl
  simp only [Bool.false_eq_true, ite_false] at sealed
  by_cases empty : readers != 0#usize
  · simp only [ite_eq_left empty] at sealed
    obtain ⟨work, generated, rest⟩ := returnedBind sealed
    have actual : work = .CloseReaders source 0#usize readers := (Result.ok_injective generated).symm
    subst work
    obtain ⟨⟨next, pending⟩, scheduled, finish⟩ := returnedBind rest
    cases next with
    | none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish
    | some next =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at finish
      exact Or.inr (finish.1 ▸ schedule_ready scheduled)
  · simp only [ite_eq_right empty] at sealed
    cases Result.ok_injective sealed
    exact Or.inl rfl

/-- The physical seal may append a CloseReaders notice. That notice carries
no producer credit and leaves every exact owner count unchanged. -/
theorem seal_owned_count {before after : NativeEngine} {source : Usize} {table : engine.Table}
    (sealed : SealAt before after source table) (slot : Usize) :
    ownedCount slot after.pending = ownedCount slot before.pending := by
  obtain ⟨pending, cursor, didSeal, rfl⟩ := sealed.write
  change ownedCount slot pending = ownedCount slot before.pending
  rcases seal_notice sealed.idle didSeal with same | appended
  · rw [same]
  · rw [appended, count_snoc, owned_of_no_owner (work := .CloseReaders source 0#usize table.readers.len) rfl]
    rfl

/-- At a native seal input precisely the recorded producer debt accounts for
the queued owners in the resulting agenda. This is the queue equation used
by the finite publication settlement theorem. -/
theorem seal_accounted {before after : NativeEngine} {root : Usize} {table : engine.Table}
    (aligned : Aligned before) (sealed : SealAt before after root table) :
    table.producer.outstanding.val =
      after.pending.countP (fun job =>
        @decide (Work.owner job.work = .ok (some root)) (Classical.propDecidable _)) :=
  (aligned.accounted sealed.occupied).trans (seal_owned_count sealed root).symm

theorem seal_aligned {before after : NativeEngine} {root : Usize} {table : engine.Table}
    {running : Option StartupWork} (aligned : Aligned before running)
    (sealed : SealAt before after root table) : Aligned after running := by
  intro slot
  rw [seal_owned_count sealed slot]
  obtain ⟨pending, cursor, _, changed⟩ := sealed.write
  rw [changed]
  change owedAt (before.tables.set root
      { table with producer := { table.producer with closed := true } }).val slot =
    ownedCount slot before.pending + inService slot running
  rw [Vec.set_val_eq]
  by_cases here : root = slot
  · subst slot
    rw [set_owed sealed.occupied]
    simpa only [read_owed sealed.occupied] using aligned root
  · rw [set_owed_other _ here]
    exact aligned slot

/-- A native idle seal cannot leave any pending publication for the same
physical producer, even when other tables retain queued work. -/
theorem seal_no_publication {before after : NativeEngine} {root : Usize} {table : engine.Table}
    (aligned : Aligned before) (sealed : SealAt before after root table)
    (ticket : U64) (task : _root_.rwlog_engine.rwlog_agenda.publication.RowPublication rwlog_native_answers.Answer) :
    (⟨ticket, .Publish root task⟩ : StartupTicket) ∉ after.pending := by
  intro present
  have accounted := seal_accounted aligned sealed
  rw [sealed.idle] at accounted
  have zero : ownedCount root after.pending = 0 := accounted.symm
  have absent := List.countP_eq_zero.mp zero _ present
  exact absent (owned_of_owner (work := .Publish root task) rfl root |>.trans (by simp))

/-- The native registry writes exactly one newly charged table on a fresh
demand. A reused or refused demand leaves local credits unchanged. -/
theorem demand_aligned {state next : NativeEngine} {running : Option StartupWork}
    {demand : NativeDemand} {out : NativeDirectory.Outcome}
    (aligned : Aligned state running)
    (registered : NativeDirectory.DemandAt demand state.tables state.table_ids
      state.outstanding.activations state.pending state.next_ticket out)
    (tables : next.tables = out.2.1) (pending : next.pending = out.2.2.2.2.1) :
    Aligned next running := by
  intro slot
  rw [tables, pending]
  cases registered with
  | known | refused => exact aligned slot
  | fresh after table owed issued absent debt ticketed initialized added =>
    change owedAt after.val slot =
      ownedCount slot (state.pending ++ [⟨state.next_ticket, .Activate state.tables.len⟩]) + inService slot running
    have size : state.tables.len.val = state.tables.val.length := Vec.len_val _
    rw [added, count_snoc, owned_of_owner (work := .Activate state.tables.len) rfl]
    by_cases fresh : state.tables.len = slot
    · subst slot
      have priorRead : state.tables.val[state.tables.len.val]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      have trueBit : (@decide (state.tables.len = state.tables.len) (Classical.propDecidable _)) = true := by simp
      have selected : (state.tables.val ++ [table])[state.tables.len.val]? = some table := by
        rw [List.getElem?_append_right (by omega), size, Nat.sub_self]
        rfl
      rw [read_owed selected, initialized.producer, trueBit]
      have prior := aligned state.tables.len
      change owedAt state.tables.val state.tables.len =
        ownedCount state.tables.len state.pending + inService state.tables.len running at prior
      simp only [owedAt, priorRead, Option.map_none, Option.getD_none] at prior
      change 1 = ownedCount state.tables.len state.pending + 1 + inService state.tables.len running
      omega
    · have falseBit : (@decide (state.tables.len = slot) (Classical.propDecidable _)) = false := by simp [fresh]
      have sameRead : (state.tables.val ++ [table])[slot.val]? = state.tables.val[slot.val]? := by
        by_cases inside : slot.val < state.tables.val.length
        · exact List.getElem?_append_left inside
        · have later : state.tables.val.length < slot.val := by
            have different : state.tables.len.val ≠ slot.val := fun eq => fresh (UScalar.eq_of_val_eq eq)
            omega
          have outside : state.tables.val.length ≤ slot.val := by omega
          have afterEnd : (state.tables.val ++ [table]).length ≤ slot.val := by simp; omega
          rw [List.getElem?_eq_none_iff.mpr afterEnd, List.getElem?_eq_none_iff.mpr outside]
      change owedAt (state.tables.val ++ [table]) slot =
        ownedCount slot state.pending +
          (@decide (state.tables.len = slot) (Classical.propDecidable _)).toNat + inService slot running
      unfold owedAt
      rw [sameRead, falseBit]
      simpa only [owedAt, Bool.toNat_false, Nat.add_zero] using aligned slot

private theorem schedule_exact {before after : List StartupTicket} {ticket : U64}
    {next : Option U64} {work : StartupWork}
    (returned : _root_.rwlog_engine.rwlog_agenda.queue.schedule fifo before ticket work = .ok (next, after)) :
    after = before ∨ after = before ++ [⟨ticket, work⟩] := by
  unfold _root_.rwlog_engine.rwlog_agenda.queue.schedule at returned
  simp only [lift, Std.bind_ok] at returned
  cases issued : ticket.checked_add 1#u64 with
  | none =>
    simp [issued] at returned
    exact .inl returned.2.symm
  | some next =>
    simp [issued, alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back] at returned
    exact .inr returned.2.symm

private theorem leaf_wakes {Row : Type} {closed : Bool}
    {leaves nextLeaves : Vec (Option Usize)} {path readers target : Usize} {rows nextRows : Vec Row}
    {row : Row} {outstanding nextOutstanding : Outstanding} {queued nextQueue : List StartupTicket}
    {ticket next : U64} {event : core.result.Result _root_.rwlog_engine.rwlog_agenda.delivery.Publication _root_.rwlog_engine.rwlog_agenda.delivery.DeliveryError}
    (returned : _root_.rwlog_engine.rwlog_agenda.publication.publish_leaf deliveryWriter fifo closed leaves path rows readers row outstanding target
      queued ticket = .ok (event, nextLeaves, nextRows, nextOutstanding, nextQueue, next)) :
    nextQueue = queued ∨ ∃ count, nextQueue = queued ++ [⟨ticket, .Wake target 0#usize count⟩] := by
  unfold _root_.rwlog_engine.rwlog_agenda.publication.publish_leaf at returned
  cases closed
  case true =>
    simp only [↓reduceIte] at returned
    cases Result.ok_injective returned
    exact .inl rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at returned
  obtain ⟨blocked, _, rest⟩ := returnedBind returned
  cases blocked
  case true =>
    simp only [↓reduceIte] at rest
    cases Result.ok_injective rest
    exact .inl rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨⟨status, leaves', rows'⟩, _, rest⟩ := returnedBind rest
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    exact .inl rest.2.2.2.2.1.symm
  | Ok record =>
    change Std.bind
      (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok record : core.result.Result _ _root_.rwlog_engine.rwlog_agenda.delivery.DeliveryError))
      _ = _ at rest
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
    cases event : record.publication with
    | Duplicate =>
      simp [event] at rest
      exact .inl rest.2.2.2.2.1.symm
    | Appended offset limit =>
      simp only [event] at rest
      by_cases hasReaders : limit > 0#usize
      · simp only [ite_eq_left hasReaders] at rest
        obtain ⟨wake, generated, rest⟩ := returnedBind rest
        have actual : wake = .Wake target 0#usize limit := (Result.ok_injective generated).symm
        subst wake
        obtain ⟨⟨allocated, pending⟩, scheduled, remaining⟩ := returnedBind rest
        have onlyWake : pending = queued ∨
            ∃ count : Usize, pending = queued ++ [⟨ticket, .Wake target 0#usize count⟩] :=
          (schedule_exact scheduled).imp_right fun added => ⟨limit, added⟩
        cases allocated <;>
          simp [core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at remaining <;>
          rw [← remaining.2.2.2.2.1] <;> exact onlyWake
      · simp [hasReaders] at rest
        exact .inl rest.2.2.2.2.1.symm

private theorem set_opt_present {A : Type} (values : List A) (index : Nat) (value : A) :
    values.set_opt index (some value) = values.set index value := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

private theorem neutral_replace {before after : NativeEngine} {running : Option StartupWork}
    {target : Usize} {table updated : engine.Table}
    (aligned : Aligned before running)
    (read : before.tables.val[target.val]? = some table)
    (replace : after.tables.val = before.tables.val.set target.val updated)
    (producer : updated.producer.outstanding = table.producer.outstanding)
    (agenda : ∀ slot, ownedCount slot after.pending = ownedCount slot before.pending) :
    Aligned after running := by
  intro slot
  rw [replace, agenda]
  by_cases same : target = slot
  · subst slot
    rw [set_owed read, producer]
    simpa only [read_owed read] using aligned target
  · rw [set_owed_other _ same]
    exact aligned slot

/-- Leaf publication can append exactly one native Wake. That work has no
local owner, and the table write leaves its producer credit unchanged. -/
theorem commit_publication_wakes {before after : NativeEngine} {target path : Usize}
    {row : rwlog_native_answers.Answer} {table : engine.Table}
    {outcome : core.result.Result _root_.rwlog_engine.rwlog_agenda.delivery.Publication engine.EngineError}
    (read : before.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage before target path row =
      .ok (outcome, after)) :
    (∃ rows index, after.tables.val = before.tables.val.set target.val { table with rows, index }) ∧
      (after.pending = before.pending ∨
        ∃ count, after.pending = before.pending ++ [⟨before.next_ticket, .Wake target 0#usize count⟩]) := by
  unfold engine.Engine.commit_publication_leaf at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  simp only [read] at rest
  obtain ⟨⟨event, idx, rows, _, queued, _⟩, committed, rest⟩ := returnedBind rest
  unfold _root_.rwlog_engine.rwlog_agenda.publication.RowIndex.publish at committed
  obtain ⟨⟨raw, leaves, rows', _, _, _⟩, written, restIndex⟩ := returnedBind committed
  have agenda := leaf_wakes written
  cases Result.ok_injective restIndex
  obtain ⟨_, _, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  let index := { table.index with leaves }
  refine ⟨⟨rows, index, ?_⟩, agenda⟩
  change (before.tables.slice.set_opt target (some { table with rows, index })).val = _
  rw [Slice.set_opt_val_eq, set_opt_present]
  rfl

/-- The actual advance changes only the target table's index. -/
theorem advance_key_aligned {before after : NativeEngine} {running : Option StartupWork}
    {target path : Usize} {phase : _root_.rwlog_engine.rwlog_agenda.publication.PublishPhase} {row : rwlog_native_answers.Answer}
    {table : engine.Table} {result : core.result.Result (Option (Usize × _root_.rwlog_engine.rwlog_agenda.publication.PublishPhase)) engine.EngineError}
    (aligned : Aligned before running) (read : before.tables.val[target.val]? = some table)
    (called : engine.Engine.advance_publication_key nativeStorage before target path phase row = .ok (result, after)) :
    Aligned after running ∧ ∃ index, after.tables.val[target.val]? = some { table with index } := by
  unfold engine.Engine.advance_publication_key at called
  simp only [Vec.deref_mut, lift, Std.bind_ok] at called
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind called
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  simp only [read] at rest
  obtain ⟨_, _, rest⟩ := returnedBind rest
  obtain ⟨⟨_, index⟩, _, rest⟩ := returnedBind rest
  obtain ⟨_, _, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  have written : (before.tables.slice.set_opt target (some { table with index })).val =
      before.tables.val.set target.val { table with index } := by
    rw [Slice.set_opt_val_eq, set_opt_present]
    rfl
  refine ⟨neutral_replace aligned read written rfl (fun _ => rfl), index, ?_⟩
  change (before.tables.slice.set_opt target (some { table with index })).val[target.val]? = _
  rw [written, List.getElem?_set_self]
  exact (List.getElem?_eq_some_iff.mp read).1

theorem commit_aligned {before after : NativeEngine} {running : Option StartupWork}
    {target path : Usize} {row : rwlog_native_answers.Answer} {table : engine.Table}
    {outcome : core.result.Result _root_.rwlog_engine.rwlog_agenda.delivery.Publication engine.EngineError}
    (aligned : Aligned before running) (read : before.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage before target path row =
      .ok (outcome, after)) : Aligned after running := by
  obtain ⟨⟨rows, index, written⟩, agenda⟩ := commit_publication_wakes read returned
  apply neutral_replace aligned read written rfl
  intro slot
  rcases agenda with same | ⟨count, wake⟩
  · rw [same]
  · rw [wake, count_snoc, owned_of_no_owner (work := .Wake target 0#usize count) rfl]
    rfl

/-- Successful native Publish dispatch preserves exact ownership of the
offered ticket and each real queued continuation. -/
theorem publish_aligned {before after : NativeEngine} {running : Option StartupWork}
    {target : Usize} {task : _root_.rwlog_engine.rwlog_agenda.publication.RowPublication rwlog_native_answers.Answer} {effect : engine.StepEffect}
    {table : engine.Table}
    (aligned : Aligned before running) (read : before.tables.val[target.val]? = some table)
    (published : engine.Engine.publish nativeStorage before target task = .ok (.Ok effect, after)) :
    Aligned after running := by
  obtain ⟨middle, key, advanced, later⟩ := NativePublication.publish_returned published
  obtain ⟨middleAligned, index, selected⟩ := advance_key_aligned aligned read advanced
  cases key with
  | none =>
    obtain ⟨_, committed, _⟩ := later
    exact commit_aligned middleAligned selected committed
  | some cursor =>
    obtain ⟨path, phase⟩ := cursor
    exact owned_push_aligned middleAligned rfl later.2

/-- Successful and refused constructor outcomes both begin with the exact
physical producer accounting invariant. -/
theorem startup_aligned {state : NativeEngine} {plan : rwlog_native_graph.plan.Plan} {sorts : NativeSorts}
    (started : StartupAt plan sorts state) : Aligned state := by
  have outcome := started.outcome
  by_cases valid : plan.root < Vec.len plan.nodes
  · simp only [ite_eq_left valid] at outcome
    by_cases capacity : StartupRoom = true
    · simp only [ite_eq_left capacity] at outcome
      exact opened_aligned outcome
    · simp only [ite_eq_right capacity] at outcome
      exact vacant_aligned outcome
  · simp only [ite_eq_right valid] at outcome
    exact vacant_aligned outcome

/-- Alignment at the end of a healthy native trace gives the same seal
equation, since the actual seal leaves the selected table's debt intact. -/
theorem seal_accounted_after {before after : NativeEngine} {root : Usize} {table : engine.Table}
    (aligned : Aligned after) (sealed : SealAt before after root table) :
    table.producer.outstanding.val =
      after.pending.countP (fun job =>
        @decide (Work.owner job.work = .ok (some root)) (Classical.propDecidable _)) := by
  obtain ⟨_, _, _, written⟩ := sealed.write
  let sealedTable := { table with producer := { table.producer with closed := true } }
  have selected : after.tables.val[root.val]? = some sealedTable := by
    rw [written]
    change (before.tables.set root sealedTable).val[root.val]? = _
    rw [Vec.set_val_eq]
    exact List.getElem?_set_self (l := before.tables.val) (List.getElem?_eq_some_iff.mp sealed.occupied).1
  exact aligned.accounted (table := sealedTable) selected

private theorem schedule_unowned {before after : List StartupTicket} {ticket : U64}
    {next : Option U64} {work : StartupWork}
    (unowned : Work.owner work = .ok none)
    (returned : _root_.rwlog_engine.rwlog_agenda.queue.schedule fifo before ticket work = .ok (next, after))
    (slot : Usize) : ownedCount slot after = ownedCount slot before := by
  rcases schedule_exact returned with same | added
  · rw [same]
  · rw [added, count_snoc, owned_of_no_owner unowned]
    rfl

private theorem scanner_counts {Route : Type}
    {readers nextReaders : Vec (_root_.rwlog_engine.rwlog_agenda.delivery.Reader Route)}
    {rows source next limit : Usize} {prior after : List StartupTicket} {ticket allocated : U64}
    {result : core.result.Result _root_.rwlog_engine.rwlog_agenda.delivery.Woken
      _root_.rwlog_engine.rwlog_agenda.delivery.DeliveryError}
    (returned : _root_.rwlog_engine.rwlog_agenda.delivery.service_wake deliveryWriter fifo
      readers rows source next limit prior ticket = .ok (result, nextReaders, after, allocated))
    (slot : Usize) : ownedCount slot after = ownedCount slot prior := by
  unfold _root_.rwlog_engine.rwlog_agenda.delivery.service_wake at returned
  obtain ⟨⟨status, updated⟩, _, rest⟩ := returnedBind returned
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    rw [← rest.2.2.1]
  | Ok woken =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases armed : woken.armed
    case' false =>
      simp [armed] at rest
      cases successorAt : woken.successor
      case' none => simp [successorAt] at rest; rw [← rest.2.2.1]
      case' some successor =>
        simp only [successorAt] at rest
        obtain ⟨wake, generated, rest⟩ := returnedBind rest
        have actual : wake = .Wake source successor limit := (Result.ok_injective generated).symm
        subst wake
        obtain ⟨⟨nextTicket, queued⟩, posted, rest⟩ := returnedBind rest
        have kept := schedule_unowned (work := .Wake source successor limit) rfl posted slot
        cases nextTicket <;>
          simp [core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest <;> rw [← rest.2.2.1] <;> exact kept
    case' true =>
      simp [armed] at rest
      obtain ⟨consume, generated, rest⟩ := returnedBind rest
      have actual : consume = .Consume source next := (Result.ok_injective generated).symm
      subst consume
      obtain ⟨⟨nextTicket, queued⟩, posted, rest⟩ := returnedBind rest
      have kept := schedule_unowned (work := .Consume source next) rfl posted slot
      cases nextTicket with
      | none =>
        simp [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        rw [← rest.2.2.1]
        exact kept
      | some nextTicket =>
        simp [core.option.Option.ok_or] at rest
        cases successorAt : woken.successor
        case' none => simp [successorAt] at rest; rw [← rest.2.2.1]; exact kept
        case' some successor =>
          simp only [successorAt] at rest
          obtain ⟨wake, generated, rest⟩ := returnedBind rest
          have actual : wake = .Wake source successor limit := (Result.ok_injective generated).symm
          subst wake
          obtain ⟨⟨finalTicket, finalQueue⟩, posted, rest⟩ := returnedBind rest
          have extended := (schedule_unowned (work := .Wake source successor limit) rfl posted slot).trans kept
          cases finalTicket <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest <;> rw [← rest.2.2.1] <;> exact extended

/-- A successful native Wake alters reader slots and schedules only Consume
and Wake tickets. Neither successor charges any producer. -/
theorem wake_aligned {before after : NativeEngine} {source next limit : Usize}
    {result : engine.StepEffect} {running : Option StartupWork}
    (aligned : Aligned before running)
    (returned : engine.Engine.wake nativeStorage before source next limit = .ok (.Ok result, after)) :
    Aligned after running := by
  unfold engine.Engine.wake at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, put⟩, borrowed, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[source.val]?, before.tables.slice.set_opt source) = _ at borrowed
  cases Result.ok_injective borrowed
  cases found : before.tables.val[source.val]? with
  | none => simp [found] at rest
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨status, readers, queued, ticket⟩, called, rest⟩ := returnedBind rest
    have kept slot := scanner_counts called slot
    cases status with
    | Err error =>
      cases error <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          engine.EngineError.Insts.CoreConvertFromDeliveryError.from] at rest
    | Ok woken =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨_, rfl⟩ := rest
      have update : (before.tables.slice.set_opt source (some { table with readers })).val =
          before.tables.val.set source.val { table with readers } := by
        rw [Slice.set_opt_val_eq, set_opt_present]
        rfl
      exact neutral_replace aligned found update rfl kept

end
end RwLogVerified.NativeProducerDebt
