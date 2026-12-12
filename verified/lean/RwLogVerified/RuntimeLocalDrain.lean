import RwLogVerified.RuntimeProducer
import RwLogVerified.RuntimeFairDelivery
import RwLogVerified.RuntimeRelay
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Find

/-! Once a producer receives no new input, its existing jobs can spawn
only bounded continuations and downstream jobs. The shared FIFO lets
such finite local work drain while other tables keep publishing. -/

namespace RwLogVerified.RuntimeLocalDrain

open Aeneas.Std rwlog_agenda
open RwLog.Runtime.SchedulerInvariant

/-- New tickets for a target must come from work owned by that target
once its input frontiers have finished. Each successor has lower rank
in the producer's work order. -/
theorem ranked_queue_drains {Work Rank : Type} [Preorder Rank] [WellFoundedLT Rank]
    (owns : Work → Bool) (rank : Work → Rank) (pending : Nat → List Work) (offered : Nat → Option Work)
    (fifo : Continues pending offered) (start : Nat)
    (successors : ∀ tick job rest added, start ≤ tick →
      offered tick = some job → pending tick = job :: rest → pending (tick + 1) = rest ++ added →
      ∀ next ∈ added, owns next = true → owns job = true ∧ rank next < rank job) :
    ∃ drained, start ≤ drained ∧ ∀ job ∈ pending drained, owns job = false := by
  classical
  let ranks (tick : Nat) : Multiset Rank := ((pending tick).filter owns).map rank
  have founded : WellFounded (Multiset.IsDershowitzMannaLT (α := Rank)) :=
    Multiset.wellFounded_isDershowitzMannaLT
  have finish (initial : Multiset Rank) :
      ∀ tick, start ≤ tick → ranks tick = initial →
        ∃ drained, tick ≤ drained ∧ ∀ job ∈ pending drained, owns job = false := by
    induction initial using founded.induction with
    | h initial smaller =>
      intro tick since atRank
      cases owned : (pending tick).filter owns with
      | nil =>
        refine ⟨tick, Nat.le_refl _, fun job member => ?_⟩
        cases active : owns job
        · rfl
        · have impossible := List.mem_filter.mpr ⟨member, active⟩
          simp [owned] at impossible
      | cons leading rest =>
        have firstMember : leading ∈ (pending tick).filter owns := by simp [owned]
        obtain ⟨queued, ours⟩ := List.mem_filter.mp firstMember
        obtain ⟨offset, present⟩ := List.getElem?_of_mem queued
        have serviced : ∃ offset, ∃ job, offered (tick + offset) = some job ∧ owns job = true :=
          ⟨offset, leading, services_position fifo tick offset present, ours⟩
        let first := Nat.find serviced
        have preserved : ∀ offset ≤ first,
            (pending (tick + offset)).filter owns = (pending tick).filter owns := by
          intro offset bound
          induction offset with
          | zero => simp
          | succ offset ih =>
            have earlier := ih (by omega)
            have noOwned : ¬ ∃ job, offered (tick + offset) = some job ∧ owns job = true :=
              Nat.find_min serviced (by omega)
            cases waiting : pending (tick + offset) with
            | nil => simp [waiting, owned] at earlier
            | cons head tail =>
              obtain ⟨seen, suffix, added, old, next⟩ := fifo (tick + offset) head tail waiting
              have same := (List.cons.inj (old.symm.trans waiting)).2
              subst suffix
              have foreign : owns head = false := by
                cases selected : owns head
                · rfl
                · exact (noOwned ⟨head, seen, selected⟩).elim
              have noNew : added.filter owns = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro job member isOwned
                have sameOwner :=
                  (successors (tick + offset) head tail added (by omega) seen waiting next job member isOwned).1
                simp [foreign] at sameOwner
              rw [show tick + (offset + 1) = tick + offset + 1 by omega, next, List.filter_append, noNew,
                List.append_nil]
              simpa [waiting, foreign] using earlier
        obtain ⟨job, taken, ours⟩ := Nat.find_spec serviced
        let when := tick + first
        cases waiting : pending when with
        | nil =>
          have still := preserved first (Nat.le_refl _)
          simp [when, waiting, owned] at still
        | cons head tail =>
          obtain ⟨seen, suffix, added, old, next⟩ := fifo when head tail waiting
          have same := (List.cons.inj (old.symm.trans waiting)).2
          subst suffix
          have selected : head = job := Option.some.inj (seen.symm.trans taken)
          subst job
          let common : Multiset Rank := (tail.filter owns).map rank
          let newer : Multiset Rank := (added.filter owns).map rank
          have priorRank : ranks when = initial := by
            change (((pending (tick + first)).filter owns).map rank : Multiset Rank) = initial
            rw [preserved first (Nat.le_refl _)]
            exact atRank
          have older : initial = common + {rank head} := by
            rw [← priorRank]
            simp only [ranks, waiting, List.filter_cons_of_pos ours, List.map_cons]
            change rank head ::ₘ common = common + {rank head}
            rw [← Multiset.singleton_add, add_comm]
          have advancing : Multiset.IsDershowitzMannaLT (ranks (when + 1)) initial := by
            refine ⟨common, newer, {rank head}, by simp, ?_, older, ?_⟩
            · simp [ranks, next, common, newer, List.filter_append, List.map_append]
            · intro grade member
              change grade ∈ (added.filter owns).map rank at member
              obtain ⟨child, childAt, rfl⟩ := List.mem_map.mp member
              obtain ⟨newMember, sameOwner⟩ := List.mem_filter.mp childAt
              exact ⟨rank head, by simp,
                (successors when head tail added (by omega) seen waiting next child newMember sameOwner).2⟩
          obtain ⟨final, advanced, drained⟩ := smaller _ advancing (when + 1) (by omega) rfl
          exact ⟨final, by omega, drained⟩
  exact finish (ranks start) start le_rfl rfl

/-- Accounted native row work reaches zero under the same rank condition. -/
theorem accounted_work_drains {Work Rank : Type} [Preorder Rank] [WellFoundedLT Rank]
    (owner : Work → Option Usize) (target : Usize) (rank : Work → Rank)
    (pending : Nat → List (queue.Ticketed Work)) (offered : Nat → Option (queue.Ticketed Work))
    (fifo : Continues pending offered) (start : Nat)
    (successors : ∀ tick job rest added, start ≤ tick →
      offered tick = some job → pending tick = job :: rest → pending (tick + 1) = rest ++ added →
      ∀ next ∈ added, owner next.work = some target →
        owner job.work = some target ∧ rank next.work < rank job.work)
    (rowWork : Nat → Usize)
    (accounted : ∀ tick, start ≤ tick →
      (rowWork tick).val = RuntimeProducer.Owed owner target (pending tick) none) :
    ∃ drained, start ≤ drained ∧ (rowWork drained).val = 0 := by
  obtain ⟨drained, reached, empty⟩ := ranked_queue_drains
    (fun job => decide (owner job.work = some target)) (fun job => rank job.work)
    pending offered fifo start (by simpa using successors)
  refine ⟨drained, reached, (accounted drained reached).trans ?_⟩
  apply (RuntimeProducer.zero_owed owner target _).mpr
  simpa using empty

/-- When a dispatch removes the final charge to a producer, its ticket
belongs to that producer. Work already in the FIFO tail stays queued. -/
theorem owner_of_last_charge {Work : Type} {owner : Work → Option Usize}
    {root : Usize} {before after : List (queue.Ticketed Work)} {job : queue.Ticketed Work}
    (fifo : FifoStep before job after) (busy : RuntimeProducer.Owed owner root before none ≠ 0)
    (idle : RuntimeProducer.Owed owner root after none = 0) : owner job.work = some root := by
  obtain ⟨rest, added, consumed, produced⟩ := fifo
  by_contra foreign
  apply busy
  rw [RuntimeProducer.zero_owed, consumed]
  intro entry member
  rcases List.mem_cons.mp member with rfl | tail
  · exact foreign
  · exact (RuntimeProducer.zero_owed owner root after).mp idle entry (produced.symm ▸ List.mem_append_left added tail)

/-- The first zero count after a nonzero one follows service of a ticket
owned by the target. The producer service therefore checks closure on
that same dispatch. -/
theorem last_owned_dispatch {Work : Type} (owner : Work → Option Usize) (target : Usize)
    (pending : Nat → List (queue.Ticketed Work)) (offered : Nat → Option (queue.Ticketed Work))
    (rowWork : Nat → Usize)
    (fifo : ∀ tick, (rowWork tick).val ≠ 0 → ∀ first rest, pending tick = first :: rest →
      offered tick = some first ∧ FifoStep (pending tick) first (pending (tick + 1))) {start : Nat}
    (accounted : ∀ tick, start ≤ tick →
      (rowWork tick).val = RuntimeProducer.Owed owner target (pending tick) none)
    (busy : (rowWork start).val ≠ 0)
    (settles : ∃ drained, start ≤ drained ∧ (rowWork drained).val = 0) :
    ∃ tick job, start ≤ tick ∧ offered tick = some job ∧ owner job.work = some target ∧
      (rowWork (tick + 1)).val = 0 := by
  classical
  have reachable : ∃ offset, (rowWork (start + offset)).val = 0 := by
    obtain ⟨drained, afterStart, empty⟩ := settles
    exact ⟨drained - start, by rwa [Nat.add_sub_cancel' afterStart]⟩
  have first := Nat.find_spec reachable
  cases selected : Nat.find reachable with
  | zero => exact (busy (by simpa [selected] using first)).elim
  | succ offset =>
    let tick := start + offset
    have before : (rowWork tick).val ≠ 0 := Nat.find_min reachable (by omega)
    have after : (rowWork (tick + 1)).val = 0 := by simpa [selected, tick, Nat.add_assoc] using first
    have charged := accounted tick (by omega)
    have idle : RuntimeProducer.Owed owner target (pending (tick + 1)) none = 0 :=
      (accounted (tick + 1) (by omega)).symm.trans after
    cases waiting : pending tick with
    | nil => exact (before (by simpa [waiting, RuntimeProducer.Owed, RuntimeProducer.queuedFor] using charged)).elim
    | cons job rest =>
      obtain ⟨served, step⟩ := fifo tick before job rest waiting
      exact ⟨tick, job, by omega, served, owner_of_last_charge step (charged ▸ before) idle, after⟩

open Aeneas
open rwlog_agenda.delivery (Consumer)
open RuntimeDelivery (Reader)
open RuntimeRelay (target CloseNoticeAt SealAt)

structure NoticeRun {Work : Type} (readers : Nat → Slice (Reader Consumer)) (closed : Nat → Bool)
    (waiting : Nat → List Work) (offered : Nat → Option Work)
    (notice : Usize → Usize → Work) (checked : Nat → Usize → Prop) : Prop where
  fifo : Continues waiting offered
  sealed : ∀ tick, closed tick = true → closed (tick + 1) = true
  routes : ∀ tick, ((readers tick).val.map (·.route)) <+: ((readers (tick + 1)).val.map (·.route))
  service : ∀ tick next limit, offered tick = some (notice next limit) →
    ∃ result, CloseNoticeAt (readers tick) (closed tick) next limit result ∧
      ∀ node resume, result = some (node, resume) →
        checked tick node ∧ ∀ after ∈ resume, notice after limit ∈ waiting (tick + 1)

theorem retained_route {old new : List Consumer} {index : Nat} {route : Consumer}
    (kept : old <+: new) (stored : old[index]? = some route) : new[index]? = some route := by
  obtain ⟨suffix, rfl⟩ := kept
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1).trans stored

/-- Once a producer seals, each reader in the captured prefix receives a
closure check. Later readers and changes to delivery cursors preserve the
registered routes covered by this ticket. -/
theorem NoticeRun.checks_retained_reader {Work : Type}
    {readers : Nat → Slice (Reader Consumer)} {closed : Nat → Bool}
    {waiting : Nat → List Work} {offered : Nat → Option Work}
    {notice : Usize → Usize → Work} {checked : Nat → Usize → Prop}
    (run : NoticeRun readers closed waiting offered notice checked)
    {start position : Nat} {next limit : Usize} {route : Consumer}
    (sealed : closed start = true) (pending : notice next limit ∈ waiting start)
    (inside : next.val ≤ position ∧ position < limit.val ∧ limit.val ≤ (readers start).val.length)
    (registered : ((readers start).val.map (·.route))[position]? = some route) :
    ∃ tick, start ≤ tick ∧ checked tick (target route) := by
  let remaining (index : Usize) := position - index.val
  have stable {first last : Nat} (before : first ≤ last) (sealed : closed first = true) :
      closed last = true ∧ ((readers first).val.map (·.route)) <+: ((readers last).val.map (·.route)) := by
    induction before with
    | refl => exact ⟨sealed, List.prefix_rfl⟩
    | @step pass _ ih => exact ⟨run.sealed pass ih.1, ih.2.trans (run.routes pass)⟩
  have finish (fuel : Nat) : ∀ start next, remaining next = fuel →
      closed start = true → notice next limit ∈ waiting start →
      next.val ≤ position → limit.val ≤ (readers start).val.length →
      ((readers start).val.map (·.route))[position]? = some route →
      ∃ tick, start ≤ tick ∧ checked tick (target route) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start next amount sealed pending below size registered
      obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem pending
      let tick := start + offset
      have later : start ≤ tick := by omega
      obtain ⟨stillClosed, earlierRoutes⟩ := stable later sealed
      have limitAt : limit.val ≤ (readers tick).val.length :=
        size.trans (by simpa only [List.length_map] using earlierRoutes.length_le)
      have atRoute : ((readers tick).val.map (·.route))[position]? = some route :=
        retained_route earlierRoutes registered
      obtain ⟨result, read, dispatched⟩ := run.service tick next limit
        (services_position run.fifo start offset atPosition)
      cases result with
      | none =>
        change closed tick = false ∨ limit.val ≤ next.val ∨ (readers tick).val.length < limit.val at read
        rcases read with openTable | pastEnd | beyondPrefix
        · simp [stillClosed] at openTable
        · have beforeEnd := below.trans_lt inside.2.1
          omega
        · omega
      | some selection =>
        obtain ⟨node, resume⟩ := selection
        obtain ⟨seen, queued⟩ := dispatched node resume rfl
        obtain ⟨_, _, _, installed, moved⟩ := read
        by_cases same : next.val = position
        · obtain ⟨reader, stored, named⟩ := installed
          have matched : reader.route = route := by
            rw [← same, List.getElem?_map, stored, Option.map_some, Option.some.injEq] at atRoute
            exact atRoute
          exact ⟨tick, later, (named.trans (congrArg target matched)) ▸ seen⟩
        · cases resume with
          | none =>
            change next.val + 1 = limit.val at moved
            have bound := inside.2.1
            omega
          | some after =>
            obtain ⟨nextAt, _⟩ := moved
            obtain ⟨closedNext, nextPrefix⟩ := stable (show tick ≤ tick + 1 by omega) stillClosed
            have reduced : remaining after < fuel := by
              dsimp [remaining] at amount ⊢
              omega
            have sizeNext : limit.val ≤ (readers (tick + 1)).val.length :=
              limitAt.trans (by simpa only [List.length_map] using nextPrefix.length_le)
            have routeNext : ((readers (tick + 1)).val.map (·.route))[position]? = some route :=
              retained_route nextPrefix atRoute
            obtain ⟨final, finalAt, gotChecked⟩ := smaller _ reduced (tick + 1) after rfl closedNext
              (queued after rfl) (by omega) sizeNext routeNext
            exact ⟨final, by omega, gotChecked⟩
  exact finish (remaining next) start next rfl sealed pending inside.1 inside.2.2 registered

/-- A successful native seal appends the notice for its captured reader
prefix. Later appends in the dispatch keep the ticket and its route. -/
theorem NoticeRun.seal_checks_reader {Work : Type}
    {readers : Nat → Slice (Reader Consumer)} {closed : Nat → Bool}
    {waiting : Nat → List Work} {offered : Nat → Option Work}
    {notice : Usize → Usize → Work} {checked : Nat → Usize → Prop}
    (run : NoticeRun readers closed waiting offered notice checked)
    {source count rowWork : Usize} {start position : Nat} {route : Consumer}
    {before after : List (rwlog_agenda.queue.Ticketed Work)} {ticket next : U64} {sealedBit : Bool}
    (sealed : SealAt (fun _ => notice) source count rowWork false before after ticket next (.Ok ()) sealedBit)
    (closedAt : closed start = true) (queue : after.map (·.work) <+: waiting start)
    (bound : count.val ≤ (readers start).val.length) (inside : position < count.val)
    (registered : ((readers start).val.map (·.route))[position]? = some route) :
    ∃ tick, start ≤ tick ∧ checked tick (RuntimeRelay.target route) := by
  have nonempty : count ≠ 0#usize := by
    intro same
    simp [same] at inside
  obtain ⟨_, queued⟩ := sealed.queued_notice nonempty
  exact run.checks_retained_reader closedAt (queue.subset queued) ⟨by simp, inside, bound⟩ registered

open rwlog_agenda.queue (Ticketed)
open alloc.vec (Vec)
open RuntimeProducer (ServiceView ServiceStep Owed zero_owed)
open RuntimeDelivery (PayloadAt)
open RuntimeDeliveryInvariant (NativeReaderRun)
open RwLog.Runtime.DeliveryInvariant (GlobalJob)

def ClosedReadPrefixes {Row : Type} (inputs : List (Usize × Usize))
    (closed : Nat → Usize → Bool) (readers : Nat → Usize → alloc.vec.Vec (Reader Consumer))
    (rows : Nat → Usize → alloc.vec.Vec Row) (tick : Nat) : Prop :=
  ∀ input ∈ inputs, closed tick input.1 = true ∧
    ∃ current, (readers tick input.1).val[input.2.val]? = some current ∧
      current.next.val = (rows tick input.1).val.length

private theorem retained_consumer {Row : Type} {readers : Nat → alloc.vec.Vec (Reader Consumer)}
    {rows : Nat → alloc.vec.Vec Row} {waiting : Nat → List GlobalJob} {offered : Nat → Option GlobalJob}
    {source index : Usize} (run : NativeReaderRun source.val index readers rows waiting offered)
    {start tick : Nat} {old : Reader Consumer}
    (registered : (readers start).val[index.val]? = some old) (since : start ≤ tick) :
    ∃ current, (readers tick).val[index.val]? = some current ∧ current.route = old.route := by
  induction since with
  | refl => exact ⟨old, registered, rfl⟩
  | @step clock _ prior =>
    obtain ⟨current, stored, route⟩ := prior
    by_cases consumes : offered clock = some (some (source.val, .consume index.val))
    · obtain ⟨debt, delivered, receipt⟩ := run.consume clock consumes
      obtain ⟨_, previous, exactRead, _, _, _, _, _, written⟩ := receipt.1
      have original : previous = current := Option.some.inj (exactRead.symm.trans stored)
      subst previous
      let after := { current with next := delivered.consumed.position.next, queued := delivered.consumed.position.more }
      have kept : (readers (clock + 1)).val[index.val]? = some after := by
        rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp stored).1]
      exact ⟨after, kept, route⟩
    · obtain ⟨after, stored, _, kept⟩ := run.frame clock consumes current stored
      exact ⟨after, stored, kept.trans route⟩

private theorem drained_input_stays {Row : Type} {readers : Nat → alloc.vec.Vec (Reader Consumer)}
    {rows : Nat → alloc.vec.Vec Row} {waiting : Nat → List GlobalJob} {offered : Nat → Option GlobalJob}
    {source index : Usize} (run : NativeReaderRun source.val index readers rows waiting offered)
    {tick : Nat} {current : Reader Consumer}
    (stored : (readers tick).val[index.val]? = some current)
    (drained : current.next.val = (rows tick).val.length)
    (fixed : (rows (tick + 1)).val.length = (rows tick).val.length) :
    ∃ after, (readers (tick + 1)).val[index.val]? = some after ∧
      after.next.val = (rows (tick + 1)).val.length := by
  have absent : offered tick ≠ some (some (source.val, .consume index.val)) := by
    intro served
    obtain ⟨_, _, consumed⟩ := run.consume tick served
    obtain ⟨_, old, oldAt, _, unread, _⟩ := consumed.1
    have same := Option.some.inj (oldAt.symm.trans stored)
    rw [same, drained] at unread
    exact (Nat.lt_irrefl _) unread
  obtain ⟨after, afterAt, stable, _⟩ := run.frame tick absent current stored
  exact ⟨after, afterAt, by rw [stable, drained, fixed]⟩

private theorem last_read_no_more {Row : Type} {readers : Nat → alloc.vec.Vec (Reader Consumer)}
    {rows : Nat → alloc.vec.Vec Row} {tick : Nat} {index : Usize} {debt : Usize}
    {current : Reader Consumer} {delivered : rwlog_agenda.delivery.Delivered Consumer Row}
    (stored : (readers (tick + 1)).val[index.val]? = some current)
    (drained : current.next.val = (rows (tick + 1)).val.length)
    (fixed : (rows (tick + 1)).val.length = (rows tick).val.length)
    (payload : PayloadAt (readers tick) (rows tick).slice index debt (.Ok delivered, readers (tick + 1))) :
    delivered.consumed.position.more = false := by
  obtain ⟨_, old, oldAt, _, _, _, advanced, more, written⟩ := payload.1
  have atNew := stored
  rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldAt).1] at atNew
  have same := Option.some.inj atNew
  have noUnread : ¬ old.next.val + 1 < (rows tick).val.length := by
    have exactEnd : delivered.consumed.position.next.val = (rows (tick + 1)).val.length := by
      exact (congrArg (fun reader : Reader Consumer => reader.next.val) same).trans drained
    rw [← fixed, ← exactEnd, advanced]
    exact Nat.lt_irrefl _
  exact Bool.eq_false_of_not_eq_true (fun reports => noUnread (more.mp reports))

private theorem registered_progress_drained {Error : Type}
    {read : rwlog_agenda.completion.Input → core.result.Result rwlog_agenda.completion.ReaderFrontier Error}
    {join : Bool} {first second : Option rwlog_agenda.completion.Input}
    {left right : rwlog_agenda.completion.InputProgress}
    (seen : RuntimeCompletion.RegisteredProgressAt read join first second (.Ok (join, left, right)))
    (frontiers : ∀ input ∈ first.toList ++ second.toList, ∀ frontier, read input = .Ok frontier →
      frontier.closed = true ∧ frontier.cursor = frontier.rows) :
    RuntimeCompletion.Drained left ∧ RuntimeCompletion.Drained right := by
  have drained {slot : Option rwlog_agenda.completion.Input} {progress : rwlog_agenda.completion.InputProgress}
      (one : RuntimeCompletion.RegisteredInputAt read slot (.Ok progress))
      (member : ∀ input ∈ slot.toList, input ∈ first.toList ++ second.toList) :
      RuntimeCompletion.Drained progress := by
    cases slot with
    | none =>
      change progress = .Drained at one
      exact .inl one
    | some input =>
      obtain ⟨frontier, stored, physical⟩ := one
      obtain ⟨closed, through⟩ := frontiers input (member input (by simp)) frontier stored
      cases progress with
      | Open => simp [RuntimeCompletion.ProgressAt, closed] at physical
      | Unread => simp [RuntimeCompletion.ProgressAt, through] at physical
      | Drained => exact .inl rfl
      | Empty => exact .inr rfl
  exact ⟨drained seen.2.1 (fun _ => List.mem_append_left _), drained seen.2.2 (fun _ => List.mem_append_right _)⟩

/-- A native closure callback ran within this dispatch. An append after
the callback, such as the next close notice, keeps any sealed bit. -/
def CheckedAtBoundary {S Work Effect Error : Type} (service : ServiceView S Work Effect Error)
    (state : Nat → S) (target : Usize) (tick : Nat) : Prop :=
  ∃ before after, service.checked before target (.Ok ()) after ∧
    (service.closure.sealed after target = .Ok true →
      service.closure.sealed (state (tick + 1)) target = .Ok true)

/-- Native trace projections for a successfully installed finite producer.
Each field describes a queue transition, a reader event, or an actual
closure callback. -/
structure InstalledService {S Work Effect Error Rank Row : Type} [Preorder Rank]
    (service : ServiceView S Work Effect Error) (state : Nat → S) (target : Usize)
    (activated : Nat) (inputs : List (Usize × Usize))
    (readers : Nat → Usize → alloc.vec.Vec (Reader Consumer))
    (rows : Nat → Usize → alloc.vec.Vec Row) (sourceClosed : Nat → Usize → Bool)
    (pending : Nat → List (Ticketed Work)) (offered : Nat → Option (Ticketed Work))
    (readJob : Work → GlobalJob)
    (notices : Usize → Usize → Usize → Work) (rank : Work → Rank) (rowWork : Nat → Usize)
    (relay : RuntimeRelay.Effects S Row) : Prop where
  successors : ∀ tick job rest added, activated < tick →
    ClosedReadPrefixes inputs sourceClosed readers rows tick →
    offered tick = some job → pending tick = job :: rest → pending (tick + 1) = rest ++ added →
    ∀ next ∈ added, service.owner next.work = some target →
      service.owner job.work = some target ∧ rank next.work < rank job.work
  emptyFrame : ∀ tick, pending tick = [] → pending (tick + 1) = []
  accounted : ∀ tick, activated < tick →
    (rowWork tick).val = Owed service.owner target (pending tick) none
  count : ∀ tick, activated < tick → service.outstanding (state tick) target = some (rowWork tick)
  dispatched : ∀ tick job, activated ≤ tick → offered tick = some job →
    ∃ invalid effect, ServiceStep service (state tick) job.work invalid (.Ok effect) (state (tick + 1))
  countGrows : ∀ retired after previous next,
    service.outstanding retired target = some previous → service.checked retired target (.Ok ()) after →
    service.outstanding after target = some next → previous.val ≤ next.val
  relayed : ∀ tick input, activated < tick → input ∈ inputs →
    (offered tick).map (fun e => readJob e.work) = some (some (input.1.val, .consume input.2.val)) →
    ∃ delivered debt afterRead arrival,
      PayloadAt (readers tick input.1) (rows tick input.1).slice input.2 debt
        (.Ok delivered, readers (tick + 1) input.1) ∧
      RuntimeRelay.RelayedAt relay afterRead input.1 input.2 delivered arrival (state (tick + 1))
  relayCheck : ∀ before after, relay.check before target after → service.checked before target (.Ok ()) after
  noticeRun : ∀ input ∈ inputs,
    NoticeRun (fun tick => (readers tick input.1).slice) (fun tick => sourceClosed tick input.1)
      (fun tick => (pending tick).map (·.work)) (fun tick => (offered tick).map (·.work))
      (notices input.1) (fun tick node => node = target → CheckedAtBoundary service state target tick)
  noticeBirth : ∀ tick input, activated < tick → input ∈ inputs →
    sourceClosed tick input.1 = false → sourceClosed (tick + 1) input.1 = true →
    ∃ limit, notices input.1 0#usize limit ∈ (pending (tick + 1)).map (·.work) ∧
      input.2.val < limit.val ∧ limit.val ≤ (readers (tick + 1) input.1).val.length
  readsCheck : ∀ tick before after, activated ≤ tick → service.checked before target (.Ok ()) after →
    service.closure.sealed (state (tick + 1)) target ≠ .Ok true →
    ClosedReadPrefixes inputs sourceClosed readers rows (tick + 1) → (rowWork (tick + 1)).val = 0 →
    service.closure.sealed before target = .Ok false ∧
    (∀ choice observed, service.closure.observeRoot before target choice observed → choice = .Ok false) ∧
    ∀ observed, service.closure.observeRoot before target (.Ok false) observed →
      service.closure.pending observed target = 0#usize ∧ service.closure.localProbe observed target = .Ok none ∧
      ∃ (join : Bool) (left right : rwlog_agenda.completion.InputProgress)
        (first second : Option rwlog_agenda.completion.Input)
        (read : rwlog_agenda.completion.Input → core.result.Result rwlog_agenda.completion.ReaderFrontier Error),
        service.closure.inputs observed target = .Ok (join, left, right) ∧
        RuntimeCompletion.RegisteredProgressAt read join first second (.Ok (join, left, right)) ∧
        ∀ input ∈ first.toList ++ second.toList, ∀ frontier, read input = .Ok frontier →
          frontier.closed = true ∧ frontier.cursor = frontier.rows
  sealed : ∀ before after, service.closure.sealTable before target (.Ok ()) after →
    service.closure.sealed after target = .Ok true

/-- Once the installed inputs have finite closed prefixes, service of the
owned work and the native closure notifications force the ordinary seal.
The first ready boundary identifies the callback even if a later reader
horizon has no work left. -/
theorem installed_target_drains_to_seal {S Work Effect Error Rank Row : Type}
    [Preorder Rank] [WellFoundedLT Rank]
    (service : ServiceView S Work Effect Error) (state : Nat → S) (target : Usize)
    (activated : Nat) (inputs : List (Usize × Usize))
    (readers : Nat → Usize → alloc.vec.Vec (Reader Consumer))
    (rows : Nat → Usize → alloc.vec.Vec Row) (sourceClosed : Nat → Usize → Bool)
    (pending : Nat → List (Ticketed Work)) (offered : Nat → Option (Ticketed Work))
    (readJob : Work → GlobalJob) (fifo : Continues pending offered)
    (notices : Usize → Usize → Usize → Work) (rank : Work → Rank) (rowWork : Nat → Usize)
    (settled : ∃ horizon, activated < horizon ∧ ∀ tick, horizon ≤ tick →
      ClosedReadPrefixes inputs sourceClosed readers rows tick)
    (sourceFrame : ∀ tick source, sourceClosed tick source = true →
      sourceClosed (tick + 1) source = true ∧ (rows (tick + 1) source).val.length = (rows tick source).val.length)
    (runs : ∀ input ∈ inputs, NativeReaderRun input.1.val input.2
      (fun tick => readers tick input.1) (fun tick => rows tick input.1)
      (fun tick => (pending tick).map (fun e => readJob e.work))
      (fun tick => (offered tick).map (fun e => readJob e.work)))
    (registered : ∀ input ∈ inputs, ∃ old,
      (readers (activated + 1) input.1).val[input.2.val]? = some old ∧ RuntimeRelay.target old.route = target)
    (activation : ∃ job, offered activated = some job ∧ service.owner job.work = some target)
    (relay : RuntimeRelay.Effects S Row)
    (live : InstalledService service state target activated inputs readers rows sourceClosed
      pending offered readJob notices rank rowWork relay) :
    ∃ tick, activated < tick ∧ service.closure.sealed (state tick) target = .Ok true := by
  obtain ⟨successors, emptyFrame, accounted, count, dispatched, countGrows, relayed,
    relayCheck, noticeRun, noticeBirth, readsCheck, sealed⟩ := live
  classical
  let ready (tick : Nat) := ClosedReadPrefixes inputs sourceClosed readers rows tick ∧ (rowWork tick).val = 0
  have atBoundary {tick : Nat} (since : activated ≤ tick) (canSeal : ready (tick + 1))
      (check : CheckedAtBoundary service state target tick) :
      service.closure.sealed (state (tick + 1)) target = .Ok true := by
    by_contra openTable
    obtain ⟨before, after, checked, frame⟩ := check
    obtain ⟨unsealed, ordinary, localRead⟩ := readsCheck tick before after since checked openTable canSeal.1 canSeal.2
    obtain ⟨observed, _, didSeal⟩ := checked.seals_ready unsealed ordinary (fun observed actual => by
      obtain ⟨idle, noProbe, join, left, right, first, second, read, inputs, progress, current⟩ :=
        localRead observed actual
      exact ⟨noProbe, join, left, right, inputs, by
        rw [idle]
        exact ⟨rfl, .inl (registered_progress_drained progress current)⟩⟩)
    exact openTable (frame (sealed observed after didSeal))
  have ownedBoundary {tick : Nat} {job : Ticketed Work} (since : activated ≤ tick)
      (served : offered tick = some job) (owns : service.owner job.work = some target)
      (idle : (rowWork (tick + 1)).val = 0) : CheckedAtBoundary service state target tick := by
    obtain ⟨_, effect, actual⟩ := dispatched tick job since served
    have noWork : service.outstanding (state (tick + 1)) target = some 0#usize := by
      rw [count _ (by omega), UScalar.eq_of_val_eq (show (rowWork (tick + 1)).val = (0#usize : Usize).val from idle)]
    obtain ⟨retired, _, checked⟩ := actual.checks_idle ⟨effect, rfl⟩ owns noWork countGrows
    exact ⟨retired, state (tick + 1), checked, id⟩
  have staysReady {tick : Nat} (since : activated < tick) (canSeal : ready tick) : ready (tick + 1) := by
    constructor
    · intro input member
      obtain ⟨closed, current, present, drained⟩ := canSeal.1 input member
      obtain ⟨stillClosed, fixed⟩ := sourceFrame tick input.1 closed
      exact ⟨stillClosed, drained_input_stays (runs input member) present drained fixed⟩
    · have absent := (zero_owed service.owner target (pending tick)).mp
        ((accounted tick since).symm.trans canSeal.2)
      rw [accounted _ (by omega), zero_owed]
      cases before : pending tick with
      | nil => simp [emptyFrame tick before]
      | cons head tail =>
        obtain ⟨served, rest, added, named, next⟩ := fifo tick head tail before
        obtain rfl := (List.cons.inj (before.symm.trans named)).2
        intro job member labelled
        rcases List.mem_append.mp (next ▸ member) with old | fresh
        · exact absent job (before.symm ▸ List.mem_cons_of_mem _ old) labelled
        · exact absent head (before.symm ▸ List.mem_cons_self) ((successors tick head tail added since canSeal.1
            served before next job fresh labelled).1)
  have laterReady {first last : Nat} (since : activated < first) (later : first ≤ last) (known : ready first) :
      ready last := by
    induction later with
    | refl => exact known
    | @step tick earlier stable => exact staysReady (since.trans_le earlier) stable
  obtain ⟨horizon, since, quiet⟩ := settled
  obtain ⟨drained, beyond, empty⟩ := RuntimeLocalDrain.accounted_work_drains service.owner target rank pending offered fifo
    horizon (fun tick job rest added past => successors tick job rest added (by omega) (quiet tick past))
    rowWork (fun tick past => accounted tick (by omega))
  have reaches : ∃ elapsed, ready (activated + 1 + elapsed) := by
    refine ⟨drained - (activated + 1), ?_⟩
    rw [Nat.add_sub_of_le (show activated + 1 ≤ drained by omega)]
    exact ⟨quiet drained beyond, empty⟩
  have firstReady := Nat.find_spec reaches
  cases chosen : Nat.find reaches with
  | zero =>
    have readyAfter : ready (activated + 1) := by simpa [chosen] using firstReady
    obtain ⟨job, served, owns⟩ := activation
    exact ⟨activated + 1, by omega, atBoundary le_rfl readyAfter (ownedBoundary le_rfl served owns readyAfter.2)⟩
  | succ elapsed =>
    let tick := activated + 1 + elapsed
    have since : activated < tick := by omega
    have readyAfter : ready (tick + 1) := by
      rw [chosen] at firstReady
      exact firstReady
    have beforeReady : ¬ ready tick := Nat.find_min reaches (by omega)
    by_cases idleBefore : (rowWork tick).val = 0
    · have absentInputs : ¬ ClosedReadPrefixes inputs sourceClosed readers rows tick :=
        fun inputs => beforeReady ⟨inputs, idleBefore⟩
      obtain ⟨input, missing⟩ := Classical.not_forall.mp absentInputs
      obtain ⟨member, missing⟩ := Classical.not_imp.mp missing
      obtain ⟨closedAfter, current, storedAfter, drainedAfter⟩ := readyAfter.1 input member
      obtain ⟨old, oldAt, initialRoute⟩ := registered input member
      have run := runs input member
      by_cases closedBefore : sourceClosed tick input.1 = true
      · obtain ⟨prior, stored, route⟩ := retained_consumer run oldAt (tick := tick) (by omega)
        have fixed := (sourceFrame tick input.1 closedBefore).2
        let readTick := (offered tick).map (fun e => readJob e.work)
        have consumed : readTick = some (some (input.1.val, .consume input.2.val)) := by
          by_contra absent
          obtain ⟨same, sameAt, sameCursor, _⟩ := run.frame tick absent prior stored
          have atCurrent := Option.some.inj (sameAt.symm.trans storedAfter)
          subst same
          apply missing
          exact ⟨closedBefore, prior, stored, by rw [← sameCursor, drainedAfter, fixed]⟩
        obtain ⟨delivered, debt, afterRead, arrival, payload, sent⟩ := relayed tick input since member consumed
        have noMore := last_read_no_more (tick := tick) (readers := fun time => readers time input.1)
          (rows := fun time => rows time input.1) storedAfter drainedAfter fixed payload
        have deliveredRoute := payload.2.2.1
        rw [stored, Option.map_some, Option.some.injEq, route] at deliveredRoute
        obtain ⟨submitted, _, continued⟩ := sent
        simp only [noMore, Bool.false_eq_true, ite_false, ← deliveredRoute, initialRoute] at continued
        have known : CheckedAtBoundary service state target tick :=
          ⟨submitted, state (tick + 1), relayCheck _ _ continued, id⟩
        exact ⟨tick + 1, by omega, atBoundary (by omega) readyAfter known⟩
      · obtain ⟨present, presentAt, route⟩ := retained_consumer run oldAt (tick := tick + 1) (by omega)
        obtain ⟨limit, pendingNotice, inside, bound⟩ := noticeBirth tick input since member
          (Bool.eq_false_of_not_eq_true closedBefore) closedAfter
        have registeredRoute : (((readers (tick + 1) input.1).slice).val.map (·.route))[input.2.val]? =
            some present.route := by
          change ((readers (tick + 1) input.1).val.map (·.route))[input.2.val]? = _
          rw [List.getElem?_map, presentAt, Option.map_some]
        obtain ⟨checked, afterSeal, read⟩ := (noticeRun input member).checks_retained_reader
          closedAfter pendingNotice ⟨by simp, inside, bound⟩ registeredRoute
        have actual := read (route ▸ initialRoute)
        exact ⟨checked + 1, by omega, atBoundary (by omega)
          (laterReady (by omega) (by omega) readyAfter) actual⟩
    · have active : Owed service.owner target (pending tick) none ≠ 0 := (accounted tick since) ▸ idleBefore
      have idle : Owed service.owner target (pending (tick + 1)) none = 0 :=
        (accounted _ (by omega)).symm.trans readyAfter.2
      cases before : pending tick with
      | nil => exact (active (by simp [before, Owed, RuntimeProducer.queuedFor])).elim
      | cons head tail =>
        obtain ⟨served, step⟩ := fifo tick head tail before
        exact ⟨tick + 1, by omega, atBoundary (by omega) readyAfter
          (ownedBoundary (by omega) served (owner_of_last_charge step active idle) readyAfter.2)⟩

end RwLogVerified.RuntimeLocalDrain
