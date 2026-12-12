import RwLogVerified.RuntimeProducer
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
    have quiet := (RuntimeProducer.zero_owed owner target (pending (tick + 1))).mp
      ((accounted (tick + 1) (by omega)).symm.trans after)
    have charged := accounted tick (by omega)
    cases waiting : pending tick with
    | nil => exact (before (by simpa [waiting, RuntimeProducer.Owed, RuntimeProducer.queuedFor] using charged)).elim
    | cons job rest =>
      obtain ⟨served, suffix, added, prior, next⟩ := fifo tick before job rest waiting
      have same := (List.cons.inj (prior.symm.trans waiting)).2
      subst suffix
      refine ⟨tick, job, by omega, served, ?_, after⟩
      by_contra foreign
      apply before
      rw [charged, waiting, RuntimeProducer.zero_owed]
      intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact foreign
      · exact quiet entry (next.symm ▸ List.mem_append_left added later)

/-- A ready ordinary producer with outstanding work reaches its physical
seal through the closure callback of its final owned dispatch. -/
theorem ready_producer_drains_to_seal {State Work Effect Error Rank : Type}
    [Preorder Rank] [WellFoundedLT Rank]
    (service : RuntimeProducer.ServiceView State Work Effect Error)
    (closure : RuntimeCompletion.ClosureView State Error)
    (state : Nat → State) (target : Usize)
    (pending : Nat → List (queue.Ticketed Work)) (offered : Nat → Option (queue.Ticketed Work))
    (fifo : Continues pending offered) (rank : Work → Rank) (start : Nat)
    (successors : ∀ tick job rest added, start ≤ tick →
      offered tick = some job → pending tick = job :: rest → pending (tick + 1) = rest ++ added →
      ∀ next ∈ added, service.owner next.work = some target →
        service.owner job.work = some target ∧ rank next.work < rank job.work)
    (rowWork : Nat → Usize)
    (accounted : ∀ tick, start ≤ tick → (rowWork tick).val =
      RuntimeProducer.Owed service.owner target (pending tick) none)
    (count : ∀ tick, start ≤ tick → service.outstanding (state tick) target = some (rowWork tick))
    (dispatched : ∀ tick job, start ≤ tick → offered tick = some job →
      ∃ invalid event, RuntimeProducer.ServiceStep service (state tick) job.work invalid
        (.Ok event) (state (tick + 1)))
    (countGrows : ∀ retired last previous next,
      service.outstanding retired target = some previous → service.checked retired target (.Ok ()) last →
      service.outstanding last target = some next → previous.val ≤ next.val)
    (checked : ∀ retired last, service.checked retired target (.Ok ()) last →
      RuntimeCompletion.ClosureStep closure retired target (.Ok ()) last)
    (ready : ∀ retired last, service.outstanding retired target = some 0#usize →
      service.checked retired target (.Ok ()) last →
      closure.sealed retired target = .Ok false ∧
      (∀ choice observed, closure.observeRoot retired target choice observed → choice = .Ok false) ∧
      ∀ observed, closure.observeRoot retired target (.Ok false) observed →
        closure.localProbe observed target = .Ok none ∧
        ∃ join left right, closure.inputs observed target = .Ok (join, left, right) ∧
          RuntimeCompletion.Ready (closure.pending observed target).val join left right)
    (sealed : ∀ before after, closure.sealTable before target (.Ok ()) after →
      closure.sealed after target = .Ok true)
    (busy : (rowWork start).val ≠ 0) :
    ∃ final, start < final ∧ closure.sealed (state final) target = .Ok true := by
  have settles := accounted_work_drains service.owner target rank pending offered fifo start
    successors rowWork accounted
  obtain ⟨tick, job, since, served, owns, zero⟩ :=
    last_owned_dispatch service.owner target pending offered rowWork (fun tick _ => fifo tick) accounted busy settles
  obtain ⟨invalid, event, actual⟩ := dispatched tick job since served
  have idle : service.outstanding (state (tick + 1)) target = some 0#usize := by
    rw [count _ (by omega),
      UScalar.eq_of_val_eq (show (rowWork (tick + 1)).val = (0#usize : Usize).val from zero)]
  obtain ⟨retired, retiredIdle, reported⟩ := actual.checks_idle ⟨event, rfl⟩ owns idle countGrows
  obtain ⟨openTable, ordinary, localReady⟩ := ready retired _ retiredIdle reported
  obtain ⟨observed, _, closed⟩ := (checked retired _ reported).seals_ready openTable ordinary localReady
  exact ⟨tick + 1, by omega, sealed observed _ closed⟩

end RwLogVerified.RuntimeLocalDrain
