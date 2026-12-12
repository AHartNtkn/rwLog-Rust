import RwLogVerified.RuntimeQueue
import RwLogVerified.RuntimeComponent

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
  checked : S → Usize → core.result.Result Unit Error → S → Prop

def CountUpdate {S Work Effect Error : Type} (view : ServiceView S Work Effect Error)
    (before after : S) (owner remaining : Usize) : Prop :=
  ∀ table, view.outstanding after table =
    if table = owner then some remaining else view.outstanding before table

/-- The host lends the selected producer cell. Returning it unchanged
preserves the host, and writing the retired count replaces that one cell.
The closure callback receives the host after the borrow ends. -/
structure ServiceLaws {S Work Effect Error : Type} (native : producer.Service S Work Effect Error)
    (view : ServiceView S Work Effect Error) (valid : S → Prop) : Prop where
  dispatch : ∀ state work, valid state → native.dispatch state work ⦃ (result, after) =>
    valid after ∧ view.dispatched state work result after ⦄
  borrow : ∀ state owner, valid state → native.producer_mut state owner ⦃ (cell, release) =>
    cell.map producer.Producer.outstanding = view.outstanding state owner ∧ release cell = state ∧
    ∀ producer remaining, cell = some producer → remaining.val + 1 = producer.outstanding.val →
      let after := release (some { producer with outstanding := remaining })
      valid after ∧ view.installed state owner remaining after ∧ CountUpdate view state after owner remaining ⦄
  check : ∀ state owner remaining, valid state → view.outstanding state owner = some remaining →
    native.check_close state owner ⦃ (result, after) =>
      valid after ∧ view.checked state owner result after ⦄

def afterCheck {Effect Error : Type} (effect : Effect) : core.result.Result Unit Error → core.result.Result Effect Error
  | .Ok _ => .Ok effect
  | .Err error => .Err error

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

/-- Each live handler runs once. An owned handler stays charged until its
dispatch has finished queuing successors. The closure check sees exactly
the retired count and can report its own error after retirement. -/
theorem service_spec {S Effect Error : Type} {native : producer.Service S NativeWork Effect Error}
    {view : ServiceView S NativeWork Effect Error} {valid : S → Prop}
    (laws : ServiceLaws native view valid) (state : S) (work : NativeWork) (invalid : Error) (ready : valid state)
    (owns : view.owner work = workOwner work) :
    producer.service native state work invalid ⦃ (result, after) =>
      valid after ∧ ServiceStep view state work invalid result after ⦄ := by
  unfold producer.service
  step with work_owner_spec work as ⟨owner, classified⟩
  have readsOwner := classified.trans owns.symm
  refine WP.spec_bind (laws.dispatch state work ready) ?_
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
          have remainingAt : view.outstanding retired target = some remaining := by
            rw [counts target, ite_eq_left rfl]
          refine WP.spec_bind (laws.check retired target remaining retireValid remainingAt) ?_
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

/-- Compose the live service receipt with the FIFO and root-buffer frames
needed by the public credit pump. -/
theorem service_appends {S Effect Error Row : Type}
    {native : producer.Service S NativeWork Effect Error} {view : ServiceView S NativeWork Effect Error}
    {valid : S → Prop} (laws : ServiceLaws native view valid)
    (agenda : S → List NativeWork) (rows : S → List Row)
    (ran : ∀ before work result after, view.dispatched before work result after →
      agenda before <+: agenda after ∧ rows before <+: rows after)
    (installed : ∀ before owner remaining after, view.installed before owner remaining after →
      agenda after = agenda before ∧ rows after = rows before)
    (checked : ∀ before owner result after, view.checked before owner result after →
      agenda before <+: agenda after ∧ rows after = rows before)
    (state : S) (work : NativeWork) (invalid : Error) (ready : valid state)
    (owns : view.owner work = workOwner work) :
    producer.service native state work invalid ⦃ out =>
      valid out.2 ∧ (∃ added, agenda out.2 = agenda state ++ added) ∧
        ∃ added, rows out.2 = rows state ++ added ⦄ := by
  apply WP.spec_mono (service_spec laws state work invalid ready owns)
  rintro ⟨result, after⟩ ⟨safe, receipt⟩
  have framed : agenda state <+: agenda after ∧ rows state <+: rows after := by
    cases receipt with
    | dispatchFailed workAt | unowned _ workAt | missingOwner _ workAt _ | underflow _ workAt _ _ =>
      exact ran _ _ _ _ workAt
    | retired _ workAt _ _ stored _ closeAt =>
      obtain ⟨nextAgenda, nextRows⟩ := ran _ _ _ _ workAt
      obtain ⟨sameAgenda, sameRows⟩ := installed _ _ _ _ stored
      obtain ⟨closeAgenda, closeRows⟩ := checked _ _ _ _ closeAt
      exact ⟨nextAgenda.trans (sameAgenda ▸ closeAgenda), (closeRows.trans sameRows).symm ▸ nextRows⟩
  obtain ⟨⟨workAdded, agendaAt⟩, ⟨rowsAdded, rowsAt⟩⟩ := framed
  exact ⟨safe, ⟨workAdded, agendaAt.symm⟩, ⟨rowsAdded, rowsAt.symm⟩⟩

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
