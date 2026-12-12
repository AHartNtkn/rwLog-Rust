import RwLogVerified.RuntimeQueue
import RwLogVerified.RuntimeComponent

/-! One per-table count includes both queued row-producing work and the
current item until it has queued its successors. -/

open Aeneas Aeneas.Std Result rwlog_agenda

namespace RwLogVerified.RuntimeProducer

def UpdatedAt (leading : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (receipt : producer.Admission) (after : Option completion.ComponentProbe) : Prop :=
  match leading with
  | none => receipt.updated = none ∧ after = probe
  | some owner =>
    owner.closed = false ∧
    (∃ owed, receipt.updated = some (owner.table, owed) ∧ owed.val = owner.outstanding.val + 1) ∧
    after = probe.map fun visit => { visit with dirty := visit.dirty || decide (owner.mark = visit.stamp) }

def AdmissionAt {T : Type} (queued : List (queue.Ticketed T)) (allocated : U64) (work : T)
    (owner : Option producer.Producer) (probe : Option completion.ComponentProbe)
    (receipt : core.result.Result producer.Admission producer.ProducerError)
    (after : List (queue.Ticketed T)) (newProbe : Option completion.ComponentProbe) : Prop :=
  match receipt with
  | .Err .Invalid => (∃ table, owner = some table ∧ table.closed = true) ∧ after = queued ∧ newProbe = probe
  | .Err .Capacity => after = queued ∧ newProbe = probe ∧
      (U64.max < allocated.val + 1 ∨ ∃ table, owner = some table ∧ Usize.max < table.outstanding.val + 1)
  | .Ok admission =>
    admission.first_unused.val = allocated.val + 1 ∧ after = queued ++ [⟨allocated, work⟩] ∧
      UpdatedAt owner probe admission newProbe

/-- The production admission appends exactly one ticket and increments its
producer. A completion walk that has marked the producer is invalidated by
that same transition. A failed admission leaves the queue and probe intact. -/
theorem admit_spec {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) (work : T)
    (owner : Option producer.Producer) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe ⦄ := by
  unfold producer.admit
  cases owner with
  | none =>
    step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
    cases next with
    | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, .inl effect.1⟩
    | some _ => exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, rfl, rfl⟩
  | some table =>
    cases sealed : table.closed with
    | true =>
      simp only [sealed, ite_true, WP.spec_ok]
      exact ⟨⟨table, rfl, sealed⟩, rfl, rfl⟩
    | false =>
      simp only [sealed, Bool.false_eq_true, ite_false, lift, Std.bind_ok]
      have increase := Usize.checked_add_bv_spec table.outstanding 1#usize
      cases added : table.outstanding.checked_add 1#usize with
      | none =>
        rw [added] at increase
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inr ⟨table, rfl, increase⟩⟩
      | some owed =>
        rw [added] at increase
        step with RuntimeQueue.schedule_spec native view laws queue allocated work as ⟨next, after, effect⟩
        cases next with
        | none => exact (WP.spec_ok _).mpr ⟨effect.2, rfl, .inl effect.1⟩
        | some ticket =>
          cases probe with
          | none =>
            exact (WP.spec_ok _).mpr ⟨effect.1, effect.2, sealed, ⟨owed, rfl, increase.2.1⟩, rfl⟩
          | some active =>
            step with RuntimeComponent.note_row_work_spec active table.mark as ⟨marked, changed⟩
            exact ⟨effect.1, effect.2, sealed, ⟨owed, rfl, increase.2.1⟩, congrArg some changed⟩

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

/-- The native service callbacks report the dispatched work, the one-cell
counter update, and the closure check against the post-retirement state. -/
structure ServiceLaws {S Work Effect Error : Type} (native : producer.Service S Work Effect Error)
    (view : ServiceView S Work Effect Error) (valid : S → Prop) : Prop where
  owner : ∀ work, native.producer work ⦃ owner => owner = view.owner work ⦄
  dispatch : ∀ state work, valid state → native.dispatch state work ⦃ (result, after) =>
    valid after ∧ view.dispatched state work result after ⦄
  outstanding : ∀ state owner, valid state → native.outstanding state owner ⦃ count =>
    count = view.outstanding state owner ⦄
  install : ∀ state owner previous remaining, valid state →
    view.outstanding state owner = some previous → remaining.val + 1 = previous.val →
    native.set_outstanding state owner remaining ⦃ after =>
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

/-- Each live handler runs once. An owned handler stays charged until its
dispatch has finished queuing successors. The closure check sees exactly
the retired count and can report its own error after retirement. -/
theorem service_spec {S Work Effect Error : Type} {native : producer.Service S Work Effect Error}
    {view : ServiceView S Work Effect Error} {valid : S → Prop}
    (laws : ServiceLaws native view valid) (state : S) (work : Work) (invalid : Error) (ready : valid state) :
    producer.service native state work invalid ⦃ (result, after) =>
      valid after ∧ ServiceStep view state work invalid result after ⦄ := by
  unfold producer.service
  step with laws.owner work as ⟨owner, readsOwner⟩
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
      step with laws.outstanding dispatched target dispatchValid as ⟨count, readsCount⟩
      cases count with
      | none =>
        exact (WP.spec_ok _).mpr ⟨dispatchValid, .missingOwner readsOwner.symm dispatchedAt readsCount.symm⟩
      | some previous =>
        step with retire_spec previous as ⟨result, remaining, retiredCount⟩
        cases result with
        | Err error =>
          exact (WP.spec_ok _).mpr ⟨dispatchValid,
            .underflow readsOwner.symm dispatchedAt readsCount.symm retiredCount.2.1⟩
        | Ok done =>
          step with laws.install dispatched target previous remaining dispatchValid readsCount.symm retiredCount
            as ⟨retired, retireValid, installed, counts⟩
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
theorem service_appends {S Work Effect Error Row : Type}
    {native : producer.Service S Work Effect Error} {view : ServiceView S Work Effect Error}
    {valid : S → Prop} (laws : ServiceLaws native view valid)
    (agenda : S → List Work) (rows : S → List Row)
    (ran : ∀ before work result after, view.dispatched before work result after →
      agenda before <+: agenda after ∧ rows before <+: rows after)
    (installed : ∀ before owner remaining after, view.installed before owner remaining after →
      agenda after = agenda before ∧ rows after = rows before)
    (checked : ∀ before owner result after, view.checked before owner result after →
      agenda before <+: agenda after ∧ rows after = rows before)
    (state : S) (work : Work) (invalid : Error) (ready : valid state) :
    producer.service native state work invalid ⦃ out =>
      valid out.2 ∧ (∃ added, agenda out.2 = agenda state ++ added) ∧
        ∃ added, rows out.2 = rows state ++ added ⦄ := by
  apply WP.spec_mono (service_spec laws state work invalid ready)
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

def installedCount (target : Usize) (previous : Nat) : Option (Usize × Usize) → Nat
  | none => previous
  | some (table, count) => if table = target then count.val else previous

/-- A successful native admission adds precisely one unit to the owner,
and keeps every other table's count. The in-service item remains charged. -/
theorem admit_preserves_owed {T Queue : Type} (native : queue.Fifo Queue (queue.Ticketed T))
    (view : Queue → List (queue.Ticketed T)) (laws : RuntimeQueue.FifoAt native view)
    (queue : Queue) (probe : Option completion.ComponentProbe) (allocated : U64) (work : T)
    (owner : Option producer.Producer) (owns : T → Option Usize) (running : Option Usize)
    (target : Usize) (corresponds : owner.map producer.Producer.table = owns work)
    (counts : ∀ table, owner = some table →
      table.outstanding.val = Owed owns table.table (view queue) running) :
    producer.admit native queue probe allocated work owner ⦃ (receipt, after, newProbe) =>
      AdmissionAt (view queue) allocated work owner probe receipt (view after) newProbe ∧
      match receipt with
      | .Err _ => Owed owns target (view after) running = Owed owns target (view queue) running
      | .Ok admission =>
        (admission.updated.map Prod.fst = owns work) ∧
        installedCount target (Owed owns target (view queue) running) admission.updated =
          Owed owns target (view after) running ⦄ := by
  refine WP.spec_mono (admit_spec native view laws queue probe allocated work owner) ?_
  rintro ⟨result, after, active⟩ transition
  refine ⟨transition, ?_⟩
  cases result with
  | Err error =>
    cases error with
    | Invalid =>
      change _ ∧ view after = view queue ∧ active = probe at transition
      rw [transition.2.1]
    | Capacity =>
      change view after = view queue ∧ _ at transition
      rw [transition.1]
  | Ok receipt =>
    obtain ⟨_, appended, producerAt⟩ := transition
    rw [appended]
    cases owner with
    | none =>
      have independent : owns work = none := corresponds.symm
      obtain ⟨read, _⟩ := producerAt
      simp [read, independent, installedCount, Owed, queuedFor]
    | some producer =>
      have produced : owns work = some producer.table := corresponds.symm
      obtain ⟨_, ⟨count, updated, increased⟩, _⟩ := producerAt
      refine ⟨by simp [updated, produced], ?_⟩
      by_cases here : producer.table = target
      · subst target
        simp [installedCount, updated, increased, counts producer rfl, produced, Owed, queuedFor]
        omega
      · simp [installedCount, updated, produced, here, Owed, queuedFor]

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
