import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.PublicContract

/-! Publication by the actual extracted exact-family gate. -/

namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)

/-- One successful call on the public family gate. A result outside the
protected cursor can be published only by the checked branch. -/
inductive Observation (before : query.Query) (work : Usize) (out : gate.Advance)
    (after : query.Query) : Prop where
  | delegated {budget : Usize} {nativeOut : gate.Advance}
      (unpublished : before.exact = none) (unpublishedAfter : after.exact = none)
      (step : before.protected.advance budget false = .ok (nativeOut, after.protected))
      (emitted : out.first = nativeOut.first ∧ out.end = nativeOut.end ∧ out.status = nativeOut.status)
      (charged : (budget = work ∧ out.spent = nativeOut.spent ∧ out.graph_slots = 0#usize ∧
          after.proposal = before.proposal) ∨
        (budget.val + 1 = work.val ∧ out.spent.val = nativeOut.spent.val + 1 ∧
          out.graph_slots = 1#usize ∧ before.proposal ≠ none ∧ after.proposal = none))
  | published {claim : recurrence.RecurrenceClaim} {index stop : Usize}
      (unpublished : before.exact = none)
      (proposed : before.proposal = some (.Recurrence claim))
      (accepted : recurrence.check before.protected.reference.input before.protected.reference.input.root claim =
        .ok true)
      (startAt : index = before.protected.published.len)
      (next : stop.val = index.val + 1)
      (installed : after = {before with proposal := none, exact := some ⟨claim, index, stop⟩})
      (report : out = ⟨.Complete, 1#usize, index, stop, 1#usize⟩)
  | settled {exact : query.PublishedRecurrence}
      (previous : before.exact = some exact) (unchanged : after = before)
      (report : out = ⟨.Complete, 0#usize, exact.end, exact.end, 0#usize⟩)

private theorem unchanged_protected {before after : query.Query} {work : Usize}
    {out : gate.Advance} {offer : Option query.FamilyClaim}
    (unpublished : before.exact = none) (retained : offer = before.proposal)
    (taken : (do
      let (step, next) ← before.protected.advance work false
      ok (step, query.Query.mk next offer none)) = .ok (out, after)) :
    Observation before work out after := by
  obtain ⟨⟨step, next⟩, executed, finished⟩ := returnedBind taken
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  have graph := (Gate.advance_protected_credits executed).1
  exact .delegated unpublished rfl executed ⟨rfl, rfl, rfl⟩ (.inl ⟨rfl, rfl, UScalar.eq_of_val_eq graph, retained⟩)

private theorem after_rejection {before after : query.Query} {work : Usize} {out : gate.Advance}
    (unpublished : before.exact = none) (pending : before.proposal ≠ none)
    (taken : (do
      let budget ← work - 1#usize
      let (step, next) ← before.protected.advance budget false
      let used ← step.spent + 1#usize
      ok ({step with spent := used, graph_slots := 1#usize}, query.Query.mk next none none)) =
        .ok (out, after)) :
    Observation before work out after := by
  obtain ⟨budget, reduced, outRun⟩ := returnedBind taken
  obtain ⟨⟨step, next⟩, executed, pushed⟩ := returnedBind outRun
  obtain ⟨used, advanced, finished⟩ := returnedBind pushed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  have one := UScalar.sub_equiv work 1#usize
  have two := UScalar.add_equiv step.spent 1#usize
  rw [reduced] at one
  rw [advanced] at two
  refine .delegated unpublished rfl executed ⟨rfl, rfl, rfl⟩
    (.inr ⟨?_, two.2.1, rfl, pending, rfl⟩)
  exact one.2.1.symm

/-- The actual transition either runs the protected cursor, installs a
source-checked exact family in the next publication slot, or stays complete. -/
theorem observation {before after : query.Query} {work : Usize} {out : gate.Advance}
    (executed : before.advance work = .ok (out, after)) : Observation before work out after := by
  unfold query.Query.advance at executed
  cases had : before.exact with
  | some exact =>
    simp only [had] at executed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed)
    exact .settled had rfl rfl
  | none =>
    simp only [had] at executed
    by_cases active : 0#usize < work
    · simp only [active, ite_true, gate.Query.impl.status, bind_ok] at executed
      cases prior : before.protected.status with
      | Pending =>
        simp only [prior, bind_ok, ite_true] at executed
        cases proposalAt : before.proposal with
        | none =>
          simp only [proposalAt] at executed
          exact unchanged_protected had proposalAt.symm executed
        | some offer =>
          cases offer with
          | Recurrence claim =>
            simp only [proposalAt, gate.Query.input, machine.Reference.impl.input, gate.Query.published_len,
              bind_ok] at executed
            cases checkedAdd : Usize.checked_add before.protected.published.len 1#usize with
            | none =>
              simp only [checkedAdd, lift, bind_ok] at executed
              exact after_rejection had (by simp [proposalAt]) executed
            | some stop =>
              simp only [checkedAdd, lift, bind_ok] at executed
              obtain ⟨checked, decision, remaining⟩ := returnedBind executed
              cases checked with
              | false =>
                simp only [Bool.false_eq_true, ite_false] at remaining
                exact after_rejection had (by simp [proposalAt]) remaining
              | true =>
                simp only [ite_true] at remaining
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective remaining)
                exact .published had proposalAt decision rfl
                  (by
                    have increment := Usize.checked_add_bv_spec before.protected.published.len 1#usize
                    rw [checkedAdd] at increment
                    exact increment.2.1) rfl rfl
      | Complete =>
        simp only [prior, bind_ok, Bool.false_eq_true, ite_false] at executed
        exact unchanged_protected had rfl executed
      | Malformed =>
        simp only [prior, bind_ok, Bool.false_eq_true, ite_false] at executed
        exact unchanged_protected had rfl executed
    · simp only [active, ite_false] at executed
      exact unchanged_protected had rfl executed


/-- A finite sequence of actual public calls, with their charged credits. -/
inductive Run (started : query.Query) : Nat → query.Query → Prop where
  | start : Run started 0 started
  | advance {before after : query.Query} {credits : Nat} {work : Usize} {out : gate.Advance}
      (prior : Run started credits before) (taken : before.advance work = .ok (out, after)) :
      Run started (credits + out.spent.val) after

theorem read_accepted {state : query.Query} {exact : query.PublishedRecurrence}
    (published : state.exact = some exact) :
    state.read_answer exact.index = .ok (some (.Recurrence exact.claim)) := by
  simp [query.Query.read_answer, published]

theorem settled_status {state : query.Query} {exact : query.PublishedRecurrence}
    (published : state.exact = some exact) : state.status = .ok .Complete := by
  simp [query.Query.status, published, core.option.Option.is_some]

theorem protected_status {state : query.Query}
    (nothing : state.exact = none) : state.status = .ok state.protected.status := by
  simp [query.Query.status, nothing, core.option.Option.is_some, gate.Query.impl.status]

/-- When there is no outstanding untrusted proposal, the public gate spends
the supplied credits on the same protected call and keeps its exact state. -/
theorem delegate {state : query.Query} {work : Usize}
    (nothing : state.exact = none) (noOffer : state.proposal = none) :
    state.advance work = (do
      let (out, after) ← state.protected.advance work false
      ok (out, query.Query.mk after none none)) := by
  unfold query.Query.advance
  rw [nothing]
  dsimp only
  by_cases available : 0#usize < work
  · cases status : state.protected.status <;>
      simp [available, noOffer, status, gate.Query.impl.status]
  · simp [available, noOffer]

/-- The certified shell exposes exactly the same span payload for a
protected handle. -/
theorem read_protected {state : query.Query} {index : Usize} {span : answer.SpanReadout}
    (read : state.protected.read_answer index = .ok (some span))
    (protectedIndex : index.val < state.protected.published.val.length)
    (nextSlot : ∀ exact, state.exact = some exact → exact.index.val = state.protected.published.val.length) :
    state.read_answer index = .ok (some (.Span span)) := by
  cases complete : state.exact with
  | none => simp [query.Query.read_answer, complete, read]
  | some exact =>
    have before : index ≠ exact.index := by
      intro same
      rw [same, nextSlot exact complete] at protectedIndex
      omega
    simp [query.Query.read_answer, complete, before, read]


private def unspent_proposal (state : query.Query) : Nat :=
  if state.proposal.isSome then 1 else 0

/-- The optional proposal can take only one credit over the entire public
trace. Every other consumed credit is an actual protected credit. -/
theorem Run.protected_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) :
    ∃ calls, Gate.PublicRun started.protected calls after.protected ∧
      credits + unspent_proposal after = calls + unspent_proposal started := by
  have append_call {first middle final : gate.Query} {used : Nat} {work : Usize} {out : gate.Advance}
      (prior : Gate.PublicRun first used middle) (step : middle.advance work false = .ok (out, final)) :
      Gate.PublicRun first (used + out.spent.val) final := by
    induction prior with
    | stop _ => simpa using Gate.PublicRun.more step (.stop _)
    | more taken _ ih => simpa only [Nat.add_assoc] using Gate.PublicRun.more taken (ih step)
  induction trace with
  | start => exact ⟨0, .stop _, rfl⟩
  | @advance before after position work out prior taken ih =>
    obtain ⟨calls, ran, time⟩ := ih
    cases observation taken with
    | delegated _ _ served _ charged =>
      refine ⟨_, append_call ran served, ?_⟩
      rcases charged with ⟨_, used, _, unchanged⟩ | ⟨_, used, _, proposed, consumed⟩
      · have same : unspent_proposal after = unspent_proposal before := by
          simp only [unspent_proposal, unchanged]
        rw [used, same]
        omega
      · have had : unspent_proposal before = 1 := by
          cases seen : before.proposal <;> simp_all [unspent_proposal]
        have noneLeft : unspent_proposal after = 0 := by simp [unspent_proposal, consumed]
        rw [had] at time
        rw [used, noneLeft]
        omega
    | published _ proposed _ _ _ changed report =>
      refine ⟨calls, by rw [changed]; exact ran, ?_⟩
      have spent : out.spent.val = 1 := by rw [report]; rfl
      have had : unspent_proposal before = 1 := by simp [unspent_proposal, proposed]
      have noneLeft : unspent_proposal after = 0 := by simp [unspent_proposal, changed]
      rw [spent, noneLeft, Nat.add_zero, ← had]
      exact time
    | settled _ same report =>
      refine ⟨calls, by rw [same]; exact ran, ?_⟩
      simpa [same, report] using time

theorem Run.protected_trace {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) : ∃ calls, Gate.PublicRun started.protected calls after.protected := by
  obtain ⟨calls, native, _⟩ := trace.protected_service
  exact ⟨calls, native⟩

/-- Every retained non-row family has an accepted witness on the actual
retained input and occupies exactly the slot after the protected prefix. -/
theorem Run.accepted {started after : query.Query} {credits : Nat} {exact : query.PublishedRecurrence}
    (trace : Run started credits after) (initial : started.exact = none)
    (selected : after.exact = some exact) :
    recurrence.check after.protected.reference.input after.protected.reference.input.root exact.claim = .ok true ∧
      exact.index = after.protected.published.len ∧ exact.end.val = exact.index.val + 1 := by
  induction trace with
  | start => rw [initial] at selected; cases selected
  | advance prior taken ih =>
    cases observation taken with
    | delegated _ noneAfter _ _ _ => rw [noneAfter] at selected; cases selected
    | published _ _ accepted start finish installed _ =>
      rw [installed] at selected ⊢
      cases Option.some.inj selected
      exact ⟨accepted, start, finish⟩
    | settled _ same _ =>
      rw [same] at selected ⊢
      exact ih selected

/-- The same reference run is available through the family gate after the
single optional proposal has been discharged. -/
theorem Run.follow_protected {started current : query.Query} {initial credits : Nat} {target : gate.Query}
    (trace : Run started initial current) (noOffer : current.proposal = none) (nothing : current.exact = none)
    (plan : Gate.PublicRun current.protected credits target) :
    ∃ after, Run started (initial + credits) after ∧ after.protected = target ∧
      after.proposal = none ∧ after.exact = none := by
  generalize attached : current.protected = reference at plan
  induction plan generalizing current initial with
  | stop _ => exact ⟨current, by simpa using trace, attached, noOffer, nothing⟩
  | @more before middle final work out remaining executed suffix ih =>
    rw [← attached] at executed
    let next : query.Query := ⟨middle, none, none⟩
    have taken : current.advance work = .ok (out, next) := by
      simp [delegate nothing noOffer, executed, next]
    obtain ⟨after, path, source, offer, exactFamily⟩ :=
      ih (Run.advance trace taken) rfl rfl (current := next) rfl
    exact ⟨after, by simpa only [Nat.add_assoc] using path, source, offer, exactFamily⟩


/-- One offered family takes one decision before protected service resumes.
A refusal leaves the original protected cursor intact. -/
theorem resolve_startup_offer (base : gate.Query) (claim : recurrence.RecurrenceClaim)
    (pending : base.status = .Pending) (empty : base.published.val = [])
    {accepted : Bool}
    (decision : recurrence.check base.reference.input base.reference.input.root claim = .ok accepted) :
    ∃ after used, Run (query.Query.mk base (some (.Recurrence claim)) none) used after ∧
      after.protected = base ∧ after.proposal = none ∧
      after.exact = (if accepted then some ⟨claim, 0#usize, 1#usize⟩ else none) := by
  let started := query.Query.mk base (some (.Recurrence claim)) none
  have noRows : base.published.len = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  have indexEnd : Usize.checked_add 0#usize 1#usize = some 1#usize := by
    have step := Usize.checked_add_bv_spec 0#usize 1#usize
    cases result : Usize.checked_add 0#usize 1#usize with
    | none => rw [result] at step; scalar_tac
    | some endIndex =>
      rw [result] at step
      congr 1
      exact UScalar.eq_of_val_eq (by have moved := step.2.1; scalar_tac)
  have active : 0#usize < 1#usize := by scalar_tac
  cases accepted with
  | true =>
    let after := query.Query.mk base none (some ⟨claim, 0#usize, 1#usize⟩)
    let report : gate.Advance := ⟨.Complete, 1#usize, 0#usize, 1#usize, 1#usize⟩
    have taken : started.advance 1#usize = .ok (report, after) := by
      simp [started, after, report, query.Query.advance, gate.Query.impl.status, gate.Query.input,
        machine.Reference.impl.input, gate.Query.published_len, pending, active, noRows, indexEnd, lift, decision]
    exact ⟨after, report.spent.val, by simpa using Run.advance (Run.start (started := started)) taken,
      rfl, rfl, rfl⟩
  | false =>
    obtain ⟨⟨out, parked⟩, idle, _, _, _, _, spent⟩ := Gate.result_witness
      (Gate.advance_executes_native_run base 0#usize (Gate.ReferenceRun.pause _) pending
        (by simp) (by simp) (by rw [empty]; scalar_tac))
    have same := (Gate.advance_stays idle (.inr spent)).1
    subst parked
    have subtract : (1#usize - 1#usize : Result Usize) = .ok 0#usize := by
      obtain ⟨left, ran, count⟩ := Gate.result_witness
        (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
      obtain rfl : left = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
      exact ran
    have zero : out.spent = 0#usize := UScalar.eq_of_val_eq spent
    obtain ⟨used, added, _⟩ := Gate.result_witness (Usize.add_spec (x := out.spent) (y := 1#usize)
      (by rw [zero]; scalar_tac))
    let after := query.Query.mk base none none
    let report : gate.Advance := {out with spent := used, graph_slots := 1#usize}
    have taken : started.advance 1#usize = .ok (report, after) := by
      simp [started, after, report, query.Query.advance, gate.Query.impl.status, gate.Query.input,
        machine.Reference.impl.input, gate.Query.published_len, pending, active, noRows, indexEnd, lift,
        decision, subtract, idle, added]
    exact ⟨after, report.spent.val, by simpa using Run.advance (Run.start (started := started)) taken,
      rfl, rfl, rfl⟩


private theorem service_keeps_input {work : Usize} {mode : Bool} {first last : Gate.State} {events}
    (ran : Gate.Service work mode first events last) :
    (Gate.stateQuery last).reference.input = (Gate.stateQuery first).reference.input := by
  induction ran with
  | stop => rfl
  | @more before middle after event events _ served _ _ _ ih =>
    cases served with
    | tick _ _ taken _ _ =>
      have input : (Gate.stateQuery middle).reference.input = (Gate.stateQuery before).reference.input := by
        cases event with
        | none => rw [taken]
        | some _ => exact (DirectReference.reference_step_heap_extends taken).1
      exact ih.trans input

private theorem public_keeps_input {first last : gate.Query} {credits : Nat}
    (ran : Gate.PublicRun first credits last) : last.reference.input = first.reference.input := by
  induction ran with
  | stop => rfl
  | more executed _ ih =>
    obtain ⟨_, trace, _, _, _⟩ := Gate.advance_trace executed
    exact ih.trans (service_keeps_input trace)

theorem Run.keeps_input {started after : query.Query} {credits : Nat} (trace : Run started credits after) :
    after.protected.reference.input = started.protected.reference.input := by
  obtain ⟨_, underlying⟩ := trace.protected_trace
  exact public_keeps_input underlying

end RwLogVerified.FamilyGate
