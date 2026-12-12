import RwLogVerified.DirectReference.TracePrefix

/-! Credit cuts of actual public advances, including an interleaved graph
lane. Reference progress is counted only when Rust calls Reference.step. -/

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result rwlog_certificate

abbrev referenceCredits (events : List (Option machine.Step)) : Nat :=
  (events.filterMap id).length

private theorem protected_graph_count (events : List (Option machine.Step)) :
    referenceCredits events + (events.map graphCredit).sum = events.length := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    cases event <;> simp [referenceCredits, graphCredit] at ih ⊢ <;> omega

private theorem Service.no_reference {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final)
    (none : referenceCredits events = 0) :
    (stateQuery final).reference = (stateQuery start).reference ∧
    (stateQuery final).status = (stateQuery start).status ∧
    (stateQuery final).published.val = (stateQuery start).published.val := by
  induction trace with
  | stop _ => exact ⟨rfl, rfl, rfl⟩
  | @more start middle final event events _ served _ _ _ ih =>
    cases served with
    | tick active _ ran added status =>
      cases event with
      | none =>
        obtain ⟨same, pending, published⟩ := ih (by simpa [referenceCredits] using none)
        exact ⟨same.trans ran, pending.trans (status.trans active.symm),
          published.trans (by simpa [emission] using added)⟩
      | some observed => simp [referenceCredits] at none

/-- If a public call uses enough reference credits, its actual service
visits the planned cursor. The returned suffix is the remainder of that
same native call, under its original budget and reservation. -/
theorem Service.reaches_reference_run {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final)
    (initial : (stateQuery start).status = .Pending)
    {steps : Nat} {rows : List Usize} {status : gate.Status} {target : machine.Reference}
    (plan : ReferenceRun (stateQuery start).reference steps rows status target)
    (within : steps ≤ referenceCredits events) :
    ∃ stopped leading trailing, events = leading ++ trailing ∧ referenceCredits leading = steps ∧
      Service work available stopped trailing final ∧
      (stateQuery stopped).reference = target ∧ (stateQuery stopped).status = status ∧
      (stateQuery stopped).published.val = (stateQuery start).published.val ++ rows := by
  induction trace generalizing steps rows status target with
  | @stop start reason =>
    have empty : steps = 0 := by simpa [referenceCredits] using within
    subst steps
    cases plan
    exact ⟨start, [], [], rfl, rfl, .stop reason, rfl, initial, by simp⟩
  | @more start middle final event events budget served clock graph rest ih =>
    have whole : Service work available start (event :: events) final :=
      .more budget served clock graph rest
    cases served with
    | tick _ _ actual published stateStatus =>
      cases event with
      | none =>
        have remaining : ReferenceRun (stateQuery middle).reference steps rows status target := actual.symm ▸ plan
        obtain ⟨stopped, leading, trailing, split, count, suffix, reached, current, newRows⟩ :=
          ih stateStatus remaining (by simpa [referenceCredits] using within)
        exact ⟨stopped, none :: leading, trailing, by simp only [List.cons_append, split],
          count, suffix, reached, current, newRows.trans (by simp [published, emission])⟩
      | some observed =>
        cases plan with
        | pause _ =>
          exact ⟨start, [], some observed :: events, rfl, rfl, whole, rfl, initial, by simp⟩
        | complete ran =>
          obtain ⟨rfl, arrived⟩ := Prod.mk.inj (Result.ok_injective (actual.symm.trans ran))
          exact ⟨middle, [some .Complete], events, rfl, rfl, rest, arrived, stateStatus, by
            simpa [emission] using published⟩
        | pending ran future =>
          obtain ⟨rfl, arrived⟩ := Prod.mk.inj (Result.ok_injective (actual.symm.trans ran))
          have remaining : ReferenceRun (stateQuery middle).reference _ _ _ _ := arrived.symm ▸ future
          obtain ⟨stopped, leading, trailing, split, count, suffix, reached, current, newRows⟩ :=
            ih stateStatus remaining (by simpa [referenceCredits] using within)
          exact ⟨stopped, some .Pending :: leading, trailing, by simp only [List.cons_append, split],
            congrArg (fun n => n + 1) count, suffix, reached, current, newRows.trans (by simp [published, emission])⟩
        | @emit _ _ _ _ row _ _ ran future =>
          obtain ⟨rfl, arrived⟩ := Prod.mk.inj (Result.ok_injective (actual.symm.trans ran))
          have remaining : ReferenceRun (stateQuery middle).reference _ _ _ _ := arrived.symm ▸ future
          obtain ⟨stopped, leading, trailing, split, count, suffix, reached, current, newRows⟩ :=
            ih stateStatus remaining (by simpa [referenceCredits] using within)
          exact ⟨stopped, some (.Emit row) :: leading, trailing, by simp only [List.cons_append, split],
            congrArg (fun n => n + 1) count, suffix, reached, current, newRows.trans (by simp [published, emission])⟩

/-- If the planned number of reference credits is the number used, the
public observations agree exactly, even with graph credits at either end. -/
theorem Service.matches_reference_run {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final)
    (initial : (stateQuery start).status = .Pending) {rows : List Usize} {status : gate.Status}
    {target : machine.Reference}
    (plan : ReferenceRun (stateQuery start).reference (referenceCredits events) rows status target) :
    (stateQuery final).reference = target ∧ (stateQuery final).status = status ∧
    (stateQuery final).published.val = (stateQuery start).published.val ++ rows := by
  obtain ⟨stopped, leading, trailing, split, count, suffix, reached, current, published⟩ :=
    trace.reaches_reference_run initial plan le_rfl
  have exhausted : referenceCredits trailing = 0 := by
    rw [split] at count
    simp only [referenceCredits, List.filterMap_append, List.length_append] at count ⊢
    omega
  obtain ⟨same, pending, retained⟩ := suffix.no_reference exhausted
  exact ⟨same.trans reached, pending.trans current, retained.trans published⟩

private theorem reference_count {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} {events : List (Option machine.Step)}
    (trace : Service work available (state before 0#usize 0#usize) events
      (state after out.spent out.graph_slots)) :
    referenceCredits events = out.spent.val - out.graph_slots.val := by
  obtain ⟨time, graph, _⟩ := trace.summary
  have timeAt : out.spent.val = events.length := by simpa [spent] using time
  have graphAt : out.graph_slots.val = (events.map graphCredit).sum := by simpa [graphSlots] using graph
  have count := protected_graph_count events
  omega

/-- A public advance that has already spent the planned reference credits
contains that observation, even if the same call continued serving. -/
theorem advance_reaches_reference_run {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after))
    (pending : before.status = .Pending) {steps : Nat} {rows : List Usize} {status : gate.Status}
    {target : machine.Reference} (plan : ReferenceRun before.reference steps rows status target)
    (within : steps ≤ out.spent.val - out.graph_slots.val) :
    ∃ stopped remaining, Service work available stopped remaining (state after out.spent out.graph_slots) ∧
      referenceCredits remaining = out.spent.val - out.graph_slots.val - steps ∧
      (stateQuery stopped).reference = target ∧ (stateQuery stopped).status = status ∧
      (stateQuery stopped).published.val = before.published.val ++ rows := by
  obtain ⟨events, trace, _⟩ := advance_trace executed
  have observed := reference_count trace
  obtain ⟨stopped, leading, trailing, split, count, suffix, ref, current, appended⟩ :=
    trace.reaches_reference_run pending plan (by rwa [observed])
  refine ⟨stopped, trailing, suffix, ?_, ref, current, appended⟩
  rw [← observed, split]
  simp only [referenceCredits, List.filterMap_append, List.length_append]
  change (leading.filterMap id).length = steps at count
  omega

/-- Any successful public advance that uses at most the planned reference
credits observes exactly their prefix, regardless of graph availability. -/
theorem advance_matches_reference_prefix {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after))
    (pending : before.status = .Pending) {steps : Nat} {rows : List Usize} {status : gate.Status}
    {target : machine.Reference}
    (plan : ReferenceRun before.reference steps rows status target)
    (within : out.spent.val - out.graph_slots.val ≤ steps) :
    ∃ seen, ReferenceRun before.reference (out.spent.val - out.graph_slots.val) seen after.status after.reference ∧
      out.status = after.status ∧ after.published.val = before.published.val ++ seen ∧
      ((out.spent.val - out.graph_slots.val = steps ∧ seen = rows ∧ after.status = status ∧ after.reference = target) ∨
       (out.spent.val - out.graph_slots.val < steps ∧ after.status = .Pending ∧ ∃ remaining,
        ReferenceRun after.reference (steps - (out.spent.val - out.graph_slots.val)) remaining status target ∧
          rows = seen ++ remaining)) := by
  obtain ⟨events, trace, _, _, output⟩ := advance_trace executed
  have count := reference_count trace
  rw [← count] at within ⊢
  by_cases equal : referenceCredits events = steps
  · have matchingPlan : ReferenceRun before.reference (referenceCredits events) rows status target := equal.symm ▸ plan
    obtain ⟨ref, foundStatus, emitted⟩ := trace.matches_reference_run pending matchingPlan
    change after.reference = target at ref
    change after.status = status at foundStatus
    exact ⟨rows, by rwa [ref, foundStatus], output, emitted, .inl ⟨equal, rfl, foundStatus, ref⟩⟩
  · have less : referenceCredits events < steps := by omega
    obtain ⟨middle, seen, later, prefixRun, suffix, appended⟩ := plan.split_pending less
    obtain ⟨ref, foundStatus, emitted⟩ := trace.matches_reference_run pending prefixRun
    change after.reference = middle at ref
    change after.status = .Pending at foundStatus
    exact ⟨seen, by rwa [ref, foundStatus], output, emitted,
      .inr ⟨less, foundStatus, later, by rwa [ref], appended⟩⟩

private theorem Service.terminal {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final)
    (done : (stateQuery start).status ≠ .Pending) :
    events = [] ∧ final = start := by
  cases trace with
  | stop _ => exact ⟨rfl, rfl⟩
  | more _ served _ _ _ =>
    cases served with
    | tick active _ _ _ _ => exact (done active).elim

/-- After the actual complete reference step a public call cannot serve more
credits, even with graph work still available. -/
theorem advance_credits_le_complete {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after))
    (pending : before.status = .Pending) {steps : Nat} {rows : List Usize}
    {target : machine.Reference} (plan : ReferenceRun before.reference steps rows .Complete target) :
    out.spent.val - out.graph_slots.val ≤ steps := by
  by_contra! excess
  obtain ⟨stopped, remaining, suffix, count, _, finished, _⟩ :=
    advance_reaches_reference_run executed pending plan (by omega)
  obtain ⟨rfl, _⟩ := suffix.terminal (by simp [finished])
  have zero : referenceCredits [] = 0 := rfl
  rw [zero] at count
  omega

/-- A complete native plan bounds the reference credits of every actual
public advance, even when the caller supplies more work. -/
theorem advance_matches_complete_run {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after))
    (pending : before.status = .Pending) {steps : Nat} {rows : List Usize}
    {target : machine.Reference} (plan : ReferenceRun before.reference steps rows .Complete target) :
    ∃ seen, ReferenceRun before.reference (out.spent.val - out.graph_slots.val) seen after.status after.reference ∧
      out.status = after.status ∧ after.published.val = before.published.val ++ seen ∧
      ((out.spent.val - out.graph_slots.val = steps ∧ seen = rows ∧
        after.status = .Complete ∧ after.reference = target) ∨
       (out.spent.val - out.graph_slots.val < steps ∧ after.status = .Pending ∧ ∃ remaining,
        ReferenceRun after.reference (steps - (out.spent.val - out.graph_slots.val)) remaining .Complete target ∧
          rows = seen ++ remaining)) := by
  apply advance_matches_reference_prefix executed pending plan
  exact advance_credits_le_complete executed pending plan

private theorem Service.within {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final)
    (initial : (spent start).val ≤ work.val) : (spent final).val ≤ work.val := by
  induction trace with
  | stop _ => exact initial
  | more room _ clock _ _ ih => exact ih (by omega)

private theorem Service.reference_only {work : Usize} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work false start events final) :
    (graphSlots final).val = (graphSlots start).val := by
  induction trace with
  | stop _ => rfl
  | @more start middle final event events _ served _ graph _ ih =>
    cases served with
    | tick _ choice _ _ _ =>
      cases event with
      | none => simp [portfolio.Reservation.take, lane] at choice
      | some event => exact ih.trans (by simpa [graphCredit] using graph)

/-- Without graph slots, all charged work is protected. Pending calls
exhaust the caller's budget, and a completed call may use fewer credits. -/
theorem advance_protected_credits {before after : gate.Query} {work : Usize} {out : gate.Advance}
    (executed : before.advance work false = .ok (out, after)) :
    out.graph_slots.val = 0 ∧ out.spent.val ≤ work.val ∧ (after.status = .Pending → out.spent.val = work.val) := by
  obtain ⟨events, trace, _⟩ := advance_trace executed
  have under : out.spent.val ≤ work.val := trace.within (by simp [spent])
  refine ⟨by simpa [graphSlots] using trace.reference_only, under, ?_⟩
  intro pending
  have stopped := trace.summary.2.2.2.1
  exact Nat.le_antisymm under (stopped.resolve_right (fun nonpending => nonpending pending))

private theorem Service.no_events {work : Usize} {available : Bool} {start final : State}
    (trace : Service work available start [] final) : final = start := by
  cases trace
  rfl

/-- A terminal or uncharged public call leaves exactly the same query. -/
theorem advance_stays {before after : gate.Query} {work : Usize} {available : Bool} {out : gate.Advance}
    (executed : before.advance work available = .ok (out, after))
    (idle : before.status ≠ .Pending ∨ out.spent.val = 0) :
    after = before ∧ out.spent.val = 0 := by
  obtain ⟨events, trace, _⟩ := advance_trace executed
  have same : state after out.spent out.graph_slots = state before 0#usize 0#usize := by
    rcases idle with terminal | uncharged
    · exact (trace.terminal terminal).2
    · have used : events.length = 0 := by
        simpa [spent, uncharged] using trace.summary.1.symm
      obtain rfl := List.length_eq_zero_iff.mp used
      exact trace.no_events
  exact ⟨congrArg stateQuery same, congrArg (fun state => (spent state).val) same⟩

/-- A graph-only credit can change the reservation without changing the reference
cursor or its observations. A terminal call uses no credits in either lane. -/
theorem advance_stays_reference {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after))
    (idle : before.status ≠ .Pending ∨ out.spent.val - out.graph_slots.val = 0) :
    after.reference = before.reference ∧ after.status = before.status ∧
    after.published.val = before.published.val ∧ out.spent.val - out.graph_slots.val = 0 := by
  rcases idle with terminal | zero
  · obtain ⟨rfl, spentZero⟩ := advance_stays executed (.inl terminal)
    exact ⟨rfl, rfl, rfl, by simp [spentZero]⟩
  · obtain ⟨events, trace, _⟩ := advance_trace executed
    obtain ⟨same, status, published⟩ := trace.no_reference ((reference_count trace).trans zero)
    exact ⟨same, status, published, zero⟩

/-- A retained turn for the reference is one slot owed by the graph lane. -/
def reservationDebt (reservation : portfolio.Reservation) : Nat :=
  if reservation.reference_next then 1 else 0

theorem reservationDebt_le_one (reservation : portfolio.Reservation) :
    reservationDebt reservation ≤ 1 := by
  unfold reservationDebt
  split <;> omega

private theorem slot_debt {before after : portfolio.Reservation} {available : Bool}
    {event : Option machine.Step} (choice : before.take available = .ok (lane event, after)) :
    1 + reservationDebt before ≤ 2 * referenceCredits [event] + reservationDebt after := by
  rcases before with ⟨referenceNext⟩
  cases referenceNext <;> cases available <;> cases event <;>
    simp [portfolio.Reservation.take, lane] at choice
  all_goals
    obtain ⟨_, rfl⟩ := choice
    simp [reservationDebt, referenceCredits]

private theorem Service.debt_bound {work : Usize} {available : Bool} {start final : State}
    {events : List (Option machine.Step)} (trace : Service work available start events final) :
    (spent final).val + reservationDebt (stateQuery start).reservation ≤
      (spent start).val + 2 * referenceCredits events + reservationDebt (stateQuery final).reservation := by
  induction trace with
  | stop _ => simp [referenceCredits]
  | @more start middle final event events _ served clock _ _ ih =>
    cases served with
    | tick _ choice _ _ _ =>
      have slot := slot_debt choice
      cases event <;> simp [referenceCredits] at slot ih ⊢ <;> omega

/-- The charged slots of a native advance partition into graph and reference
slots. The retained reservation accounts for an odd graph slot across calls. -/
theorem advance_portfolio_credits {before after : gate.Query} {work : Usize} {available : Bool}
    {out : gate.Advance} (executed : before.advance work available = .ok (out, after)) :
    out.graph_slots.val ≤ out.spent.val ∧ out.spent.val ≤ work.val ∧
    out.spent.val + reservationDebt before.reservation ≤
      2 * (out.spent.val - out.graph_slots.val) + reservationDebt after.reservation := by
  obtain ⟨events, trace, _⟩ := advance_trace executed
  obtain ⟨time, graph, _⟩ := trace.summary
  have partition := protected_graph_count events
  have total : out.spent.val = events.length := by simpa [spent] using time
  have graphAt : out.graph_slots.val = (events.map graphCredit).sum := by simpa [graphSlots] using graph
  have under : out.spent.val ≤ work.val := trace.within (by simp [spent])
  have debt := trace.debt_bound
  change out.spent.val + reservationDebt before.reservation ≤
    0 + 2 * referenceCredits events + reservationDebt after.reservation at debt
  exact ⟨by omega, under, by simpa [reference_count trace] using debt⟩

end RwLogVerified.Gate
