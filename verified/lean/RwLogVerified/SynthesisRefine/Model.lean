import RwLogVerified.SynthesisCheckpoint

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisRefine

open RwLog.Optimized.Synthesis (Example Provenance Demand Syntax Satisfies)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (Plan PlanAt ExampleAt BatchAt Selected CheckedPrefix EventAt WorkBound)
open SynthesisCheckpoint (ChunkAt)
open SynthesisObservation (Retained)
open SynthesisIndex (maxCells)

abbrev Snapshot := synthesis_refine.Snapshot
abbrev State := synthesis_refine.State
abbrev Completed := synthesis_refine.Completed

variable {nm : Option Nat → Sym} {names : Nat → Name}

def earlierPlan (state : State) : Plan :=
  { state.batch.plan with examples := state.earlier }

theorem change_examples {slots cap : Nat} {d : Demand slots} {P : Program} {model : List (Index slots)}
    {grammar : Provenance slots} {before after : List (Example slots)} {plan : Plan}
    (h : PlanAt nm names P d cap model grammar before plan)
    (values : Vec synthesis_batch.Example) (hr : List.Forall₂ ExampleAt values.val after) :
    PlanAt nm names P d cap model grammar after { plan with examples := values } :=
  ⟨h.rows, h.represented, hr, h.syntax_symbols, h.points, h.evaluator, h.allowed⟩

structure SnapshotAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier : List (Example slots)) (snapshot : Snapshot) : Prop where
  plan : PlanAt nm names P d cap model grammar earlier snapshot.released.plan
  session : UnfoldingAt nm names P snapshot.released.session
  recorded : ChunkAt nm snapshot.released.session.arena snapshot.released.plan grammar earlier snapshot.released.last

structure CandidateAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier additional : List (Example slots)) (p : Syntax slots) (state : State) : Prop where
  batch : BatchAt nm names P d cap model grammar additional state.witness.next state.batch
  selected : Selected nm state.batch.session.arena (earlierPlan state) grammar state.witness.ordinal state.witness p
  earlier_values : List.Forall₂ ExampleAt state.earlier.val earlier
  earlier_checked : Satisfies earlier p
  recorded : ChunkAt nm state.batch.session.arena (earlierPlan state) grammar earlier state.last
  calls_fit : state.earlier.val.length + state.batch.plan.examples.val.length ≤ maxCells

structure ActiveAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier additional : List (Example slots)) (p : Syntax slots) (state : State) : Prop where
  candidate : CandidateAt nm names P d cap model grammar earlier additional p state
  cursor : state.batch.ordinal = state.witness.ordinal
  limit : state.batch.end = state.witness.next

theorem CandidateAt.with_batch {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {earlier additional : List (Example slots)}
    {p : Syntax slots} {state : State} {limits : synthesis_batch.Limits} {event : synthesis_batch.Event}
    {next : synthesis_batch.State}
    (h : CandidateAt nm names P d cap model grammar earlier additional p state)
    (hnext : SynthesisBatch.Advanced nm names P d cap model grammar additional state.witness.next
      state.batch limits event next) :
    CandidateAt nm names P d cap model grammar earlier additional p { state with batch := next } := by
  have hplan : earlierPlan { state with batch := next } = earlierPlan state := by
    unfold earlierPlan
    rw [hnext.plan]
  refine ⟨hnext.state, ?_, h.earlier_values, h.earlier_checked, ?_, ?_⟩
  · rw [hplan]
    exact h.selected.extends hnext.retained.nodes
  · rw [hplan]
    exact h.recorded.extends hnext.retained.nodes
  · simpa only [hnext.plan] using h.calls_fit

def Fits (snapshot : Snapshot) (additional : Vec synthesis_batch.Example) (capacity : Usize) : Prop :=
  capacity.val ≤ maxCells ∧ snapshot.released.plan.examples.val.length + additional.val.length ≤ capacity.val

def StartedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier additional : List (Example slots)) (snapshot : Snapshot) (raw : Vec synthesis_batch.Example)
    (row capacity : Usize) : core.result.Result State synthesis_refine.Refusal → Prop
  | .Ok state => Fits snapshot raw capacity ∧
      ∃ p, ActiveAt nm names P d cap model grammar earlier additional p state ∧
        state.batch.session = snapshot.released.session ∧ state.last = snapshot.released.last ∧
        earlierPlan state = snapshot.released.plan ∧ state.batch.plan.examples = raw ∧
        state.batch.phase = .Prepare state.witness 0#usize ∧
        snapshot.released.last.events.val[row.val]? = some (.Accepted state.witness)
  | .Err refusal => refusal.snapshot = snapshot ∧ refusal.additional = raw ∧
      match refusal.error with
      | .Capacity => ¬Fits snapshot raw capacity
      | .InvalidRow => Fits snapshot raw capacity ∧ snapshot.released.last.events.val[row.val]? = none
      | .NotAccepted => Fits snapshot raw capacity ∧
          ∃ witness position, snapshot.released.last.events.val[row.val]? = some (.Refuted witness position)

structure CompletedFrame (before : State) (outcome : synthesis_refine.Outcome)
    (result : Completed) : Prop where
  session : result.previous.released.session = before.batch.session
  plan : result.previous.released.plan = earlierPlan before
  recorded : result.previous.released.last = before.last
  additional : result.additional = before.batch.plan.examples
  witness : result.witness = before.witness
  outcome : result.outcome = outcome

def OutcomeAt {slots : Nat} (earlier additional : List (Example slots)) (p : Syntax slots) :
    synthesis_refine.Outcome → Prop
  | .Accepted => Satisfies (earlier ++ additional) p
  | .Refuted absolute => ∃ position e, absolute.val = earlier.length + position ∧
      additional[position]? = some e ∧ CheckedPrefix additional p position ∧ p.eval e.observation ≠ e.expected

def finalSession : synthesis_refine.Progress → eval.Unfolding
  | .Pending state _ | .InvalidContinuation state => state.batch.session
  | .Complete output => output.previous.released.session

def ProgressAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier additional : List (Example slots)) (p : Syntax slots) (before : State) : synthesis_refine.Progress → Prop
  | .Pending state reason =>
      ActiveAt nm names P d cap model grammar earlier additional p state ∧
      state.witness = before.witness ∧ earlierPlan state = earlierPlan before ∧ state.last = before.last ∧
      state.batch.plan.examples = before.batch.plan.examples ∧
      EventAt nm before.batch state.batch grammar additional (.Pending reason)
  | .InvalidContinuation _ => False
  | .Complete result =>
      SnapshotAt nm names P d cap model grammar earlier result.previous ∧
      result.witness = before.witness ∧ result.additional = before.batch.plan.examples ∧
      result.previous.released.plan = earlierPlan before ∧ result.previous.released.last = before.last ∧
      Selected nm result.previous.released.session.arena result.previous.released.plan grammar result.witness.ordinal result.witness p ∧
      Satisfies earlier p ∧ OutcomeAt earlier additional p result.outcome

structure Advanced {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier additional : List (Example slots)) (p : Syntax slots) (before : State)
    (limits : synthesis_batch.Limits) (result : synthesis_refine.Progress) : Prop where
  progress : ProgressAt nm names P d cap model grammar earlier additional p before result
  retained : Retained nm names P before.batch.session (finalSession result)
    (WorkBound (nm none) names P grammar additional before.batch limits)

end RwLogVerified.SynthesisRefine
