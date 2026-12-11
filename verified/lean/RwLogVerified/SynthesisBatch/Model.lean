import RwLogVerified.SynthesisWitness

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisBatch

open RwLog.Optimized.Synthesis (Example Syntax Provenance Demand SourceEvaluator Satisfies evaluationInput numeral)
open RwLog.Optimized.SynthesisIndex (Index index_exact)
open SynthesisIndex (RowsAt ProvenanceAt maxCells)
open SynthesisObservation (PointAt Retained pointBudget)

abbrev State := synthesis_batch.State
abbrev Plan := synthesis_batch.Plan
abbrev Phase := synthesis_batch.Phase
abbrev Event := synthesis_batch.Event

variable {nm : Option Nat → Sym} {names : Nat → Name}

def call (names : Nat → Name) (plan : Plan) : Rel := .call (names plan.evaluator.val)

abbrev packed {slots : Nat} (grammar : Provenance slots) := RwLog.Optimized.SynthesisIndex.index grammar

def ExampleAt {slots : Nat} (raw : synthesis_batch.Example) (model : Example slots) : Prop :=
  raw.argument.val = model.observation.argument ∧
    raw.environment.val.map (fun n => n.val) = model.observation.environment.toList ∧
    raw.expected.val = model.expected

structure PlanAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (plan : Plan) : Prop where
  rows : RowsAt cap plan.index.rows.val model
  represented : ProvenanceAt slots plan.index.rows.val plan.root.val grammar
  examples : List.Forall₂ ExampleAt plan.examples.val examples
  syntax_symbols : SynthesisWitness.SymbolsAt nm plan.syntax_symbols
  points : SynthesisPoint.SymbolsAt nm plan.point_symbols
  evaluator : SourceEvaluator d P (call names plan)
  allowed : ∀ p, grammar.Contains p → Syntax.Allowed d.atoms d.depth p

structure Selected {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store) (plan : Plan)
    (grammar : Provenance slots) (ordinal : U128) (raw : synthesis_witness.Witness) (p : Syntax slots) : Prop where
  root : raw.root = plan.root
  sameOrdinal : raw.ordinal = ordinal
  next : raw.next.val = ordinal.val + 1
  read : (packed grammar).read ordinal.val = some p
  code : SynthesisPoint.GroundAt nm arena raw.program p.encode

theorem Selected.extends {slots : Nat} {arena after : store.Store} {plan : Plan}
    {grammar : Provenance slots} {ordinal : U128} {raw : synthesis_witness.Witness} {p : Syntax slots}
    (h : Selected nm arena plan grammar ordinal raw p) (he : Extends arena after) :
    Selected nm after plan grammar ordinal raw p :=
  ⟨h.root, h.sameOrdinal, h.next, h.read, he.repr h.code⟩

theorem Selected.member {slots : Nat} {s : store.Store} {plan : Plan} {grammar : Provenance slots}
    {ordinal : U128} {raw : synthesis_witness.Witness} {p : Syntax slots}
    (h : Selected nm s plan grammar ordinal raw p) : grammar.Contains p :=
  ((index_exact grammar).2 p).mp ⟨_, h.read⟩

def CheckedPrefix {slots : Nat} (examples : List (Example slots)) (p : Syntax slots) (position : Nat) : Prop :=
  ∀ i e, i < position → examples[i]? = some e → p.eval e.observation = e.expected

theorem CheckedPrefix.zero {slots : Nat} (examples : List (Example slots)) (p : Syntax slots) :
    CheckedPrefix examples p 0 := fun _ _ h => False.elim (Nat.not_lt_zero _ h)

theorem CheckedPrefix.succ {slots : Nat} {examples : List (Example slots)} {p : Syntax slots}
    {position : Nat} {e : Example slots}
    (h : CheckedPrefix examples p position) (he : examples[position]? = some e)
    (hchecked : p.eval e.observation = e.expected) :
    CheckedPrefix examples p (position + 1) := by
  intro i current hi hget
  by_cases hl : i < position
  · exact h i current hl hget
  · have hsame : i = position := by omega
    subst i
    have heq := Option.some.inj (he.symm.trans hget)
    subst current
    exact hchecked

theorem CheckedPrefix.complete {slots : Nat} {examples : List (Example slots)} {p : Syntax slots}
    (h : CheckedPrefix examples p examples.length) : Satisfies examples p := by
  intro e hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact h i e (List.getElem?_eq_some_iff.mp hi).1 hi

def PhaseAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (state : State) (grammar : Provenance slots) (examples : List (Example slots)) : Prop :=
  match state.phase with
  | .Read => True
  | .Prepare raw position => state.ordinal.val < state.end.val ∧ position.val ≤ examples.length ∧
      ∃ p, Selected nm state.session.arena state.plan grammar state.ordinal raw p ∧ CheckedPrefix examples p position.val
  | .Evaluate raw position point => state.ordinal.val < state.end.val ∧
      ∃ p e, Selected nm state.session.arena state.plan grammar state.ordinal raw p ∧
        examples[position.val]? = some e ∧ point.value.val = e.expected ∧
        PointAt nm names state.session.arena (call names state.plan) p point e.observation ∧
        CheckedPrefix examples p position.val

structure BatchAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (candidateLimit : U128) (state : State) : Prop where
  plan : PlanAt nm names P d cap model grammar examples state.plan
  session : UnfoldingAt nm names P state.session
  length : state.plan.examples.val.length ≤ maxCells
  endpos : state.end.val = min candidateLimit.val (packed grammar).count
  cursor : state.ordinal.val ≤ state.end.val
  phase : PhaseAt nm names state grammar examples

def WorkBound {slots : Nat} (nil : Sym) (names : Nat → Name) (P : Program)
    (grammar : Provenance slots) (examples : List (Example slots))
    (state : State) (limits : synthesis_batch.Limits) : Nat :=
  match state.phase with
  | .Read => limits.syntax.val
  | .Prepare _ _ => limits.point.val
  | .Evaluate _ position point =>
    match (packed grammar).read state.ordinal.val, examples[position.val]? with
    | some p, some e => pointBudget nil P (call names state.plan) (evaluationInput p.encode e.observation)
        (numeral point.value.val) limits.depth limits.scans
    | _, _ => 0

def PauseAt (before after : State) : synthesis_batch.Pending → Prop
  | .WitnessRead _ | .EvaluationLimit => after = before
  | .PointConstruction error => error = .CapacityLimit ∧ after = before
  | .PointPending => after.phase = before.phase
  | .WitnessSelected => ∃ w, after.phase = .Prepare w 0#usize
  | .PointPrepared => ∃ w i point, before.phase = .Prepare w i ∧ after.phase = .Evaluate w i point
  | .PointPassed => ∃ w i point next, before.phase = .Evaluate w i point ∧ after.phase = .Prepare w next ∧
      next.val = i.val + 1
  | .InvalidRange => False

def EventAt {slots : Nat} (nm : Option Nat → Sym) (before after : State)
    (grammar : Provenance slots) (examples : List (Example slots)) : Event → Prop
  | .Done => before.ordinal = before.end ∧ after = before
  | .Pending why => after.ordinal = before.ordinal ∧ PauseAt before after why
  | .Accepted raw => after.ordinal = raw.next ∧ after.phase = .Read ∧
      ∃ p, Selected nm after.session.arena before.plan grammar before.ordinal raw p ∧ Satisfies examples p
  | .Refuted raw position => after.ordinal = raw.next ∧ after.phase = .Read ∧
      ∃ p e, Selected nm after.session.arena before.plan grammar before.ordinal raw p ∧
        examples[position.val]? = some e ∧ CheckedPrefix examples p position.val ∧ p.eval e.observation ≠ e.expected

structure Advanced {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (candidateLimit : U128) (before : State) (limits : synthesis_batch.Limits)
    (event : Event) (after : State) : Prop where
  state : BatchAt nm names P d cap model grammar examples candidateLimit after
  plan : after.plan = before.plan
  endpos : after.end = before.end
  retained : Retained nm names P before.session after.session (WorkBound (nm none) names P grammar examples before limits)
  event : EventAt nm before after grammar examples event

end RwLogVerified.SynthesisBatch
