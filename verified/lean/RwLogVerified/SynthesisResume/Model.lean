import RwLogVerified.SynthesisPoint
import RwLogVerified.SynthesisObservation

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisResume

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator behavior)
open SynthesisObservation (PointAt Retained OutcomeAt)
open SynthesisPoint (GroundAt SymbolsAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

abbrev State := synthesis_resume.State
abbrev Config := synthesis_resume.Candidate

def ObservationAt {slots : Nat} (raw : synthesis_resume.Observation) (o : Observation slots) : Prop :=
  raw.argument.val = o.argument ∧ raw.environment.val.map (fun x => x.val) = o.environment.toList

def source (names : Nat → Name) (state : State) : Rel := .call (names state.candidate.evaluator.val)

/-- There is one retained query, for the still-unchecked observation. -/
def Due {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (state : State) (p : Syntax slots) (os : List (Observation slots)) : Prop :=
  ∃ raw o point, state.observations.val[state.position.val]? = some raw ∧
    os[state.position.val]? = some o ∧ state.prepared.val = [point] ∧
    point.value = raw.result ∧ PointAt nm names state.session.arena (source names state) p point o

structure StateAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (state : State) (p : Syntax slots) (os : List (Observation slots)) : Prop where
  session : UnfoldingAt nm names P state.session
  program : GroundAt nm state.session.arena state.candidate.program p.encode
  symbols : SymbolsAt nm state.candidate.symbols
  observations : List.Forall₂ ObservationAt state.observations.val os
  position : state.position.val ≤ state.observations.val.length
  values : state.values.val.map (fun x => x.val) = (behavior os p).take state.position.val
  prepared : state.prepared.val = [] ∨ Due nm names state p os

theorem StateAt.with_session {slots : Nat} {P : Program} {state : State} {p : Syntax slots}
    {os : List (Observation slots)} {next : eval.Unfolding} {cost : Nat}
    (h : StateAt nm names P state p os) (hnext : Retained nm names P state.session next cost) :
    StateAt nm names P { state with session := next } p os := by
  refine ⟨hnext.state, hnext.nodes.repr h.program, h.symbols, h.observations, h.position, h.values, ?_⟩
  rcases h.prepared with he | hd
  · exact Or.inl he
  · obtain ⟨raw, o, point, hraw, ho, hq, hv, hpoint⟩ := hd
    exact Or.inr ⟨raw, o, point, hraw, ho, hq, hv, ExprAt.extends hpoint hnext.nodes⟩

theorem StateAt.current {slots : Nat} {P : Program} {state : State} {p : Syntax slots}
    {os : List (Observation slots)} (h : StateAt nm names P state p os)
    (hi : state.position.val < state.observations.val.length) :
    ∃ raw o, state.observations.val[state.position.val]? = some raw ∧
      os[state.position.val]? = some o ∧ ObservationAt raw o := by
  have hj : state.position.val < os.length := h.observations.length_eq ▸ hi
  refine ⟨state.observations.val[state.position.val], os[state.position.val],
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, ?_⟩
  simpa only [List.get_eq_getElem] using h.observations.get hi hj

theorem StateAt.prefix_length {slots : Nat} {P : Program} {state : State} {p : Syntax slots}
    {os : List (Observation slots)} (h : StateAt nm names P state p os) :
    state.values.val.length = state.position.val := by
  have he := congrArg List.length h.values
  have hi := h.position
  rw [h.observations.length_eq] at hi
  simpa [behavior, Nat.min_eq_left hi] using he

def SameCandidate (before after : State) : Prop :=
  before.candidate = after.candidate ∧ before.provenance = after.provenance ∧
    before.observations = after.observations

def Checkpoints (before after : State) : Prop :=
  SameCandidate before after ∧ before.position = after.position ∧ before.values = after.values

def ConstructionBudget (s : State) (allowance : Usize) : Nat :=
  if s.prepared.val = [] then allowance.val else 0

theorem start_spec {slots : Nat} (session : eval.Unfolding) (P : Program)
    (provenance : Vec synthesis_index.Node) (candidate : Config)
    (observations : Vec synthesis_resume.Observation) (p : Syntax slots) (os : List (Observation slots))
    (hs : UnfoldingAt nm names P session)
    (hp : GroundAt nm session.arena candidate.program p.encode) (hsy : SymbolsAt nm candidate.symbols)
    (hobs : List.Forall₂ ObservationAt observations.val os) :
    synthesis_resume.start session provenance candidate observations ⦃ state =>
      StateAt nm names P state p os ∧ state.session = session ∧ state.provenance = provenance ∧
      state.candidate = candidate ∧ state.observations = observations ∧ state.position.val = 0 ⦄ := by
  unfold synthesis_resume.start
  rw [WP.spec_ok]
  exact ⟨⟨hs, hp, hsy, hobs, by simp, by simp, Or.inl rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end RwLogVerified.SynthesisResume
