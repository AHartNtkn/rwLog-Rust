import RwLogVerified.MemoObservation
import RwLogVerified.SearchInspect
import RwLog.Optimized.Synthesis
import RwLog.Optimized.Closure

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.SynthesisObservation

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator behavior numeral evaluationInput)
open RwLog.Optimized.Closure (groundPattern groundPattern_bind)

def pointQuery (source : Rel) (left right : GTerm) : Rel :=
  .and source (.span ⟨groundPattern left, groundPattern right, []⟩)

theorem point_pairs (P : Program) (source : Rel) (left right : GTerm) :
    P.pairs (pointQuery source left right) = P.pairs source ∩ {(left, right)} := by
  ext ⟨l, r⟩
  change ((l, r) ∈ P.pairs source ∧ (l, r) ∈ Span.denAt P.sorts.interp
      ⟨groundPattern left, groundPattern right, []⟩) ↔
    (l, r) ∈ P.pairs source ∧ (l, r) = (left, right)
  have hterm : Nonempty GTerm := ⟨.sym ""⟩
  simp [Span.denAt]

def HasUnconstrained (spans : List Span) : Prop := ∃ s ∈ spans, s.c = []

theorem unconstrained_pair_exists (M : Interp) (spans : List Span) (h : HasUnconstrained spans) :
    ∃ p, p ∈ Answer.pairs M spans := by
  obtain ⟨s, hm, hc⟩ := h
  have bound := fun _ : Nat => (Term.sym "" : GTerm)
  refine ⟨(s.l.bind bound, s.r.bind bound), ?_⟩
  simp only [Answer.pairs, Set.mem_iUnion]
  exact ⟨s, hm, bound, rfl, rfl, by simp [hc]⟩

theorem point_of_unconstrained (P : Program) (source : Rel) (left right : GTerm)
    (spans : List Span) (h : HasUnconstrained spans)
    (hsound : Answer.pairs P.sorts.interp spans ⊆ P.pairs (pointQuery source left right)) :
    (left, right) ∈ P.pairs source := by
  obtain ⟨p, hp⟩ := unconstrained_pair_exists P.sorts.interp spans h
  have hpoint := hsound hp
  rw [point_pairs] at hpoint
  rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hpoint
  exact hpoint.2 ▸ hpoint.1

theorem empty_point (P : Program) (source : Rel) (left right : GTerm)
    (h : P.pairs (pointQuery source left right) = ∅) : (left, right) ∉ P.pairs source := by
  intro hm
  have hp : (left, right) ∈ P.pairs (pointQuery source left right) := by
    rw [point_pairs]
    exact ⟨hm, rfl⟩
  rw [h] at hp
  exact hp

theorem closed_point_value {slots : Nat} {d : Demand slots} {P : Program} {source : Rel}
    (cert : SourceEvaluator d P source) (p : Syntax slots) (hp : Syntax.Allowed d.atoms d.depth p)
    (o : Observation slots) (v : Nat)
    (h : (evaluationInput p.encode o, numeral v) ∈ P.pairs source) :
    v = p.eval o := ((cert.exactEval p hp o v).mp h).symm

end RwLogVerified.SynthesisObservation
