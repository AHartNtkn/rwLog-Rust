import RwLog.Optimized.EpochTrace

/-!
# Reference observations in the fixed sort interpretation

The epoch-1 derivation rules are transported along the explicit constructor
translation. The rechecked pinned evaluator laws are instantiated at the
current program's sort interpretation, translated to the reference syntax.
-/

namespace RwLog.Epoch1

open RwLog.Optimized

namespace Reference

/-- The span derivation relation from `SpanLayer/Derives.lean` at the reference commit. -/
inductive Derives (P : Program) : Rel → Span → Prop
  | span (s : Span) : Derives P (.span s) s
  | orl {a b s} : Derives P a s → Derives P (.or a b) s
  | orr {a b s} : Derives P b s → Derives P (.or a b) s
  | seq {a b s₁ s₂ s} : Derives P a s₁ → Derives P b s₂ → s₁.compose s₂ = some s →
      Derives P (.seq a b) s
  | and {a b s₁ s₂ s} : Derives P a s₁ → Derives P b s₂ → s₁.meet s₂ = some s →
      Derives P (.and a b) s
  | conv {a s} : Derives P a s → Derives P (.conv a) s.swap
  | call {n s} : Derives P (P.body n) s → Derives P (.call n) s

private def toSourceRel : Rel → RwLog.Rel
  | .zero => .zero
  | .span s => .span s.toSource
  | .or a b => .or (toSourceRel a) (toSourceRel b)
  | .and a b => .and (toSourceRel a) (toSourceRel b)
  | .seq a b => .seq (toSourceRel a) (toSourceRel b)
  | .conv a => .conv (toSourceRel a)
  | .call n => .call n

@[simp] private theorem toSource_ofRel (q : RwLog.Rel) :
    toSourceRel (ofRel q) = q := by
  induction q <;> simp_all [ofRel, toSourceRel]

@[simp] private theorem toSource_body (P : RwLog.Program) (n : Name) :
    toSourceRel ((ofProgram P).body n) = P.body n := by
  simp

private theorem compose_toSource {a b s : Span} (h : a.compose b = some s) :
    a.toSource.compose b.toSource = some s.toSource := by
  simpa only [Span.compose, Option.map_map, Function.comp_def, Span.toSource_ofSource,
    Option.map_some, Option.map_id_apply'] using congrArg (Option.map Span.toSource) h

private theorem meet_toSource {a b s : Span} (h : a.meet b = some s) :
    a.toSource.meet b.toSource = some s.toSource := by
  simpa only [Span.meet, Option.map_map, Function.comp_def, Span.toSource_ofSource,
    Option.map_some, Option.map_id_apply'] using congrArg (Option.map Span.toSource) h

theorem derives_ofSource {P : RwLog.Program} {q : RwLog.Rel} {s : RwLog.Span}
    (h : RwLog.Derives P q s) : Derives (ofProgram P) (ofRel q) (Span.ofSource s) := by
  induction h with
  | span s => exact .span _
  | orl _ ih => exact .orl ih
  | orr _ ih => exact .orr ih
  | seq _ _ hj ih₁ ih₂ => exact .seq ih₁ ih₂ (by simp only [Span.compose_ofSource, hj, Option.map_some])
  | and _ _ hj ih₁ ih₂ => exact .and ih₁ ih₂ (by simp only [Span.meet_ofSource, hj, Option.map_some])
  | conv _ ih => exact .conv ih
  | call _ ih => exact .call (by simpa only [body_ofProgram] using ih)

private theorem derives_toSource {P : RwLog.Program} {q : Rel} {s : Span}
    (h : Derives (ofProgram P) q s) : RwLog.Derives P (toSourceRel q) s.toSource := by
  induction h with
  | span s => exact .span _
  | orl _ ih => exact .orl ih
  | orr _ ih => exact .orr ih
  | seq _ _ hj ih₁ ih₂ => exact .seq ih₁ ih₂ (compose_toSource hj)
  | and _ _ hj ih₁ ih₂ => exact .and ih₁ ih₂ (meet_toSource hj)
  | conv _ ih => exact .conv ih
  | call _ ih => exact .call (by simpa only [toSource_body] using ih)

@[simp] theorem derives_ofRel_iff {P : RwLog.Program} {q : RwLog.Rel} {s : RwLog.Span} :
    Derives (ofProgram P) (ofRel q) (Span.ofSource s) ↔ RwLog.Derives P q s :=
  ⟨fun h => by simpa only [toSource_ofRel, Span.toSource_ofSource] using derives_toSource h,
    derives_ofSource⟩

/-- The exact interpretation used for all historical observations of a current program. -/
abbrev fixedInterp (P : RwLog.Program) : Interp := ofInterp P.sorts.interp

theorem fixedModel (P : RwLog.Program) : (ofProgram P).theory.Model (fixedInterp P) :=
  ofProgram_model P _

/-- The finite union of the pairs emitted up to the historical step bound. -/
def emittedPairs (P : RwLog.Program) (q : RwLog.Rel) (n : Nat) : PRel :=
  ⋃ a ∈ runtime.emitted (runtime.init (ofProgram P) (ofRel q)) n, a.denAt (fixedInterp P)

theorem emittedPairs_eq_ofPairs (P : RwLog.Program) (q : RwLog.Rel) (n : Nat) :
    emittedPairs P q n = ofPairs (EpochTrace.runtime.emittedPairs P q n) := by
  unfold emittedPairs
  rw [EpochTrace.emitted_map]
  ext p
  simp only [Set.mem_iUnion, List.mem_map, RwLog.Runtime.emittedPairs, Answer.pairs, ofPairs]
  constructor
  · rintro ⟨a, ⟨s, hs, rfl⟩, hp⟩
    rw [denAt_ofSpan] at hp
    exact ⟨s, hs, hp⟩
  · rintro ⟨s, hs, hp⟩
    refine ⟨Span.ofSource s, ⟨s, hs, rfl⟩, ?_⟩
    rw [denAt_ofSpan]
    exact hp

theorem sound_fixed {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q) (n : Nat) :
    emittedPairs P q n ⊆ (ofProgram P).semAt (fixedInterp P) (ofRel q) := by
  rw [emittedPairs_eq_ofPairs, semAt_ofProgram]
  exact ofPairs_mono (EpochTrace.runtime.emittedPairs_subset EpochTrace.sound hw n)

theorem derivation_coverage_fixed {P : RwLog.Program} {q : RwLog.Rel} {s : RwLog.Span}
    (hw : P.WellFormed q) (hs : Derives (ofProgram P) (ofRel q) (Span.ofSource s)) :
    ∃ n, (Span.ofSource s).denAt (fixedInterp P) ⊆ emittedPairs P q n := by
  obtain ⟨n, hn⟩ := EpochTrace.coversDerivable P q hw s (derives_ofRel_iff.1 hs)
  exact ⟨n, by rw [denAt_ofSpan, emittedPairs_eq_ofPairs]; exact ofPairs_mono hn⟩

theorem point_complete_fixed {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q)
    {p : GTerm × GTerm} (hp : p ∈ (ofProgram P).semAt (fixedInterp P) (ofRel q)) :
    ∃ n, p ∈ emittedPairs P q n := by
  rw [semAt_ofProgram] at hp
  obtain ⟨n, hn⟩ := EpochTrace.runtime.eventually_emits_pair EpochTrace.coversDerivable hw hp
  exact ⟨n, by rw [emittedPairs_eq_ofPairs]; exact hn⟩

theorem allEmittedPairs_eq_fixed {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q) :
    (⋃ n, emittedPairs P q n) = (ofProgram P).semAt (fixedInterp P) (ofRel q) := by
  ext p
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ => sound_fixed hw n hn, point_complete_fixed hw⟩

theorem honest_completion_fixed {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q)
    {n : Nat} (hh : runtime.Halts (runtime.init (ofProgram P) (ofRel q)) n) :
    emittedPairs P q n = (ofProgram P).semAt (fixedInterp P) (ofRel q) := by
  rw [emittedPairs_eq_ofPairs, semAt_ofProgram]
  exact congrArg ofPairs ((EpochTrace.honestExhaustion P q hw n ((EpochTrace.halts_iff P q n).1 hh)).symm)

theorem direct_equivalence (R : RwLog.Runtime) (hs : R.Sound) (hc : R.CoversDerivable)
    {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q) :
    ofPairs (R.allEmittedPairs P q) = ⋃ n, emittedPairs P q n := by
  rw [R.allEmittedPairs_eq hs hc hw, allEmittedPairs_eq_fixed hw, semAt_ofProgram]
  rfl

end Reference

end RwLog.Epoch1
