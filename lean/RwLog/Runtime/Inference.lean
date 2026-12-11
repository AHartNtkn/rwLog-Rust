import RwLog.Optimized.Graph
import RwLog.Optimized.EpochSymbolic

namespace RwLog.Runtime.Inference

open Optimized

/-- The source calls available after a finite number of complete unfoldings. -/
def callStage (P : Program) (M : Interp) : Nat → Name → PRel
  | 0 => ⊥
  | n + 1 => P.stepAt M (callStage P M n)

private theorem span_comp_at (M : Interp) {a b out : Span} (h : a.compose b = some out) :
    out.denAt M = (a.denAt M).comp (b.denAt M) := by
  rw [Span.denAt_eq, compose_some h, Span.denAt_eq M a, Span.denAt_eq M b]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨middle, first, second, hl, hr, rfl⟩, facts⟩
    exact ⟨middle, ⟨first, hl, (union_subset_iff_coe.mp facts).1⟩,
      ⟨second, hr, (union_subset_iff_coe.mp facts).2⟩⟩
  · rintro ⟨middle, ⟨first, hl, fl⟩, ⟨second, hr, fr⟩⟩
    exact ⟨first ∪ second, ⟨middle, first, second, hl, hr, rfl⟩, union_subset_iff_coe.mpr ⟨fl, fr⟩⟩

private theorem span_meet_at (M : Interp) {a b out : Span} (h : a.meet b = some out) :
    out.denAt M = a.denAt M ∩ b.denAt M := by
  rw [Span.denAt_eq, meet_some h, Span.denAt_eq M a, Span.denAt_eq M b]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨first, second, hl, hr, rfl⟩, facts⟩
    exact ⟨⟨first, hl, (union_subset_iff_coe.mp facts).1⟩,
      ⟨second, hr, (union_subset_iff_coe.mp facts).2⟩⟩
  · rintro ⟨⟨first, hl, fl⟩, ⟨second, hr, fr⟩⟩
    exact ⟨first ∪ second, ⟨first, second, hl, hr, rfl⟩, union_subset_iff_coe.mpr ⟨fl, fr⟩⟩

/-- The complete denotation of a symbolic span is available at one source stage. -/
theorem derivesN_subset_callStage {P : Program} {q : Rel} {s : Span} {n : Nat}
    (M : Interp) (h : DerivesN P n q s) :
    s.denAt M ⊆ denoteAt M (callStage P M n) q := by
  induction h with
  | span => exact Set.Subset.rfl
  | orl _ ih => exact ih.trans Set.subset_union_left
  | orr _ ih => exact ih.trans Set.subset_union_right
  | seq _ _ hjoin hl hr =>
    rw [span_comp_at M hjoin]
    exact fun _ ⟨middle, first, second⟩ => ⟨middle, hl first, hr second⟩
  | and _ _ hjoin hl hr =>
    rw [span_meet_at M hjoin]
    exact fun _ ⟨first, second⟩ => ⟨hl first, hr second⟩
  | @conv _ _ s _ ih =>
    rw [show s.swap.denAt M = (s.denAt M).inv from Answer.den_swap (A := Span) M s]
    exact fun _ hpair => ih hpair
  | call _ ih => exact ih

/-- A finite stage covers the whole span, independently of the ground pair
used to instantiate it. -/
theorem derives_covered_by_graph_stage {P : Program} {q : Rel} {s : Span} (M : Interp)
    (derived : Derives P q s) :
    ∃ n, s.denAt M ⊆ (compileGraph q).pairsAt M (callStage P M n) := by
  obtain ⟨n, found⟩ := derived.derivesN
  exact ⟨n, by rw [compileGraph_paired]; exact derivesN_subset_callStage M found⟩

/-- The graph definition table has exactly the same finite stages as the source. -/
theorem callStage_compileDefs (P : Program) (M : Interp) (n : Nat) :
    ((compileProgramGraph P).stepAt M)^[n] ⊥ = callStage P M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', callStage, compileProgramGraph_stepAt]
    rw [compileProgramGraph_stepAt] at ih
    exact congrArg (P.stepAt M) ih

/-- A checked event trace covers a stage when one finite observation covers
every assignment at that stage, including infinite symbolic answers. -/
def CoversStages (P : Program) (q : Rel) (observed : Nat → PRel) : Prop :=
  ∀ n, ∃ fuel, (compileGraph q).pairsAt P.sorts.interp (callStage P P.sorts.interp n) ⊆ observed fuel

theorem source_span_covered {P : Program} {q : Rel} {observed : Nat → PRel}
    (coverage : CoversStages P q observed) {span : Span} (derived : Derives P q span) :
    ∃ fuel, span.denAt P.sorts.interp ⊆ observed fuel := by
  obtain ⟨stage, contained⟩ := derives_covered_by_graph_stage P.sorts.interp derived
  obtain ⟨fuel, cover⟩ := coverage stage
  exact ⟨fuel, contained.trans cover⟩

theorem emitted_union_eq_pairs {P : Program} {q : Rel} {observed : Nat → PRel}
    (sound : ∀ fuel, observed fuel ⊆ P.pairs q) (coverage : CoversStages P q observed) :
    (⋃ fuel, observed fuel) = P.pairs q := by
  ext pair
  rw [Set.mem_iUnion]
  constructor
  · exact fun ⟨fuel, member⟩ => sound fuel member
  · intro member
    obtain ⟨span, derived, member⟩ := mem_pairs_iff_derives.mp member
    obtain ⟨fuel, cover⟩ := source_span_covered coverage derived
    exact ⟨fuel, cover member⟩

theorem emitted_union_eq_epoch_reference {P : Program} {q : Rel} {observed : Nat → PRel}
    (wellFormed : P.WellFormed q) (sound : ∀ fuel, observed fuel ⊆ P.pairs q)
    (coverage : CoversStages P q observed) :
    (⋃ fuel, observed fuel) = Optimized.EpochTrace.runtime.allEmittedPairs P q := by
  rw [emitted_union_eq_pairs sound coverage, Optimized.EpochTrace.allEmittedPairs_eq_pairs wellFormed]

/-- Cover the full denotation of a span actually emitted by the pinned
runtime, with one finite observation of the compiled graph. -/
theorem epoch_span_covered {P : Program} {q : Rel} {observed : Nat → PRel}
    (coverage : CoversStages P q observed) {span : Span} {n : Nat}
    (member : span ∈ Optimized.EpochTrace.runtime.emitted (Optimized.EpochTrace.runtime.init P q) n) :
    ∃ fuel, span.denAt P.sorts.interp ⊆ observed fuel := by
  obtain ⟨sourceSpan, derived, equal⟩ := Optimized.EpochTrace.emitted_span_has_derivation member
  obtain ⟨fuel, cover⟩ := source_span_covered coverage derived
  refine ⟨fuel, ?_⟩
  rw [Span.denAt_eq, equal, ← Span.denAt_eq]
  exact cover

end RwLog.Runtime.Inference
