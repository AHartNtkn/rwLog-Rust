import RwLog.Naive.Engine
import RwLog.SpanLayer.Bridge

/-!
# Correctness of the naive evaluator

A round enumerates exactly the spans derivable at its depth. As the depth
increases, every finite derivation is reached. A closed round already
contains every derivation, which justifies the final report.
-/

namespace RwLog.Naive

theorem mem_round (P : Program) (depth : Nat) (q : Rel) (s : Span) :
    s ∈ (round P depth q).1 ↔ DerivesN P depth q s := by
  cases q with
  | zero =>
    rw [round]
    exact ⟨by simp, fun h => by cases h⟩
  | span a =>
    rw [round, List.mem_singleton]
    constructor
    · intro h
      subst s
      exact .span depth a
    · intro h
      cases h
      rfl
  | or a b =>
    rw [round]
    simp only [List.mem_append, mem_round P depth a s, mem_round P depth b s]
    exact ⟨fun h => h.elim DerivesN.orl DerivesN.orr, fun h => by
      cases h with
      | orl h => exact Or.inl h
      | orr h => exact Or.inr h⟩
  | seq a b =>
    rw [round]
    simp only [List.mem_flatMap, List.mem_filterMap,
      mem_round P depth a, mem_round P depth b]
    exact ⟨fun ⟨_, ha, _, hb, hs⟩ => .seq ha hb hs, fun h => by
      cases h with
      | seq ha hb hs => exact ⟨_, ha, _, hb, hs⟩⟩
  | and a b =>
    rw [round]
    simp only [List.mem_flatMap, List.mem_filterMap,
      mem_round P depth a, mem_round P depth b]
    exact ⟨fun ⟨_, ha, _, hb, hs⟩ => .and ha hb hs, fun h => by
      cases h with
      | and ha hb hs => exact ⟨_, ha, _, hb, hs⟩⟩
  | conv a =>
    rw [round]
    simp only [List.mem_map, mem_round P depth a]
    exact ⟨fun ⟨_, ha, hs⟩ => hs ▸ .conv ha, fun h => by
      cases h with
      | conv ha => exact ⟨_, ha, rfl⟩⟩
  | call n =>
    cases depth with
    | zero =>
      rw [round]
      exact ⟨by simp, fun h => by cases h⟩
    | succ d =>
      rw [round, mem_round P d (P.body n) s]
      exact ⟨DerivesN.call, fun h => by cases h with | call h => exact h⟩
termination_by (depth, sizeOf q)

theorem derivesN_of_closed (P : Program) (depth : Nat) (q : Rel) {s : Span}
    (closed : (round P depth q).2 = true) (h : Derives P q s) :
    DerivesN P depth q s := by
  cases h with
  | span => exact .span depth _
  | @orl a b s h =>
    simp only [round, Bool.and_eq_true] at closed
    exact .orl (derivesN_of_closed P depth a closed.1 h)
  | @orr a b s h =>
    simp only [round, Bool.and_eq_true] at closed
    exact .orr (derivesN_of_closed P depth b closed.2 h)
  | @seq a b s₁ s₂ s ha hb hc =>
    simp only [round, Bool.and_eq_true] at closed
    exact .seq (derivesN_of_closed P depth a closed.1 ha)
      (derivesN_of_closed P depth b closed.2 hb) hc
  | @and a b s₁ s₂ s ha hb hc =>
    simp only [round, Bool.and_eq_true] at closed
    exact .and (derivesN_of_closed P depth a closed.1 ha)
      (derivesN_of_closed P depth b closed.2 hb) hc
  | @conv a s h =>
    rw [round] at closed
    exact .conv (derivesN_of_closed P depth a closed h)
  | @call n s h =>
    cases depth with
    | zero => simp [round] at closed
    | succ d =>
      rw [round] at closed
      exact .call (derivesN_of_closed P d (P.body n) closed h)
termination_by (depth, sizeOf q)

private theorem run_next {P : Program} {q : Rel} {depth : Nat}
    (h : (round P depth q).2 = false) (steps : Nat) :
    runtime.run (.search P q depth) (steps + 1) =
      ((round P depth q).1 ++ (runtime.run (.search P q (depth + 1)) steps).1,
        (runtime.run (.search P q (depth + 1)) steps).2) := by
  simp [Runtime.run, runtime, step, h]

private theorem run_closed {P : Program} {q : Rel} {depth : Nat}
    (h : (round P depth q).2 = true) (steps : Nat) :
    runtime.run (.search P q depth) (steps + 2) =
      ((round P depth q).1, some (round P depth q).1) := by
  simp [Runtime.run, runtime, step, h, List.append_nil]

private theorem run_one (P : Program) (q : Rel) (depth : Nat) :
    runtime.run (.search P q depth) 1 = ((round P depth q).1, none) := by
  simp [Runtime.run, runtime, step, List.append_nil]

private theorem derives_of_emitted (P : Program) (q : Rel) (steps depth : Nat) {s : Span}
    (h : s ∈ runtime.emitted (.search P q depth) steps) : Derives P q s := by
  induction steps generalizing depth with
  | zero => simp [Runtime.emitted, Runtime.run] at h
  | succ steps ih =>
    unfold Runtime.emitted at h
    cases hc : (round P depth q).2 with
    | false =>
      rw [run_next hc, List.mem_append] at h
      exact h.elim (fun hs => ((mem_round P depth q s).1 hs).derives)
        (fun hs => ih (depth + 1) hs)
    | true =>
      have hs : s ∈ (round P depth q).1 := by
        cases steps with
        | zero => rwa [run_one] at h
        | succ steps => rwa [run_closed hc] at h
      exact ((mem_round P depth q s).1 hs).derives

private theorem emitted_of_derivesN (P : Program) (q : Rel) (extra depth : Nat) {s : Span}
    (h : DerivesN P (depth + extra) q s) :
    ∃ steps, s ∈ runtime.emitted (.search P q depth) steps := by
  induction extra generalizing depth with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Runtime.emitted, run_one]
    exact (mem_round P depth q s).2 h
  | succ extra ih =>
    cases hc : (round P depth q).2 with
    | false =>
      obtain ⟨steps, hs⟩ := ih (depth + 1) (by rwa [show depth + 1 + extra = depth + (extra + 1) by omega])
      refine ⟨steps + 1, ?_⟩
      rw [Runtime.emitted, run_next hc]
      exact List.mem_append.2 (Or.inr hs)
    | true =>
      refine ⟨1, ?_⟩
      rw [Runtime.emitted, run_one]
      exact (mem_round P depth q s).2 (derivesN_of_closed P depth q hc h.derives)

private theorem emitted_of_halts (P : Program) (q : Rel) (steps depth : Nat) {s : Span}
    (h : runtime.Halts (.search P q depth) steps) (hs : Derives P q s) :
    s ∈ runtime.emitted (.search P q depth) steps := by
  induction steps generalizing depth with
  | zero => simp [Runtime.Halts, Runtime.final, Runtime.run] at h
  | succ steps ih =>
    unfold Runtime.Halts Runtime.final at h
    unfold Runtime.emitted
    cases hc : (round P depth q).2 with
    | false =>
      rw [run_next hc] at h ⊢
      exact List.mem_append.2 (Or.inr (ih (depth + 1) h))
    | true =>
      cases steps with
      | zero => simp [run_one] at h
      | succ steps =>
        rw [run_closed hc]
        exact (mem_round P depth q s).2 (derivesN_of_closed P depth q hc hs)

private theorem halts_of_closed (P : Program) (q : Rel) (extra depth : Nat)
    (h : (round P (depth + extra) q).2 = true) :
    ∃ steps, runtime.Halts (.search P q depth) steps := by
  induction extra generalizing depth with
  | zero =>
    refine ⟨2, ?_⟩
    unfold Runtime.Halts Runtime.final
    rw [run_closed (by simpa only [Nat.add_zero] using h) 0]
    rfl
  | succ extra ih =>
    cases hc : (round P depth q).2 with
    | false =>
      obtain ⟨steps, hs⟩ := ih (depth + 1) (by rwa [show depth + 1 + extra = depth + (extra + 1) by omega])
      exact ⟨steps + 1, by simpa [Runtime.Halts, Runtime.final, run_next hc] using hs⟩
    | true =>
      refine ⟨2, ?_⟩
      unfold Runtime.Halts Runtime.final
      rw [run_closed hc 0]
      rfl

/-- If a finite depth suffices to explore every call, the runtime halts. -/
theorem terminates_of_closed {P : Program} {q : Rel} {depth : Nat}
    (h : (round P depth q).2 = true) : runtime.Terminates P q :=
  halts_of_closed P q depth 0 (by simpa using h)

private theorem mem_pairs_iff {P : Program} {q : Rel} {p : GTerm × GTerm} :
    p ∈ P.pairs q ↔ ∃ s, Derives P q s ∧ p ∈ s.denAt P.sorts.interp := by
  cases p
  simp only [ProgramOf.pairs, ProgramOf.semAt_eq, sem_eq_derivable, Span.denAt_eq, GRel.at]
  constructor
  · rintro ⟨S, h, hS⟩
    obtain ⟨s, hs, hmem⟩ := mem_derivable.1 h
    exact ⟨s, hs, S, hmem, hS⟩
  · rintro ⟨s, hs, S, h, hS⟩
    exact ⟨S, mem_derivable.2 ⟨s, hs, h⟩, hS⟩

theorem sound : runtime.Sound := by
  intro P q _ steps s h p hp
  exact mem_pairs_iff.2 ⟨s, derives_of_emitted P q steps 0 h, hp⟩

theorem complete : runtime.Complete := by
  intro P q _ s h
  obtain ⟨depth, hd⟩ := h.derivesN
  obtain ⟨steps, hs⟩ := emitted_of_derivesN P q depth 0 (by simpa using hd)
  exact Or.inr ⟨steps, s, hs, Set.Subset.rfl⟩

theorem honest_exhaustion : runtime.HonestExhaustion := by
  intro P q hw steps h
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨s, hs, hden⟩ := mem_pairs_iff.1 hp
    exact ⟨s, emitted_of_halts P q steps 0 h hs, hden⟩
  · rintro ⟨s, hs, hden⟩
    exact sound P q hw steps s hs hden

end RwLog.Naive
