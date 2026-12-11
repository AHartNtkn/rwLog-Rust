import RwLogVerified.SynthesisCheckpoint.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.SynthesisCheckpoint

open RwLog.Optimized.Synthesis (Example Provenance Syntax Demand Satisfies SourceSatisfies behavior exampleInputs exampleOutputs
  satisfies_iff_behavior satisfies_append)
open RwLog.Optimized.SynthesisIndex (Index index_exact)
open SynthesisBatch (Event Plan PlanAt packed call)

variable {nm : Option Nat → Sym}

def decisions (accept : Bool) : Event → Option Nat
  | .Accepted w => if accept then some w.ordinal.val else none
  | .Refuted w _ => if accept then none else some w.ordinal.val
  | .Pending _ | .Done => none

def fits {slots : Nat} (accept : Bool) (examples : List (Example slots)) (p : Syntax slots) : Prop :=
  if accept then Satisfies examples p else ¬Satisfies examples p

def classified {slots : Nat} (accept : Bool) (grammar : Provenance slots)
    (examples : List (Example slots)) (ordinal : Nat) : Prop :=
  ∃ p, (packed grammar).read ordinal = some p ∧ fits accept examples p

private theorem classified_iff {slots : Nat} {grammar : Provenance slots} {examples : List (Example slots)}
    {ordinal : Nat} {p : Syntax slots} (accept : Bool)
    (hread : (packed grammar).read ordinal = some p) :
    classified accept grammar examples ordinal ↔ fits accept examples p := by
  constructor
  · rintro ⟨q, hq, hqfit⟩
    have he := Option.some.inj (hq.symm.trans hread)
    rwa [he] at hqfit
  · exact fun h => ⟨p, hread, h⟩

private theorem DecisionAt.partition {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {event : Event} {ordinal i : Nat}
    (h : DecisionAt nm arena plan grammar examples event ordinal) (accept : Bool) :
    decisions accept event = some i ↔ i = ordinal ∧ classified accept grammar examples i := by
  cases event with
  | Done | Pending _ => exact False.elim h
  | Accepted w =>
    obtain ⟨hi, p, hp, hs⟩ := h
    have hread : (packed grammar).read ordinal = some p := by
      rw [← hi]
      exact hp.read
    cases accept with
    | false =>
      constructor
      · intro hn
        change (none : Option Nat) = some i at hn
        contradiction
      · rintro ⟨rfl, hc⟩
        exact False.elim (((classified_iff false hread).mp hc) hs)
    | true =>
      simp only [decisions, ite_true, hi, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, (classified_iff true hread).mpr hs⟩
      · exact fun hp => hp.1.symm
  | Refuted w position =>
    obtain ⟨hi, p, e, hp, hget, _, hne⟩ := h
    have hread : (packed grammar).read ordinal = some p := by
      rw [← hi]
      exact hp.read
    have hs : ¬Satisfies examples p := fun h => hne (h e (List.mem_of_getElem? hget))
    cases accept with
    | true =>
      constructor
      · intro hn
        change (none : Option Nat) = some i at hn
        contradiction
      · rintro ⟨rfl, hc⟩
        exact False.elim (hs ((classified_iff true hread).mp hc))
    | false =>
      simp only [decisions, Bool.false_eq_true, ite_false, hi, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, (classified_iff false hread).mpr hs⟩
      · exact fun hp => hp.1.symm

private theorem partition_rows {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {rows : List Event} {ordinals : List Nat}
    (h : List.Forall₂ (DecisionAt nm arena plan grammar examples) rows ordinals) (accept : Bool) (i : Nat) :
    i ∈ rows.filterMap (decisions accept) ↔ i ∈ ordinals ∧ classified accept grammar examples i := by
  induction h with
  | nil => simp only [List.filterMap_nil, List.not_mem_nil, false_and]
  | @cons row ordinal rest targets hrow _ ih =>
    have he : i ∈ (row :: rest).filterMap (decisions accept) ↔
        decisions accept row = some i ∨ i ∈ rest.filterMap (decisions accept) := by
      cases hd : decisions accept row <;> simp [hd, eq_comm]
    rw [he, hrow.partition accept, ih, List.mem_cons, or_and_right]

/-- Each polarity is exact in the interval. Numeric positions refer to the
original packed root even if several positions denote the same syntax. -/
theorem IntervalAt.partition {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {events : List Event} {first next : Nat}
    (h : IntervalAt nm arena plan grammar examples first next events) (accept : Bool) (i : Nat) :
    i ∈ events.filterMap (decisions accept) ↔ first ≤ i ∧ i < next ∧ classified accept grammar examples i := by
  rw [partition_rows h.rows accept i, List.mem_range']
  constructor
  · rintro ⟨⟨offset, hbound, hi⟩, hp⟩
    simp only [Nat.one_mul] at hi
    exact ⟨by omega, by omega, hp⟩
  · rintro ⟨hfirst, hlast, hp⟩
    exact ⟨⟨i - first, by omega, by simp [Nat.add_sub_of_le hfirst]⟩, hp⟩

theorem IntervalAt.source_partition {slots cap : Nat} {names : Nat → Name} {P : Program}
    {d : Demand slots} {model : List (Index slots)} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {events : List Event} {first next : Nat}
    (h : IntervalAt nm arena plan grammar examples first next events)
    (hplan : PlanAt nm names P d cap model grammar examples plan) (accept : Bool) (i : Nat) :
    i ∈ events.filterMap (decisions accept) ↔ first ≤ i ∧ i < next ∧
      ∃ p, (packed grammar).read i = some p ∧
        if accept then SourceSatisfies P (call names plan) examples p.encode
        else ¬SourceSatisfies P (call names plan) examples p.encode := by
  have hfit (p : Syntax slots) (hread : (packed grammar).read i = some p) :
      fits accept examples p ↔
        if accept then SourceSatisfies P (call names plan) examples p.encode
        else ¬SourceSatisfies P (call names plan) examples p.encode := by
    have hallowed := hplan.allowed p (((index_exact grammar).2 p).mp ⟨i, hread⟩)
    have hsource : Satisfies examples p ↔ SourceSatisfies P (call names plan) examples p.encode := by
      constructor
      · intro hs e he
        exact (hplan.evaluator.exactEval p hallowed e.observation e.expected).mpr (hs e he)
      · intro hs e he
        exact (hplan.evaluator.exactEval p hallowed e.observation e.expected).mp (hs e he)
    unfold fits
    rw [hsource]
  rw [h.partition accept i]
  constructor
  · rintro ⟨hfirst, hnext, p, hread, hs⟩
    exact ⟨hfirst, hnext, p, hread, (hfit p hread).mp hs⟩
  · rintro ⟨hfirst, hnext, p, hread, hs⟩
    exact ⟨hfirst, hnext, p, hread, (hfit p hread).mpr hs⟩

/-- A subsequent drain carries the same packed syntax ordinals. The old term
handles remain represented in the extended arena, and adjacent chunks
partition the full interval together. -/
theorem resumed_partition {slots : Nat} {before after : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {first last : Chunk}
    (h₁ : ChunkAt nm before plan grammar examples first)
    (h₂ : ChunkAt nm after plan grammar examples last)
    (he : Extends before after) (hcursor : first.next = last.first) (accept : Bool) (ordinal : Nat) :
    ordinal ∈ (first.events.val ++ last.events.val).filterMap (decisions accept) ↔
      first.first.val ≤ ordinal ∧ ordinal < last.next.val ∧ classified accept grammar examples ordinal := by
  have earlier := h₁.extends he
  rw [hcursor] at earlier
  exact (earlier.append h₂).partition accept ordinal

/-- Adjacent drains can be linked after transporting each chunk to the
final arena. Their source records remain in original ordinal order. -/
inductive ChunksAt {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store) (plan : Plan)
    (grammar : Provenance slots) (examples : List (Example slots)) : Nat → List Chunk → Nat → Prop where
  | nil (ordinal : Nat) : ChunksAt nm arena plan grammar examples ordinal [] ordinal
  | cons {chunk : Chunk} {remaining : List Chunk} {last : Nat} :
      ChunkAt nm arena plan grammar examples chunk →
      ChunksAt nm arena plan grammar examples chunk.next.val remaining last →
      ChunksAt nm arena plan grammar examples chunk.first.val (chunk :: remaining) last

theorem ChunksAt.interval {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {first last : Nat} {chunks : List Chunk}
    (h : ChunksAt nm arena plan grammar examples first chunks last) :
    IntervalAt nm arena plan grammar examples first last (chunks.flatMap fun chunk => chunk.events.val) := by
  induction h with
  | nil ordinal => exact IntervalAt.empty arena plan grammar examples ordinal
  | cons h₁ _ ih => exact h₁.append ih

theorem ChunksAt.partition {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {first last : Nat} {chunks : List Chunk}
    (h : ChunksAt nm arena plan grammar examples first chunks last) (accept : Bool) (i : Nat) :
    i ∈ (chunks.flatMap fun chunk => chunk.events.val).filterMap (decisions accept) ↔
      first ≤ i ∧ i < last ∧ classified accept grammar examples i :=
  h.interval.partition accept i

/-- Every accepted syntax shares the exact earlier expected vector. A suffix
is sufficient to refine it because its earlier coordinates are certified. -/
theorem accepted_checked_vector {slots : Nat} {arena : store.Store} {plan : Plan}
    {grammar : Provenance slots} {examples : List (Example slots)} {events : List Event} {first next i : Nat}
    (h : IntervalAt nm arena plan grammar examples first next events)
    (hi : i ∈ events.filterMap (decisions true)) :
    ∃ p, (packed grammar).read i = some p ∧ behavior (exampleInputs examples) p = exampleOutputs examples ∧
      ∀ added, Satisfies (examples ++ added) p ↔ Satisfies added p := by
  obtain ⟨_, _, p, hread, hfit⟩ := (h.partition true i).mp hi
  have hs : Satisfies examples p := hfit
  refine ⟨p, hread, (satisfies_iff_behavior examples p).mp hs, fun added => ?_⟩
  rw [satisfies_append]
  exact ⟨And.right, fun h => ⟨hs, h⟩⟩

end RwLogVerified.SynthesisCheckpoint
