import RwLogVerified.SynthesisBuckets
import RwlogCore.Funs

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisStep

open RwLog.Optimized.Synthesis (Bucket Table Provenance Syntax Observation Demand SourceEvaluator behavior
  behavior_add evaluationInput numeral)
open RwLogVerified.SynthesisBuckets (RawBucket Node Span signature PackedAt TableAt BucketAt groupModel group_exact)

abbrev Error := synthesis_step.Error

def pairBucket {slots : Nat} (left right : Bucket slots) : Bucket slots :=
  ⟨List.zipWith Nat.add left.results right.results, .add left.programs right.programs⟩

def constructorRows {slots : Nat} (left right : Table slots) : Table slots :=
  left.flatMap fun l => right.map (pairBucket l)

theorem constructor_realizes {slots : Nat} (left right : Table slots) (key : List Nat) (p : Syntax slots) :
    (constructorRows left right).Realizes key p ↔
      ∃ kl kr a b, left.Realizes kl a ∧ right.Realizes kr b ∧ key = List.zipWith Nat.add kl kr ∧ p = .add a b := by
  unfold constructorRows Table.Realizes Bucket.Realizes
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨left, hL, right, hR, rfl⟩, hk, l, r, hl, hr, hp⟩
    exact ⟨left.results, right.results, l, r, ⟨left, hL, rfl, hl⟩, ⟨right, hR, rfl, hr⟩, hk, hp⟩
  · rintro ⟨kl, kr, l, r, ⟨left, hL, rfl, hl⟩, ⟨right, hR, rfl, hr⟩, hk, hp⟩
    exact ⟨pairBucket left right, ⟨left, hL, right, hR, rfl⟩, hk, l, r, hl, hr, hp⟩

def Constructed {slots : Nat} (left right : Syntax slots → Prop) (p : Syntax slots) : Prop :=
  ∃ a b, left a ∧ right b ∧ p = .add a b

theorem constructor_exact {slots : Nat} {left right : Table slots} {observations : List (Observation slots)}
    {L R : Syntax slots → Prop} (hl : left.Exact observations L) (hr : right.Exact observations R) :
    (groupModel (constructorRows left right)).Exact observations (Constructed L R) := by
  apply group_exact
  intro key p
  rw [constructor_realizes]
  constructor
  · rintro ⟨kl, kr, a, b, ha, hb, hk, rfl⟩
    obtain ⟨hL, rfl⟩ := (hl _ _).mp ha
    obtain ⟨hR, rfl⟩ := (hr _ _).mp hb
    exact ⟨⟨a, b, hL, hR, rfl⟩, hk.trans (behavior_add _ _ _).symm⟩
  · rintro ⟨⟨a, b, ha, hb, rfl⟩, hk⟩
    exact ⟨_, _, a, b, (hl _ _).mpr ⟨ha, rfl⟩, (hr _ _).mpr ⟨hb, rfl⟩,
      hk.trans (behavior_add _ _ _), rfl⟩

/-- Check the entire result vector at the source relation's observation
arguments. A signature is meaningful for the complete allowed program. -/
theorem constructor_source_exact {slots : Nat}
    {left right : Table slots} {observations : List (Observation slots)} {L R : Syntax slots → Prop}
    (hl : left.Exact observations L) (hr : right.Exact observations R)
    {d : Demand slots} {P : RwLog.Program} {q : RwLog.Rel}
    (source : SourceEvaluator d P q) (allowed : ∀ p, Constructed L R p → Syntax.Allowed d.atoms d.depth p)
    (key : List Nat) (p : Syntax slots) :
    (groupModel (constructorRows left right)).Realizes key p ↔ Constructed L R p ∧
      List.Forall₂ (fun o result => (evaluationInput p.encode o, numeral result) ∈ P.pairs q) observations key := by
  rw [constructor_exact hl hr]
  clear hl hr
  constructor
  · rintro ⟨hp, rfl⟩
    have hs := source.exactEval p (allowed p hp)
    induction observations with
    | nil => exact ⟨hp, .nil⟩
    | cons o observations ih =>
      exact ⟨hp, .cons ((hs o _).mpr rfl) (ih.2)⟩
  · rintro ⟨hp, hkeys⟩
    have hs := source.exactEval p (allowed p hp)
    refine ⟨hp, ?_⟩
    induction hkeys with
    | nil => rfl
    | cons h _ ih =>
      simp only [behavior, List.map_cons, List.cons.injEq]
      exact ⟨(hs _ _).mp h |>.symm, ih⟩

theorem span_after_append {values more : List U128} {start width : Nat}
    (h : Span values start width) : Span (values ++ more) start width := by
  unfold Span at *
  simp only [List.length_append]
  omega

theorem signature_append {values more : List U128} {start width : Nat}
    (h : Span values start width) : signature (values ++ more) start width = signature values start width := by
  unfold Span at h
  have hs : start ≤ values.length := by omega
  have hw : width ≤ (values.drop start).length := by simp; omega
  unfold signature
  rw [List.drop_append_of_le_length hs, List.take_append_of_le_length hw]

theorem bucket_extend {slots width : Nat} {nodes moreNodes : List Node} {values moreValues : List U128}
    {raw : RawBucket} {model : Bucket slots} (h : BucketAt nodes values width raw model) :
    BucketAt (nodes ++ moreNodes) (values ++ moreValues) width raw model :=
  ⟨span_after_append h.span, h.key.trans (signature_append h.span).symm, h.programs.extend moreNodes⟩

theorem table_extend {slots width : Nat} {nodes moreNodes : List Node} {values moreValues : List U128}
    {raw : List RawBucket} {model : Table slots} (h : TableAt nodes values width raw model) :
    TableAt (nodes ++ moreNodes) (values ++ moreValues) width raw model := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (bucket_extend h) ih

def sumVector (values : List U128) (left right width : Nat) : List Nat :=
  List.zipWith Nat.add (signature values left width) (signature values right width)

private theorem signature_length (values : List U128) (start width : Nat) (h : Span values start width) :
    (signature values start width).length = width := by
  unfold Span at h
  simp [signature, Nat.min_eq_left (show width ≤ values.length - start by omega)]

theorem sumVector_length (values : List U128) (left right width : Nat)
    (hl : Span values left width) (hr : Span values right width) :
    (sumVector values left right width).length = width := by
  simp [sumVector, signature_length values left width hl, signature_length values right width hr]

theorem sumVector_at {values : List U128} {left right width i : Nat} {a b : U128}
    (hi : i < width) (ha : values[left+i]? = some a) (hb : values[right+i]? = some b) :
    (sumVector values left right width)[i]? = some (a.val + b.val) := by
  simp [sumVector, signature, List.getElem?_zipWith, List.getElem?_drop, hi, ha, hb]

end RwLogVerified.SynthesisStep
