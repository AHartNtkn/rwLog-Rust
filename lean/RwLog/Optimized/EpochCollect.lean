import RwLog.Optimized.EpochNormalize

/-!
# Collecting spans from epoch-1 products

Even an open round emits only its singleton span products. Every other
product contains a residual call and includes no disjunction, so that
product derives no span without further unfolding.
-/

namespace RwLog.Optimized.EpochNormalize

private def UnionFree : Rel → Prop
  | .or .. => False
  | .seq a b | .and a b => UnionFree a ∧ UnionFree b
  | .conv a => UnionFree a
  | _ => True

private theorem toRel_unionFree (p : List Rel) (h : ∀ f ∈ p, UnionFree f) :
    UnionFree (toRel p) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    have ha := h a (List.mem_cons_self ..)
    have hp := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    cases p with
    | nil => exact ha
    | cons b p => exact ⟨ha, hp⟩

private theorem joinSeq_unionFree {p q r : List Rel}
    (h : joinSeq p q = some r) (left : ∀ f ∈ p, UnionFree f)
    (right : ∀ f ∈ q, UnionFree f) : ∀ f ∈ r, UnionFree f := by
  unfold joinSeq at h
  split at h
  · rename_i a b q' hl
    obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 h
    intro f hf
    simp only [List.mem_append, List.mem_cons] at hf
    rcases hf with hf | rfl | hf
    · exact left f (List.dropLast_subset _ hf)
    · trivial
    · exact right f (List.mem_cons_of_mem _ hf)
  · cases h
    intro f hf
    exact (List.mem_append.1 hf).elim (left f) (right f)

private theorem mkAnd_unionFree {p q r : List Rel}
    (h : mkAnd p q = some r) (left : ∀ f ∈ p, UnionFree f)
    (right : ∀ f ∈ q, UnionFree f) : ∀ f ∈ r, UnionFree f := by
  unfold mkAnd at h
  split at h
  · obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 h
    intro f hf
    obtain rfl := List.mem_singleton.1 hf
    trivial
  · cases h
    intro f hf
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨toRel_unionFree p left, toRel_unionFree q right⟩

private theorem norm_unionFree (neg : Bool) (q : Rel) (p : List Rel)
    (hm : p ∈ norm neg q) : ∀ f ∈ p, UnionFree f := by
  induction q generalizing neg p with
  | zero => simp [norm] at hm
  | span s =>
    simp only [norm, List.mem_singleton] at hm
    subst p
    intro f hf
    obtain rfl := List.mem_singleton.1 hf
    trivial
  | or a b ihA ihB =>
    simp only [norm, List.mem_append] at hm
    exact hm.elim (ihA neg p) (ihB neg p)
  | and a b ihA ihB =>
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨p', hp, q', hq, hr⟩ := hm
    exact mkAnd_unionFree hr (ihA _ _ hp) (ihB _ _ hq)
  | seq a b ihA ihB =>
    cases neg with
    | false =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
      obtain ⟨p', hp, q', hq, hr⟩ := hm
      exact joinSeq_unionFree hr (ihA _ _ hp) (ihB _ _ hq)
    | true =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
      obtain ⟨p', hp, q', hq, hr⟩ := hm
      exact joinSeq_unionFree hr (ihB _ _ hp) (ihA _ _ hq)
  | conv a ih => exact ih (!neg) p hm
  | call n =>
    simp only [norm, List.mem_singleton] at hm
    subst p
    intro f hf
    obtain rfl := List.mem_singleton.1 hf
    cases neg <;> trivial

private theorem calls_eq_nil_of_derivs {q : Rel} {s : Span} (hf : UnionFree q)
    (hs : s ∈ derivs q) : q.calls = [] := by
  induction q generalizing s with
  | zero => simp [derivs] at hs
  | span _ => rfl
  | or _ _ _ _ => exact False.elim hf
  | and a b ihA ihB =>
    simp only [derivs, List.mem_flatMap, List.mem_filterMap] at hs
    obtain ⟨sa, ha, sb, hb, _⟩ := hs
    simp only [RelOf.calls, List.append_eq_nil_iff]
    exact ⟨ihA hf.1 ha, ihB hf.2 hb⟩
  | seq a b ihA ihB =>
    simp only [derivs, List.mem_flatMap, List.mem_filterMap] at hs
    obtain ⟨sa, ha, sb, hb, _⟩ := hs
    simp only [RelOf.calls, List.append_eq_nil_iff]
    exact ⟨ihA hf.1 ha, ihB hf.2 hb⟩
  | conv a ih =>
    obtain ⟨s', hs', _⟩ := List.mem_map.1 hs
    exact ih hf hs'
  | call _ => simp [derivs] at hs

/-- Only singleton span products can emit at this depth. -/
def productSpan : List Rel → Option Span
  | [.span s] => some s
  | _ => none

private theorem derivs_toRel_eq {neg : Bool} {q : Rel} {p : List Rel}
    (hm : p ∈ norm neg q) : derivs (toRel p) = (productSpan p).toList := by
  cases hd : derivs (toRel p) with
  | nil =>
    cases hs : productSpan p with
    | none => rfl
    | some s =>
      have hp : p = [.span s] := by
        unfold productSpan at hs
        split at hs
        · rename_i s'
          injection hs with h
          subst s'
          rfl
        · contradiction
      simp [hp, toRel, derivs] at hd
  | cons s rest =>
    have hs : s ∈ derivs (toRel p) := by simp [hd]
    have hc := calls_eq_nil_of_derivs (toRel_unionFree p (norm_unionFree neg q p hm)) hs
    obtain ⟨a, rfl⟩ := norm_closed_product neg q p hm hc
    simpa [toRel, derivs, productSpan] using hd.symm

/-- Filtering singleton spans reproduces all pinned emissions even in open rounds. -/
theorem filterProductSpans_eq_roundSpans (P : Program) (q : Rel) (k : Nat) :
    (products P q k).filterMap productSpan = roundSpans P q k := by
  unfold roundSpans
  have h (p : List Rel) (hp : p ∈ products P q k) :=
    derivs_toRel_eq (neg := false) (q := unfoldN P k q) hp
  generalize products P q k = ps at h ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have hrest := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [List.flatMap_cons, hp, ← hrest]
    cases hs : productSpan p <;> simp [hs]

/-- A normalized round is final exactly when every product is an emitting singleton. -/
theorem allProductSpan_isSome_eq_roundFinal (P : Program) (q : Rel) (k : Nat) :
    (products P q k).all (fun p => (productSpan p).isSome) = roundFinal P q k := by
  rw [Bool.eq_iff_iff, List.all_eq_true, roundFinal_iff]
  constructor
  · intro h p hp
    have hs := h p hp
    unfold productSpan at hs
    split at hs
    · rfl
    · contradiction
  · intro h p hp
    obtain ⟨s, rfl⟩ := norm_closed_product false (unfoldN P k q) p hp (h p hp)
    rfl

/-- A boundary join can recurse down the left chain and reattach its prefix. -/
theorem joinSeq_prepend (x : Rel) {left : List Rel} (hne : left ≠ []) (right : List Rel) :
    joinSeq (x :: left) right = (joinSeq left right).map (List.cons x) := by
  unfold joinSeq
  simp only [List.getLast?_cons_of_ne_nil hne, List.dropLast_cons_of_ne_nil hne, List.cons_append]
  cases last : left.getLast? with
  | none => rfl
  | some lastTerm =>
    cases right with
    | nil => cases lastTerm <;> rfl
    | cons y ys =>
      cases lastTerm <;> cases y <;> simp [Option.map_map, Function.comp_def]

/-- Read the singleton spans and the final flag in one traversal of the products. -/
def collect : List (List Rel) → List Span × Bool
  | [] => ([], true)
  | chain :: chains =>
    let (answers, closed) := collect chains
    match productSpan chain with
    | some s => (s :: answers, closed)
    | none => (answers, false)

theorem collect_eq (products : List (List Rel)) :
    collect products =
      (products.filterMap productSpan, products.all fun p => (productSpan p).isSome) := by
  induction products with
  | nil => rfl
  | cons chain chains ih =>
    cases h : productSpan chain <;> simp [collect, ih, h]

/-- Fused normalization and collection return exactly the pinned round output. -/
theorem collect_normalize_eq_round (P : Program) (q : Rel) (k : Nat) :
    collect (normalize P k false q) = (roundSpans P q k, roundFinal P q k) := by
  rw [normalize_products, collect_eq, filterProductSpans_eq_roundSpans, allProductSpan_isSome_eq_roundFinal]

end RwLog.Optimized.EpochNormalize
