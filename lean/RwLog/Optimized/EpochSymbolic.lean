import RwLog.Optimized.EpochCollect
import RwLog.Optimized.EpochLaws

/-!
# Symbolic coverage of emitted epoch-1 spans

Every emitted reference span has the triple denotation of one source
derivation. This transports symbolic coverage to a runtime that covers
source derivations, even when an emitted span denotes infinitely many pairs.
-/

namespace RwLog.Optimized.EpochTrace

open EpochNormalize

private theorem calls_toRel (p : List Rel) : (toRel p).calls = p.flatMap RelOf.calls := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [toRel]
    | cons b rest =>
      change a.calls ++ (toRel (b :: rest)).calls = a.calls ++ ((b :: rest).flatMap RelOf.calls)
      rw [ih]

private theorem joinSeq_inputs_closed {p q : List Rel} {s : Span} (h : joinSeq p q = some [.span s]) :
    (toRel p).calls = [] ∧ (toRel q).calls = [] := by
  unfold joinSeq at h
  split at h
  · rename_i a b rest hl
    obtain ⟨t, _, hr⟩ := Option.map_eq_some_iff.1 h
    have hcalls := congrArg (List.flatMap RelOf.calls) hr
    have hp : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ hl).symm
    rw [calls_toRel, calls_toRel]
    conv_lhs => rw [hp]
    simp [RelOf.calls] at hcalls ⊢
    exact hcalls
  · injection h with he
    have hcalls := congrArg (List.flatMap RelOf.calls) he
    simpa [calls_toRel, RelOf.calls] using hcalls

private theorem joinSeq_singleton {p q : List Rel} {s : Span} (h : joinSeq p q = some [.span s])
    (left : (toRel p).calls = [] → ∃ a, p = [.span a])
    (right : (toRel q).calls = [] → ∃ a, q = [.span a]) :
    ∃ a b : Span, p = [.span a] ∧ q = [.span b] ∧ a.compose b = some s := by
  obtain ⟨hleft, hright⟩ := joinSeq_inputs_closed h
  obtain ⟨a, rfl⟩ := left hleft
  obtain ⟨b, rfl⟩ := right hright
  refine ⟨a, b, rfl, rfl, ?_⟩
  change (a.compose b).map (fun c => [RelOf.span c]) = some [RelOf.span s] at h
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 h
  simp only [List.cons.injEq, RelOf.span.injEq, and_true] at he
  exact he ▸ ht

private theorem mkAnd_singleton {p q : List Rel} {s : Span} (h : mkAnd p q = some [.span s]) :
    ∃ a b : Span, p = [.span a] ∧ q = [.span b] ∧ a.meet b = some s := by
  unfold mkAnd at h
  split at h
  · rename_i a b
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 h
    simp only [List.cons.injEq, RelOf.span.injEq, and_true] at he
    exact ⟨a, b, rfl, rfl, he ▸ ht⟩
  · simp at h

private theorem inv_nonempty {R : GRel} (h : R.inv.Nonempty) : R.Nonempty := by
  obtain ⟨⟨a, b, X⟩, hab⟩ := h
  exact ⟨(b, a, X), hab⟩

private theorem lift_compose {P : Program} {a b : Rel} {sa sb u v s : Span} (neg : Bool)
    (ha : Derives P a sa) (hb : Derives P b sb)
    (hu : u.den = (orientS neg sa).den) (hv : v.den = (orientS neg sb).den)
    (hc : (if neg then v.compose u else u.compose v) = some s) :
    ∃ t, Derives P (.seq a b) t ∧ s.den = (orientS neg t).den := by
  cases neg with
  | false =>
    have hd := compose_some hc
    rw [hu, hv] at hd
    change s.den = (sa.den).comp sb.den at hd
    obtain ⟨t, ht, hd'⟩ := compose_isSome (hd ▸ s.den_nonempty)
    exact ⟨t, .seq ha hb ht, hd.trans hd'.symm⟩
  | true =>
    have hd : s.den = ((sa.den).comp sb.den).inv := by
      rw [GRel.inv_comp]
      simpa only [hu, hv, orientS_den, ite_true] using compose_some hc
    obtain ⟨t, ht, hd'⟩ := compose_isSome (inv_nonempty (hd ▸ s.den_nonempty))
    refine ⟨t, .seq ha hb ht, ?_⟩
    rw [show orientS true t = t.swap from rfl, swap_den, hd', hd]

private theorem lift_meet {P : Program} {a b : Rel} {sa sb u v s : Span} (neg : Bool)
    (ha : Derives P a sa) (hb : Derives P b sb)
    (hu : u.den = (orientS neg sa).den) (hv : v.den = (orientS neg sb).den)
    (hc : u.meet v = some s) :
    ∃ t, Derives P (.and a b) t ∧ s.den = (orientS neg t).den := by
  cases neg with
  | false =>
    have hd := meet_some hc
    rw [hu, hv] at hd
    change s.den = (sa.den).meet sb.den at hd
    obtain ⟨t, ht, hd'⟩ := meet_isSome (hd ▸ s.den_nonempty)
    exact ⟨t, .and ha hb ht, hd.trans hd'.symm⟩
  | true =>
    have hd : s.den = ((sa.den).meet sb.den).inv := by
      rw [GRel.inv_meet]
      simpa only [hu, hv, orientS_den, ite_true] using meet_some hc
    obtain ⟨t, ht, hd'⟩ := meet_isSome (inv_nonempty (hd ▸ s.den_nonempty))
    refine ⟨t, .and ha hb ht, ?_⟩
    rw [show orientS true t = t.swap from rfl, swap_den, hd', hd]

private theorem norm_singleton_derives {P : Program} (q : Rel) (neg : Bool) {s : Span}
    (h : [.span s] ∈ norm neg q) :
    ∃ t, Derives P q t ∧ s.den = (orientS neg t).den := by
  induction q generalizing neg s with
  | zero => simp [norm] at h
  | span a =>
    simp only [norm, List.mem_singleton, List.cons.injEq, RelOf.span.injEq, and_true] at h
    exact ⟨a, .span a, congrArg Span.den h⟩
  | or a b ihA ihB =>
    simp only [norm, List.mem_append] at h
    rcases h with ha | hb
    · obtain ⟨t, ht, hd⟩ := ihA neg ha
      exact ⟨t, .orl ht, hd⟩
    · obtain ⟨t, ht, hd⟩ := ihB neg hb
      exact ⟨t, .orr ht, hd⟩
  | and a b ihA ihB =>
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨p, hp, q, hq, hr⟩ := h
    obtain ⟨u, v, rfl, rfl, hc⟩ := mkAnd_singleton hr
    obtain ⟨sa, ha, hu⟩ := ihA neg hp
    obtain ⟨sb, hb, hv⟩ := ihB neg hq
    exact lift_meet neg ha hb hu hv hc
  | seq a b ihA ihB =>
    cases neg with
    | false =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at h
      obtain ⟨p, hp, q, hq, hr⟩ := h
      obtain ⟨u, v, rfl, rfl, hc⟩ := joinSeq_singleton hr
        (norm_closed_product _ _ _ hp) (norm_closed_product _ _ _ hq)
      obtain ⟨sa, ha, hu⟩ := ihA false hp
      obtain ⟨sb, hb, hv⟩ := ihB false hq
      exact lift_compose false ha hb hu hv hc
    | true =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at h
      obtain ⟨p, hp, q, hq, hr⟩ := h
      obtain ⟨v, u, rfl, rfl, hc⟩ := joinSeq_singleton hr
        (norm_closed_product _ _ _ hp) (norm_closed_product _ _ _ hq)
      obtain ⟨sa, ha, hu⟩ := ihA true hq
      obtain ⟨sb, hb, hv⟩ := ihB true hp
      exact lift_compose true ha hb hu hv hc
  | conv a ih =>
    obtain ⟨t, ht, hd⟩ := ih (!neg) h
    refine ⟨t.swap, .conv ht, ?_⟩
    cases neg with
    | false => exact hd
    | true => simpa [orientS] using hd
  | call _ => cases neg <;> simp [norm] at h

private theorem derives_of_unfold {P : Program} (q : Rel) {s : Span}
    (h : Derives P (unfold P q) s) : Derives P q s := by
  induction q generalizing s with
  | zero => exact h
  | span a => exact h
  | or a b ihA ihB =>
    change Derives P (.or (unfold P a) (unfold P b)) s at h
    cases h with
    | orl ha => exact .orl (ihA ha)
    | orr hb => exact .orr (ihB hb)
  | and a b ihA ihB =>
    change Derives P (.and (unfold P a) (unfold P b)) s at h
    cases h with
    | and ha hb hc => exact .and (ihA ha) (ihB hb) hc
  | seq a b ihA ihB =>
    change Derives P (.seq (unfold P a) (unfold P b)) s at h
    cases h with
    | seq ha hb hc => exact .seq (ihA ha) (ihB hb) hc
  | conv a ih =>
    change Derives P (.conv (unfold P a)) s at h
    cases h with
    | conv ha => exact .conv (ih ha)
  | call n => exact .call h

private theorem derives_of_unfoldN {P : Program} (k : Nat) (q : Rel) {s : Span}
    (h : Derives P (unfoldN P k q) s) : Derives P q s := by
  induction k generalizing q with
  | zero => exact h
  | succ k ih =>
    rw [unfoldN, Function.iterate_succ_apply] at h
    exact derives_of_unfold q (ih (unfold P q) h)

theorem round_span_has_derivation {P : Program} {q : Rel} {k : Nat} {s : Span}
    (h : s ∈ roundSpans P q k) : ∃ t, Derives P q t ∧ s.den = t.den := by
  rw [← filterProductSpans_eq_roundSpans] at h
  obtain ⟨p, hp, hspan⟩ := List.mem_filterMap.1 h
  have he : p = [.span s] := by
    unfold productSpan at hspan
    split at hspan
    · rename_i a
      injection hspan with he
      subst a
      rfl
    · contradiction
  subst p
  obtain ⟨t, ht, hd⟩ := norm_singleton_derives (unfoldN P k q) false hp
  exact ⟨t, derives_of_unfoldN k q ht, hd⟩

private theorem emitted_from_round (st : State) (n : Nat) {s : Span}
    (hqueue : ∀ s ∈ st.queue, s ∈ roundSpans st.P st.q st.round)
    (h : s ∈ runtime.emitted st n) : ∃ k, s ∈ roundSpans st.P st.q k := by
  induction n generalizing st with
  | zero => simp [Runtime.emitted, Runtime.run] at h
  | succ n ih =>
    obtain ⟨P, q, k, queue⟩ := st
    cases queue with
    | nil =>
      cases hc : roundFinal P q k with
      | true => simp [Runtime.emitted, Runtime.run, runtime, step, hc] at h
      | false =>
        apply ih (State.start P q (k + 1)) (fun _ hs => hs)
        simpa [Runtime.emitted, Runtime.run, runtime, step, hc] using h
    | cons a queue =>
      change s ∈ a :: runtime.emitted ⟨P, q, k, queue⟩ n at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨k, hqueue s (List.mem_cons_self ..)⟩
      · exact ih ⟨P, q, k, queue⟩ (fun _ hs => hqueue _ (List.mem_cons_of_mem _ hs)) h

/-- A historical observation preserves all endpoints and constraints of one source derivation. -/
theorem emitted_span_has_derivation {P : Program} {q : Rel} {n : Nat} {s : Span}
    (h : s ∈ runtime.emitted (runtime.init P q) n) : ∃ t, Derives P q t ∧ s.den = t.den := by
  obtain ⟨k, hk⟩ := emitted_from_round (State.start P q 0) n (fun _ hs => hs) h
  exact round_span_has_derivation hk

theorem symbolicCoverage_of_coversDerivable (R : Runtime) (hc : R.CoversDerivable)
    {P : Program} {q : Rel} (hw : P.WellFormed q) {n : Nat} {s : Span}
    (h : s ∈ runtime.emitted (runtime.init P q) n) :
    ∃ fuel, s.denAt P.sorts.interp ⊆ R.emittedPairs P q fuel := by
  obtain ⟨t, ht, he⟩ := emitted_span_has_derivation h
  obtain ⟨fuel, hfuel⟩ := hc P q hw t ht
  refine ⟨fuel, ?_⟩
  rw [Span.denAt_eq, he, ← Span.denAt_eq]
  exact hfuel

end RwLog.Optimized.EpochTrace

namespace RwLog.Epoch1.Reference

open RwLog.Optimized

/-- Transport an entire historical span, including infinite denotations, to one finite
observation of the current runtime. -/
theorem symbolicCoverage_fixed (R : RwLog.Runtime) (hc : R.CoversDerivable)
    {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q) {n : Nat} {s : Span}
    (h : s ∈ runtime.emitted (runtime.init (ofProgram P) (ofRel q)) n) :
    ∃ fuel, s.denAt (fixedInterp P) ⊆ ofPairs (R.emittedPairs P q fuel) := by
  rw [EpochTrace.emitted_map] at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  obtain ⟨fuel, hfuel⟩ := EpochTrace.symbolicCoverage_of_coversDerivable R hc hw ha
  exact ⟨fuel, by rw [denAt_ofSpan]; exact ofPairs_mono hfuel⟩

/-- Instantiate the reference symbolic completeness theorem at the fixed interpretation. -/
theorem derivation_covered_by_emitted {P : RwLog.Program} {q : RwLog.Rel} {s : RwLog.Span}
    (hs : Derives (ofProgram P) (ofRel q) (Span.ofSource s)) :
    ∃ n a, a ∈ runtime.emitted (runtime.init (ofProgram P) (ofRel q)) n ∧
      (Span.ofSource s).denAt (fixedInterp P) ⊆ a.denAt (fixedInterp P) := by
  obtain ⟨n, a, ha, hsub⟩ := EpochTrace.complete_tri (derives_ofRel_iff.1 hs)
  refine ⟨n, Span.ofSource a, ?_, ?_⟩
  · rw [EpochTrace.emitted_map]
    exact List.mem_map_of_mem ha
  · rw [denAt_ofSpan, denAt_ofSpan]
    apply ofPairs_mono
    rw [RwLog.Span.denAt_eq, RwLog.Span.denAt_eq]
    exact GRel.at_mono hsub _

/-- Derivation-indexed coverage follows by covering the historical span that covers the
derivation. An empty derivation requires no runtime steps. -/
theorem derivation_coverage_via_reference (R : RwLog.Runtime) (hc : R.CoversDerivable)
    {P : RwLog.Program} {q : RwLog.Rel} (hw : P.WellFormed q) {s : RwLog.Span}
    (hs : Derives (ofProgram P) (ofRel q) (Span.ofSource s)) :
    ∃ fuel, s.denAt P.sorts.interp ⊆ R.emittedPairs P q fuel := by
  by_cases hempty : s.denAt P.sorts.interp = ∅
  · exact ⟨0, hempty ▸ Set.empty_subset _⟩
  · obtain ⟨n, a, ha, hsa⟩ := derivation_covered_by_emitted hs
    obtain ⟨fuel, hfuel⟩ := symbolicCoverage_fixed R hc hw ha
    refine ⟨fuel, ?_⟩
    have h := toSourcePairs_mono (hsa.trans hfuel)
    simpa only [denAt_ofSpan, toSourcePairs_ofPairs] using h

end RwLog.Epoch1.Reference
