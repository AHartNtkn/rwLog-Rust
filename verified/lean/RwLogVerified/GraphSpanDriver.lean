import RwLogVerified.GraphCallFixups
import RwLogVerified.GraphTermLowering

/-! The native span driver lowers all three parts in one first-occurrence local scope. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog RwLog.Runtime

namespace RwLogVerified.GraphSpanDriver

open GraphLowering GraphCallFixups GraphTermLowering

abbrev Roots := List (Name × Usize)

def decodeSpan (span : source.Span) : RwLog.Span :=
  ⟨sourcePattern (fun k => k.val) span.l, sourcePattern (fun k => k.val) span.r,
    span.c.val.map (sourcePattern (fun k => k.val))⟩

def spanKeys (span : source.Span) : List Usize :=
  sourceKeys span.l ++ sourceKeys span.r ++ span.c.val.flatMap sourceKeys

def spanSlots (span : source.Span) : List Nat := ((spanKeys span).map (fun k => k.val)).eraseDups

def termsArena (terms : List source.SourceTerm) : Nat := (terms.map sourceWork).sum

def spanArena (span : source.Span) : Nat := sourceWork span.l + sourceWork span.r + termsArena span.c.val + 3

private theorem span_slots_eq (raw : source.Span) :
    spanSlots raw = ((decodeSpan raw).l.vars ++ (decodeSpan raw).r.vars ++
      (decodeSpan raw).c.flatMap Term.vars).eraseDups := by
  simp [spanSlots, spanKeys, decodeSpan, List.map_flatMap, List.flatMap_map, source_keys_correct]

def Preserves {S : Type} (rep : S → Usize → Pat → Prop) (before after : S) : Prop :=
  ∀ id pat, rep before id pat → rep after id pat

theorem Preserves.refl {S : Type} (rep : S → Usize → Pat → Prop) (state : S) :
    Preserves rep state state := fun _ _ h => h

theorem Preserves.trans {S : Type} {rep : S → Usize → Pat → Prop} {a b c : S}
    (one : Preserves rep a b) (two : Preserves rep b c) : Preserves rep a c :=
  fun i p h => two i p (one i p h)

/-- The concrete adapter maintains a first-match directory, append-only term interpretation,
and the remaining variable visits for the currently open span. Metadata writes preserve this view. -/
structure CorrectAdapter {S : Type} (adapter : driver.PlanAdapter S) (valid : Roots → S → Prop)
    (rep : S → Usize → Pat → Prop) (scope : Roots → source.Span → S → List Usize → Prop)
    (footprint : S → Nat) : Prop where
  begin : ∀ roots st raw, valid roots st → adapter.begin_span st ⦃ out =>
    scope roots raw out (spanKeys raw) ∧ Preserves rep st out ∧ footprint out ≤ footprint st ⦄
  scope_valid : ∀ roots raw st rest, scope roots raw st rest → valid roots st
  term_sink : ∀ roots raw,
    CorrectSink adapter.loweringTermSinkInst (scope roots raw) rep (fun key => (spanSlots raw).idxOf key.val) footprint
  local_count : ∀ roots st raw, scope roots raw st [] → adapter.local_count st ⦃ count =>
    count.val = (spanSlots raw).length ⦄
  endpoint : ∀ roots st slot, valid roots st → footprint st < Usize.max → adapter.endpoint st slot ⦃ out =>
    valid roots out.2 ∧ rep out.2 out.1 (.var slot.val) ∧ Preserves rep st out.2 ∧
      footprint out.2 ≤ footprint st + 1 ⦄
  note_span : ∀ roots st address left right, valid roots st → footprint st < Usize.max → adapter.note_span st address left right ⦃ out =>
    valid roots out ∧ Preserves rep st out ∧ footprint out ≤ footprint st + 1 ⦄
  note_join : ∀ roots st address slot, valid roots st → footprint st < Usize.max → adapter.note_join st address slot ⦃ out =>
    valid roots out ∧ Preserves rep st out ∧ footprint out ≤ footprint st + 1 ⦄
  insert : ∀ roots st decl addr, valid roots st → footprint st < Usize.max → adapter.insert_definition st decl addr ⦃ out =>
    valid (roots ++ [(decl, addr)]) out ∧ Preserves rep st out ∧ footprint out ≤ footprint st + 1 ⦄
  lookup : ∀ roots st decl, valid roots st → adapter.loweringDefinitionLookupInst.definition st decl ⦃ out =>
    out = roots.lookup decl ⦄

abbrev inSpan (raw : source.Span) : source.SourceTerm → Pat :=
  sourcePattern (fun key => (spanSlots raw).idxOf key.val)

private theorem vec_deref {T : Type} (v : Vec T) : v.deref.val = v.val := by
  simp [Vec.deref]

private theorem compile_constraints_spec {S : Type} (adapter : driver.PlanAdapter S)
    (valid : Roots → S → Prop) (rep : S → Usize → Pat → Prop)
    (scope : Roots → source.Span → S → List Usize → Prop) (footprint : S → Nat)
    (correct : CorrectAdapter adapter valid rep scope footprint)
    (roots : Roots) (raw : source.Span) (state : S)
    (workBound : ∀ t ∈ raw.c.val, sourceWork t ≤ Usize.max)
    (ready : scope roots raw state (raw.c.val.flatMap sourceKeys))
    (arenaRoom : footprint state + termsArena raw.c.val ≤ Usize.max) :
    driver.compile_span_loop adapter state raw.c (Vec.new Usize) 0#usize ⦃ out =>
      scope roots raw out.1 [] ∧
      List.Forall₂ (rep out.1) out.2.val (raw.c.val.map (inSpan raw)) ∧ Preserves rep state out.1 ∧
      footprint out.1 ≤ footprint state + termsArena raw.c.val ⦄ := by
  unfold driver.compile_span_loop
  let Inv : S × Vec source.SourceTerm × Vec Usize × Usize → Prop := fun (st, input, output, position) =>
    position.val ≤ raw.c.val.length ∧ input.val.length = raw.c.val.length ∧
    (∀ i, position.val ≤ i → input.val[i]? = raw.c.val[i]?) ∧
    scope roots raw st ((raw.c.val.drop position.val).flatMap sourceKeys) ∧
    List.Forall₂ (rep st) output.val ((raw.c.val.take position.val).map (inSpan raw)) ∧
    Preserves rep state st ∧
    footprint st + termsArena (raw.c.val.drop position.val) ≤ footprint state + termsArena raw.c.val
  apply loop.spec_decr_nat (fun st : S × Vec source.SourceTerm × Vec Usize × Usize =>
    raw.c.val.length - st.2.2.2.val) Inv
  · rintro ⟨current, input, output, position⟩ stateAt
    obtain ⟨within, count, untouched, live, emitted, old, available⟩ := stateAt
    unfold driver.compile_span_loop.body
    dsimp only
    split
    · have here : position.val < input.val.length := by scalar_tac
      have sourceIndex : position.val < raw.c.val.length := by omega
      step with Vec.index_mut_usize_spec input position here as ⟨term, write, hterm, hwrite⟩
      let sourceTerm := raw.c.val[position.val]
      have sameTerm : term = sourceTerm := by
        have same := untouched position.val (Nat.le_refl _)
        rw [List.getElem?_eq_getElem here, List.getElem?_eq_getElem sourceIndex] at same
        exact hterm.trans (Option.some.inj same)
      let remaining := (raw.c.val.drop (position.val + 1)).flatMap sourceKeys
      have readyNow : scope roots raw current (sourceKeys term ++ remaining) := by
        rw [← List.getElem_cons_drop sourceIndex] at live
        simpa only [sameTerm, remaining, sourceTerm, List.flatMap_cons] using live
      have oneFits : sourceWork term ≤ Usize.max := by
        rw [sameTerm]
        exact workBound sourceTerm (List.getElem_mem _)
      have nextRoom : footprint current + sourceWork term + termsArena (raw.c.val.drop (position.val + 1)) ≤
          footprint state + termsArena raw.c.val := by
        rw [← List.getElem_cons_drop sourceIndex] at available
        simpa only [sameTerm, sourceTerm, termsArena, List.map_cons, List.sum_cons, Nat.add_assoc] using available
      step with compile_term_spec adapter.loweringTermSinkInst (scope roots raw) rep
        (fun key => (spanSlots raw).idxOf key.val) footprint (correct.term_sink roots raw) current term remaining
        readyNow oneFits (by omega) as ⟨id, next, nextScope, termAt, keep, growth⟩
      have outputLen : output.val.length = position.val := by
        simpa only [List.length_map, List.length_take, Nat.min_eq_left within] using emitted.length_eq
      step with Vec.push_spec output id (by rw [outputLen]; scalar_tac) as ⟨more, moreEq⟩
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨after, cursor⟩
      refine ⟨⟨by omega, ?_, ?_, ?_, ?_, old.trans keep, ?_⟩, by omega⟩
      · simp [hwrite, count]
      · intro i past
        simp only [hwrite, Vec.set_val_eq]
        rw [List.getElem?_set_ne (by omega : position.val ≠ i)]
        exact untouched i (by omega)
      · simpa only [cursor, remaining] using nextScope
      · rw [moreEq, cursor, List.take_succ_eq_append_getElem sourceIndex, List.map_append]
        have atSource : rep next id (inSpan raw sourceTerm) := by simpa only [sameTerm] using termAt
        exact List.rel_append (List.Forall₂.imp keep emitted) (.cons atSource .nil)
      · rw [cursor]; omega
    · have done : position.val = raw.c.val.length := by scalar_tac
      have exactScope : scope roots raw current [] := by simpa only [done, List.drop_length, List.flatMap_nil] using live
      have exactTerms : List.Forall₂ (rep current) output.val (raw.c.val.map (inSpan raw)) := by
        simpa only [done, List.take_length] using emitted
      exact (WP.spec_ok _).mpr ⟨exactScope, exactTerms, old, by simpa [done, termsArena] using available⟩
  · exact ⟨Nat.zero_le _, rfl, fun _ _ => rfl, ready, .nil, Preserves.refl rep state, Nat.le_refl _⟩

/-- A term decoder must agree only at allocated handles. -/
def DecodesTerms {S : Type} (rep : S → Usize → Pat → Prop) (state : S) (term : Usize → Pat) : Prop :=
  ∀ address pattern, rep state address pattern → term address = pattern

theorem DecodesTerms.restrict {S : Type} {rep : S → Usize → Pat → Prop} {before after : S}
    {term : Usize → Pat} (d : DecodesTerms rep after term) (keep : Preserves rep before after) :
    DecodesTerms rep before term := fun i p h => d i p (keep i p h)

private theorem Forall₂.decoded {S : Type} {rep : S → Usize → Pat → Prop} {state : S}
    {term : Usize → Pat} (d : DecodesTerms rep state term) {ids : List Usize} {pats : List Pat}
    (e : List.Forall₂ (rep state) ids pats) : ids.map term = pats := by
  induction e with
  | nil => rfl
  | cons first tail ih => simp only [List.map_cons, d _ _ first, ih]

private theorem encode_spine {plan : DecodedPlan} {term : Usize → Pat} {nodes : List Instruction}
    {calls : List Fixup} (tape : FutureTape plan term nodes calls) {atLocation : Usize} {constraints : List Usize}
    (spine : ConstraintsAt nodes atLocation constraints) :
    plan.Encoded atLocation.val
      ((constraints.map term).foldr (fun c tail => .both (.domain c) tail) .unit) := by
  induction spine with
  | unit read => exact .unit (tape.structural _ _ read (by intro target l r h; cases h))
  | cons both domain _ ih =>
    exact .both (tape.structural _ _ both (by intro target l r h; cases h))
      (.domain (tape.structural _ _ domain (by intro target l r h; cases h))) ih

private theorem encode_span {plan : DecodedPlan} {term : Usize → Pat} {nodes : List Instruction}
    {calls : List Fixup} (tape : FutureTape plan term nodes calls) {root count : Usize}
    {left right : Usize × Usize} {constraints : List Usize}
    (known : SpanAt nodes left right constraints count root) :
    plan.Encoded root.val (.hide count.val (.both (.equation (term left.1) (term left.2))
      (.both (.equation (term right.1) (term right.2))
        ((constraints.map term).foldr (fun c tail => .both (.domain c) tail) .unit)))) := by
  cases known with
  | span top body rest leftEq rightEq spine =>
    exact .hide (tape.structural _ _ top (by intro target l r h; cases h))
      (.both (tape.structural _ _ body (by intro target l r h; cases h))
        (.equation (tape.structural _ _ leftEq (by intro target l r h; cases h)))
        (.both (tape.structural _ _ rest (by intro target l r h; cases h))
          (.equation (tape.structural _ _ rightEq (by intro target l r h; cases h))) (encode_spine tape spine)))

/-- Compiling a span publishes exactly the equations and constraint spine that the mathematical
compiler gives the same scoped source term. The arena adapter cannot change any prior handle. -/
theorem compile_span_spec {S : Type} (adapter : driver.PlanAdapter S) (valid : Roots → S → Prop)
    (rep : S → Usize → Pat → Prop) (scope : Roots → source.Span → S → List Usize → Prop)
    (footprint : S → Nat) (correct : CorrectAdapter adapter valid rep scope footprint) (roots : Roots) (state : S)
    (nodes : Vec Instruction) (raw : source.Span) (l r : Usize) (hState : valid roots state)
    (leftWork : sourceWork raw.l ≤ Usize.max) (rightWork : sourceWork raw.r ≤ Usize.max)
    (constraintWork : ∀ t ∈ raw.c.val, sourceWork t ≤ Usize.max)
    (leftBound : l.val + (spanSlots raw).length ≤ Usize.max)
    (rightBound : r.val + (spanSlots raw).length ≤ Usize.max)
    (tapeRoom : nodes.val.length + 6 + 2 * raw.c.val.length ≤ Usize.max)
    (arenaRoom : footprint state + spanArena raw ≤ Usize.max) :
    driver.compile_span adapter state nodes raw l r ⦃ out =>
      valid roots out.2.1 ∧ Preserves rep state out.2.1 ∧
      footprint out.2.1 ≤ footprint state + spanArena raw ∧ nodes.val <+: out.2.2.val ∧ out.2.2.val.length = nodes.val.length + 6 + 2 * raw.c.val.length ∧
      out.1.val < out.2.2.val.length ∧ (Postorder nodes.val → Postorder out.2.2.val) ∧ CallsBefore nodes.val out.2.2.val ∧
      ∀ term, DecodesTerms rep out.2.1 term → ∀ calls,
        OpenEncoded term out.2.2.val calls out.1.val (Optimized.compileWith l.val r.val (.span (decodeSpan raw))) ⦄ := by
  unfold driver.compile_span
  simp only [spanArena] at arenaRoom
  step with correct.begin roots state raw hState as ⟨fresh, scopeAt, firstKeep, freshSize⟩
  let cKeys := raw.c.val.flatMap sourceKeys
  have readyLeft : scope roots raw fresh (sourceKeys raw.l ++ (sourceKeys raw.r ++ cKeys)) := by
    simpa [spanKeys, cKeys, List.append_assoc] using scopeAt
  step with compile_term_spec adapter.loweringTermSinkInst (scope roots raw) rep
    (fun key => (spanSlots raw).idxOf key.val) footprint (correct.term_sink roots raw) fresh raw.l
    (sourceKeys raw.r ++ cKeys) readyLeft leftWork (by omega) as ⟨leftPat, afterLeft, leftScope, leftAt, leftKeep, leftSize⟩
  step with compile_term_spec adapter.loweringTermSinkInst (scope roots raw) rep
    (fun key => (spanSlots raw).idxOf key.val) footprint (correct.term_sink roots raw) afterLeft raw.r cKeys leftScope rightWork (by omega)
    as ⟨rightPat, afterRight, rightScope, rightAt, rightKeep, rightSize⟩
  step with compile_constraints_spec adapter valid rep scope footprint correct roots raw afterRight constraintWork rightScope
    (by omega) as ⟨afterConstraints, constraints, doneScope, compiledConstraints, constraintsKeep, constraintsSize⟩
  step with correct.local_count roots afterConstraints raw doneScope as ⟨count, countEq⟩
  step with span_slots_spec l r count (by rw [countEq]; exact leftBound) (by rw [countEq]; exact rightBound)
    as ⟨slotL, slotR, slotLEq, slotREq⟩
  step with correct.endpoint roots afterConstraints slotL (correct.scope_valid _ _ _ _ doneScope) (by omega)
    as ⟨leftSlot, fromL, validL, leftSlotAt, slotLKeep, slotLSize⟩
  step with correct.endpoint roots fromL slotR validL (by omega)
    as ⟨rightSlot, fromRightSlot, validR, rightSlotAt, slotRKeep, slotRSize⟩
  have constraintCount : constraints.deref.val.length = raw.c.val.length := by
    rw [vec_deref]
    simpa only [List.length_map] using compiledConstraints.length_eq
  step with emit_span_spec nodes (leftSlot, leftPat) (rightSlot, rightPat) constraints.deref count
    (by rw [constraintCount]; exact tapeRoom) as ⟨address, added, tapePrefix, tapeLen, ordered, calls, structureAt⟩
  step with correct.note_span roots fromRightSlot address l r validR (by omega) as ⟨final, validFinal, endKeep, finalSize⟩
  have fromC := slotLKeep.trans (slotRKeep.trans endKeep)
  have fromR := constraintsKeep.trans fromC
  refine ⟨validFinal, firstKeep.trans (Preserves.trans leftKeep (Preserves.trans rightKeep fromR)), by simp only [spanArena]; omega, tapePrefix,
    by simpa only [constraintCount] using tapeLen, structureAt.inBounds, ordered, calls, ?_⟩
  intro term decodes calls plan tape
  have leftVar := decodes _ _ ((slotRKeep.trans endKeep) _ _ leftSlotAt)
  have rightVar := decodes _ _ (endKeep _ _ rightSlotAt)
  have leftValue := decodes _ _ ((Preserves.trans rightKeep fromR) _ _ leftAt)
  have rightValue := decodes _ _ (fromR _ _ rightAt)
  have cValues := Forall₂.decoded decodes (List.Forall₂.imp fromC compiledConstraints)
  have encoded := encode_span tape structureAt
  rw [countEq, leftVar, rightVar, slotLEq, slotREq, countEq, leftValue, rightValue,
    vec_deref, cValues, List.foldr_map] at encoded
  simp only [inSpan] at encoded
  rw [Optimized.compileWith_span_eq, ← span_slots_eq]
  simp only [decodeSpan, List.foldr_map, ← source_pattern_rename]
  exact encoded

end RwLogVerified.GraphSpanDriver
