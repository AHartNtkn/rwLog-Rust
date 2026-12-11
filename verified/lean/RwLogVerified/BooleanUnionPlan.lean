import RwLog.Optimized.BooleanUnionPlan
import RwLogVerified.FiniteProductPlan

/-!
# Extracted Boolean products from legal source unions

The native scanner checks the same tuple endpoints and ordered conjunction
as the source compiler. A completed report contains precisely the factor
of each coordinate, including empty factors.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.BooleanUnionPlan

open RwLogVerified.FiniteSource (ReadPost SymbolsAt inspect_spec symbol_spec tuple_spec variable_spec)
open RwLog.Optimized.BooleanUnionPlan (coordinatePattern tupleSpan coordinate fromSlotsAt fromSlots planOf)
open RwLog.Optimized.FiniteProductPlan (Slot)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem fuel_eq : finite_product_plan.VARIABLE_FUEL.val = 65 := by
  unfold finite_product_plan.VARIABLE_FUEL
  scalar_tac

private theorem coordinate_atom_spec (s : store.Store) (term : store.TermId)
    (position index : Usize) (literal : U32) (bit : Bool)
    (hcode : nm (some literal.val) = if bit then "bit1" else "bit0") (hi : Inv s) (hr : Room s 65) :
    boolean_union_plan.coordinate_atom s term position index literal ⦃ b out =>
      ReadPost s out 65 ∧ (b = true → Repr nm s.nodes.val term.val
        (coordinatePattern (some (index.val, bit)) position.val)) ⦄ := by
  unfold boolean_union_plan.coordinate_atom
  split
  · rename_i he
    subst position
    refine WP.spec_mono (symbol_spec (nm := nm) s term literal hi (hr.mono (by omega))) ?_
    rintro ⟨b, out⟩ ⟨hp, he⟩
    refine ⟨hp.weaken (by omega), fun hb => ?_⟩
    have hs := he hb
    rw [hcode] at hs
    simpa [coordinatePattern] using hs
  · rename_i he
    have hn : position.val ≠ index.val := by scalar_tac
    have hf : Room s finite_product_plan.VARIABLE_FUEL.val := by rwa [fuel_eq]
    step with variable_spec s term finite_product_plan.VARIABLE_FUEL hi hf as ⟨value, out, hp, hv⟩
    rw [fuel_eq] at hp
    cases value with
    | none => simp [WP.spec_ok, hp]
    | some actual =>
      rw [WP.spec_ok]
      refine ⟨hp, fun he => ?_⟩
      have hsame : actual = position := by scalar_tac
      subst actual
      have hh := Repr.var (nm := nm) (hv position rfl)
      simpa only [coordinatePattern, ite_eq_right hn] using hh

private def tupleBudget (inputs : Nat) : Nat := 66 * inputs + 1

private theorem tuple_literal_spec (s : store.Store) (term : store.TermId) (root : U32)
    (inputs index : Usize) (literal : U32) (bit : Bool)
    (hroot : nm (some root.val) = "bool_tuple")
    (hcode : nm (some literal.val) = if bit then "bit1" else "bit0")
    (hi : Inv s) (hr : Room s (tupleBudget inputs.val)) :
    boolean_union_plan.tuple_literal s term root inputs index literal ⦃ b out =>
      ReadPost s out (tupleBudget inputs.val) ∧ (b = true →
        Repr nm s.nodes.val term.val (tupleSpan inputs.val (some (index.val, bit))).l) ⦄ := by
  unfold boolean_union_plan.tuple_literal boolean_union_plan.tuple_literal_loop
  apply loop.spec_decr_nat (fun st : store.Store × store.TermId × Usize => st.2.2.val)
    (fun st => st.2.2.val ≤ inputs.val ∧ ReadPost s st.1 (66 * (inputs.val - st.2.2.val)) ∧
      (Repr nm s.nodes.val st.2.1.val (tupleSpan st.2.2.val (some (index.val, bit))).l →
        Repr nm s.nodes.val term.val (tupleSpan inputs.val (some (index.val, bit))).l))
  · rintro ⟨current, cursor, remaining⟩ ⟨hb, hp, hcontext⟩
    unfold boolean_union_plan.tuple_literal_loop.body
    dsimp only at hb hp hcontext ⊢
    split
    · have hn : 0 < remaining.val := by scalar_tac
      have hcost : 66 * (inputs.val - remaining.val) + 66 ≤ tupleBudget inputs.val := by
        unfold tupleBudget
        omega
      have hroom : Room current 66 := hp.room (hr.mono hcost)
      step with inspect_spec current cursor hp.inv (hroom.mono (by omega)) as ⟨node, t, hnode, hread⟩
      have fail := (hp.trans hread).weaken (by omega : 66 * (inputs.val - remaining.val) + 1 ≤ tupleBudget inputs.val)
      cases node with
      | none => simp [WP.spec_ok, fail]
      | some node =>
        cases node with
        | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, fail]
        | App before last =>
          step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨next, hnxt⟩
          have he : next.val + 1 = remaining.val := by scalar_tac
          step with coordinate_atom_spec t last next index literal bit hcode hread.inv (hread.room hroom)
            as ⟨b, out, ht, hslot⟩
          have hp' : ReadPost s out (66 * (inputs.val - remaining.val) + 66) := hp.trans (hread.trans ht)
          split
          · rename_i hy
            rw [WP.spec_ok]
            dsimp only
            refine ⟨by omega, hp'.weaken (by omega), ?_, by omega⟩
            intro hprefix
            apply hcontext
            rw [← he, RwLog.Optimized.BooleanUnionPlan.tupleSpan_succ]
            exact .app (hp.nodes ▸ hnode.symm) hprefix (hp.nodes ▸ hread.nodes ▸ hslot hy)
          · exact (WP.spec_ok _).mpr ⟨hp'.weaken hcost, by simp⟩
    · have hz : remaining.val = 0 := by scalar_tac
      have hcost : 66 * (inputs.val - remaining.val) + 1 = tupleBudget inputs.val := by
        simp [tupleBudget, hz]
      step with symbol_spec (nm := nm) current cursor root hp.inv (hp.room (hr.mono hcost.le))
        as ⟨b, out, ht, hfound⟩
      refine ⟨(hp.trans ht).weaken hcost.le, fun hb => hcontext ?_⟩
      have hbase := hfound hb
      rw [hroot] at hbase
      rw [hz]
      exact hp.nodes ▸ hbase
  · exact ⟨Nat.le_refl _, ReadPost.refl s hi _, id⟩

private theorem tail_is_unit_spec (s : store.Store) (span : span.Span) (unit : U32) {source : Span}
    (hunit : nm (some unit.val) = "unit") (hspan : SpanAt nm s.nodes.val span source)
    (hi : Inv s) (hr : Room s 2) : boolean_union_plan.tail_is_unit s span unit ⦃ b out =>
      ReadPost s out 2 ∧ (b = true → source.r = RwLog.Optimized.FiniteSource.resultPattern ∧ source.c = []) ⦄ := by
  unfold boolean_union_plan.tail_is_unit
  step with symbol_spec (nm := nm) s span.r unit hi (hr.mono (by omega)) as ⟨b, t, hp, hsym⟩
  split
  · rename_i he
    step with inspect_spec t span.c hp.inv (hp.room hr) as ⟨node, out, hn, hread⟩
    have ht : ReadPost s out 2 := hp.trans hread
    cases node with
    | none => simp [WP.spec_ok, ht]
    | some node =>
      cases node with
      | V0 | VL _ | VR _ | Sym _ | App _ _ => simp [WP.spec_ok, ht]
      | Nil =>
        rw [WP.spec_ok]
        refine ⟨ht, fun _ => ?_⟩
        have hright := hsym he
        rw [hunit] at hright
        exact ⟨hspan.r.unique (hp.nodes ▸ hright),
          encList_of_not_app hspan.c (hp.nodes ▸ hn.symm) (by intro a b he; cases he)⟩
  · simp [WP.spec_ok, hp.weaken (by omega : 1 ≤ 2)]

private def spanBudget (inputs : Nat) : Nat := tupleBudget inputs + 2

private theorem literal_span_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs index : Usize) (bit : Bool) {source : Rel} (hsy : SymbolsAt nm symbols)
    (hq : ExprAt nm names s query source) (hi : Inv s) (hr : Room s (spanBudget inputs.val)) :
    boolean_union_plan.literal_span s query symbols inputs index bit ⦃ b out =>
      ReadPost s out (spanBudget inputs.val) ∧ (b = true → source = .span (tupleSpan inputs.val (some (index.val, bit)))) ⦄ := by
  cases hq with
  | zero | or _ _ | and _ _ | seq _ _ | conv _ | call _ =>
    exact (WP.spec_ok _).mpr ⟨ReadPost.refl s hi _, by simp⟩
  | @span rustSpan source hspan =>
    unfold boolean_union_plan.literal_span
    dsimp only
    let literal := if bit then symbols.bit1 else symbols.bit0
    have hliteral : (if bit then (ok symbols.bit1 : Result U32) else ok symbols.bit0) = ok literal := by
      cases bit <;> rfl
    rw [hliteral]
    simp only [bind_ok]
    have hcode : nm (some literal.val) = if bit then "bit1" else "bit0" := by
      cases bit <;> simp [literal, hsy.bit0, hsy.bit1]
    step with tuple_literal_spec s rustSpan.l symbols.tuple inputs index literal bit hsy.tuple hcode hi
      (hr.mono (Nat.le_add_right _ _)) as ⟨b, t, hp, hexact⟩
    split
    · rename_i hb
      step with tail_is_unit_spec t rustSpan symbols.unit hsy.unit (hspan.extends (Extends.of_eq hp.nodes))
        hp.inv (hp.room hr) as ⟨tail, out, ht, hend⟩
      refine ⟨hp.trans ht, fun he => ?_⟩
      obtain ⟨hright, hc⟩ := hend he
      have hleft := hspan.l.unique (hexact hb)
      cases source
      simp_all [tupleSpan]
    · exact (WP.spec_ok _).mpr ⟨hp.weaken (Nat.le_add_right (tupleBudget inputs.val) 2), by simp⟩

private def slotBudget (inputs : Nat) : Nat := spanBudget inputs + spanBudget inputs

private theorem opposing_literals_spec (s : store.Store) (zero one : eval.Expr) (symbols : finite_source.Symbols)
    (inputs index : Usize) {sourceZero sourceOne : Rel} (hsy : SymbolsAt nm symbols)
    (hz : ExprAt nm names s zero sourceZero) (ho : ExprAt nm names s one sourceOne)
    (hi : Inv s) (hr : Room s (slotBudget inputs.val)) :
    boolean_union_plan.opposing_literals s zero one symbols inputs index ⦃ b out =>
      ReadPost s out (slotBudget inputs.val) ∧ (b = true →
        sourceZero = .span (tupleSpan inputs.val (some (index.val, false))) ∧
        sourceOne = .span (tupleSpan inputs.val (some (index.val, true)))) ⦄ := by
  unfold boolean_union_plan.opposing_literals
  step with literal_span_spec s zero symbols inputs index false hsy hz hi (hr.mono (Nat.le_add_right _ _))
    as ⟨b, t, hp, hzero⟩
  split
  · rename_i hyes
    step with literal_span_spec t one symbols inputs index true hsy (ho.extends (Extends.of_eq hp.nodes))
      hp.inv (hp.room hr) as ⟨b, out, hread, hone⟩
    exact ⟨hp.trans hread, fun hb => ⟨hzero hyes, hone hb⟩⟩
  · exact (WP.spec_ok _).mpr
      ⟨hp.weaken (Nat.le_add_right (spanBudget inputs.val) (spanBudget inputs.val)), by simp⟩

private theorem read_slot_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs index : Usize) {source : Rel} (hsy : SymbolsAt nm symbols)
    (hq : ExprAt nm names s query source) (hi : Inv s) (hr : Room s (slotBudget inputs.val)) :
    boolean_union_plan.read_slot s query symbols inputs index ⦃ result out =>
      ReadPost s out (slotBudget inputs.val) ∧ ∀ descriptor, result = some descriptor → ∃ slot,
        source = coordinate inputs.val index.val slot ∧ FiniteFactors.decode descriptor = slot.factor ⦄ := by
  cases hq with
  | zero | seq _ _ | conv _ | call _ =>
    exact (WP.spec_ok _).mpr ⟨ReadPost.refl s hi _, by simp⟩
  | @or left right sourceZero sourceOne hz ho =>
    unfold boolean_union_plan.read_slot
    step with opposing_literals_spec s left right symbols inputs index hsy hz ho hi hr as ⟨b, t, hp, he⟩
    split
    · rename_i hy
      rw [WP.spec_ok]
      refine ⟨hp, fun descriptor hd => ?_⟩
      cases hd
      obtain ⟨rfl, rfl⟩ := he hy
      exact ⟨.free, rfl, rfl⟩
    · simp [WP.spec_ok, hp]
  | @and left right sourceZero sourceOne hz ho =>
    unfold boolean_union_plan.read_slot
    step with opposing_literals_spec s left right symbols inputs index hsy hz ho hi hr as ⟨b, t, hp, he⟩
    split
    · rename_i hy
      rw [WP.spec_ok]
      refine ⟨hp, fun descriptor hd => ?_⟩
      cases hd
      obtain ⟨rfl, rfl⟩ := he hy
      exact ⟨.conflict, rfl, rfl⟩
    · simp [WP.spec_ok, hp]
  | @span rustSpan source hspan =>
    unfold boolean_union_plan.read_slot
    step with literal_span_spec s (.Span rustSpan) symbols inputs index false hsy (.span (names := names) hspan) hi
      (hr.mono (Nat.le_add_right _ _)) as ⟨b, t, hp, hzero⟩
    split
    · rename_i hy
      rw [WP.spec_ok]
      refine ⟨hp.weaken (Nat.le_add_right _ _), fun descriptor hd => ?_⟩
      cases hd
      exact ⟨.fixed false, hzero hy, rfl⟩
    · step with literal_span_spec t (.Span rustSpan) symbols inputs index true hsy
        ((ExprAt.span (names := names) hspan).extends (Extends.of_eq hp.nodes)) hp.inv (hp.room hr) as ⟨b, out, ht, hone⟩
      have hpost : ReadPost s out (slotBudget inputs.val) := hp.trans ht
      split
      · rename_i hy
        rw [WP.spec_ok]
        refine ⟨hpost, fun descriptor hd => ?_⟩
        cases hd
        exact ⟨.fixed true, hone hy, rfl⟩
      · simp [WP.spec_ok, hpost]

private theorem wildcard_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs : Usize) {source : Rel} (hsy : SymbolsAt nm symbols)
    (hq : ExprAt nm names s query source) (hi : Inv s) (hr : Room s (spanBudget inputs.val)) :
    boolean_union_plan.wildcard s query symbols inputs ⦃ b out =>
      ReadPost s out (spanBudget inputs.val) ∧ (b = true → source = .span (tupleSpan inputs.val none)) ⦄ := by
  cases hq with
  | zero | or _ _ | and _ _ | seq _ _ | conv _ | call _ =>
    exact (WP.spec_ok _).mpr ⟨ReadPost.refl s hi _, by simp⟩
  | @span rustSpan source hspan =>
    unfold boolean_union_plan.wildcard
    dsimp only
    have hread : Room s ((1 + finite_product_plan.VARIABLE_FUEL.val) * inputs.val + 1) :=
      hr.mono (by simp [fuel_eq, spanBudget, tupleBudget])
    step with tuple_spec s rustSpan.l symbols.tuple inputs finite_product_plan.VARIABLE_FUEL hsy.tuple hi hread
      as ⟨b, t, hp, hexact⟩
    have hp : ReadPost s t (tupleBudget inputs.val) := by simpa [tupleBudget, fuel_eq] using hp
    split
    · rename_i hb
      step with tail_is_unit_spec t rustSpan symbols.unit hsy.unit (hspan.extends (Extends.of_eq hp.nodes))
        hp.inv (hp.room hr) as ⟨tail, out, ht, hend⟩
      refine ⟨hp.trans ht, fun he => ?_⟩
      obtain ⟨hright, hc⟩ := hend he
      have hleft : source.l = (tupleSpan inputs.val none).l := by
        rw [RwLog.Optimized.BooleanUnionPlan.tupleSpan_wildcard]
        exact hspan.l.unique (hexact hb)
      cases source
      simp_all [tupleSpan]
    · exact (WP.spec_ok _).mpr ⟨hp.weaken (Nat.le_add_right (tupleBudget inputs.val) 2), by simp⟩

/-- Arena allowance for checking the encoded source positions. The nested
source tuple syntax may contain a full endpoint per coordinate. Each
accepted coordinate emits exactly one factor descriptor separately. -/
def compileBudget (inputs : Nat) : Nat := slotBudget inputs * inputs + spanBudget inputs

/-- Exact executable product reports. The compact layout has one descriptor
per coordinate, aligned with the canonical source factors. -/
def ReportAt (P : Program) (inputs capacity : Nat) (q : Rel) : finite_product_plan.Report → Prop
  | .Unsupported => True
  | .CapacityLimit => capacity < inputs
  | .Complete product => ∃ slots : List Slot,
      slots.length = inputs ∧ q = fromSlots slots ∧
      FiniteProductPlan.ProductAt product (planOf slots) ∧ product.factors.val.length = inputs ∧
      FiniteProductPlan.denotes product = P.pairs q

theorem ReportAt.complete_exact {P : Program} {inputs capacity : Nat} {q : Rel}
    {product : finite_product_plan.Product} (h : ReportAt P inputs capacity q (.Complete product)) :
    FiniteProductPlan.denotes product = P.pairs q := by
  obtain ⟨_, _, _, _, _, he⟩ := h
  exact he

theorem ReportAt.complete_wellFormed {P : Program} {inputs capacity : Nat} {q : Rel}
    {product : finite_product_plan.Product} (h : ReportAt P inputs capacity q (.Complete product)) :
    (⟨[], []⟩ : Program).WellFormed q := by
  obtain ⟨slots, _, rfl, _, _, _⟩ := h
  exact RwLog.Optimized.BooleanUnionPlan.fromSlots_wellFormed slots

private theorem from_factors_spec (P : Program) (inputs capacity : Usize) (q : Rel)
    (encoded : Vec finite_factors.BoolDomain) (slots : List Slot) (hw : slots.length = inputs.val)
    (hq : q = fromSlots slots) (he : encoded.val.map FiniteFactors.decode = slots.map Slot.factor) :
    finite_product_plan.Product.from_factors encoded ⦃ out =>
      ReportAt P inputs.val capacity.val q (.Complete out) ⦄ := by
  rw [finite_product_plan.Product.from_factors, WP.spec_ok]
  have hplan : FiniteProductPlan.ProductAt ⟨encoded⟩ (planOf slots) :=
    he.trans (RwLog.Optimized.BooleanUnionPlan.factors_planOf slots).symm
  have hden := RwLog.Optimized.BooleanUnionPlan.compile_correct P
    (RwLog.Optimized.BooleanUnionPlan.compile_fromSlots slots)
  refine ⟨slots, hw, hq, hplan, hplan.length.trans hw, ?_⟩
  rw [hq]
  exact hplan.denotes_eq.trans hden

private theorem product_loop_spec (s current : store.Store) (cursor : eval.Expr)
    (symbols : finite_source.Symbols) (inputs capacity : Usize) (P : Program) {source rest : Rel}
    (encoded : Vec finite_factors.BoolDomain) (parsed : List Slot)
    (hsy : SymbolsAt nm symbols) (hencoded : encoded.val.map FiniteFactors.decode = parsed.map Slot.factor)
    (hwidth : parsed.length ≤ inputs.val) (hp : ReadPost s current (slotBudget inputs.val * parsed.length))
    (hcursor : ExprAt nm names current cursor rest)
    (hprefix : ∀ suffix : List Slot, rest = fromSlotsAt inputs.val parsed.length suffix →
      source = fromSlotsAt inputs.val 0 (parsed ++ suffix)) (hr : Room s (compileBudget inputs.val)) :
    boolean_union_plan.try_product_loop current cursor symbols inputs encoded ⦃ report out =>
      ReadPost s out (compileBudget inputs.val) ∧ ReportAt P inputs.val capacity.val source report ⦄ := by
  let work := slotBudget inputs.val
  rw [boolean_union_plan.try_product_loop.eq_def]
  have hlen : encoded.val.length = parsed.length := by
    simpa only [List.length_map] using congrArg List.length hencoded
  have hfull : work * inputs.val ≤ compileBudget inputs.val := Nat.le_add_right _ _
  have hlimit : work * parsed.length ≤ compileBudget inputs.val := (Nat.mul_le_mul_left work hwidth).trans hfull
  have hfail := hp.weaken hlimit
  dsimp only
  split
  · have hmore : encoded.val.length < inputs.val := by scalar_tac
    have hparsed : parsed.length < inputs.val := hlen ▸ hmore
    have hstep : work * parsed.length + work ≤ compileBudget inputs.val := by
      rw [← Nat.mul_succ]
      exact (Nat.mul_le_mul_left work hparsed).trans hfull
    cases hcursor with
    | zero | span _ | or _ _ | seq _ _ | conv _ | call _ =>
      simp [WP.spec_ok, hfail, ReportAt]
    | @and left right sourceLeft sourceRight hleft hright =>
      step with read_slot_spec current left symbols inputs encoded.len hsy hleft hp.inv
        (hp.room (hr.mono hstep)) as ⟨value, out, hread, hslot⟩
      have hpaid : ReadPost s out (work * parsed.length + work) := hp.trans hread
      have hfail := hpaid.weaken hstep
      cases value with
      | none => simp [WP.spec_ok, hfail, ReportAt]
      | some descriptor =>
        obtain ⟨slot, hrel, hcode⟩ := hslot descriptor rfl
        step with Vec.push_spec encoded descriptor (by scalar_tac) as ⟨next, hn⟩
        have hnextLen : next.val.length = encoded.val.length + 1 := by simp [hn]
        have hnewLen : (parsed ++ [slot]).length = parsed.length + 1 := by simp
        have hprefix' (suffix : List Slot) (hs : sourceRight = fromSlotsAt inputs.val (parsed ++ [slot]).length suffix) :
            source = fromSlotsAt inputs.val 0 ((parsed ++ [slot]) ++ suffix) := by
          rw [List.append_assoc]
          apply hprefix (slot :: suffix)
          have hi : encoded.len.val = parsed.length := hlen
          rw [hrel, hi, hs, hnewLen]
          rfl
        have hnextRead : ReadPost s out (work * (parsed ++ [slot]).length) := by
          rw [hnewLen, Nat.mul_succ]
          exact hpaid
        exact product_loop_spec s out right symbols inputs capacity P next (parsed ++ [slot]) hsy
          (by simp [hn, hencoded, hcode]) (by omega) hnextRead
          (hright.extends (Extends.of_eq hread.nodes)) hprefix' hr
  · have hstop : parsed.length = inputs.val := by scalar_tac
    have hroom : Room current (spanBudget inputs.val) := by
      apply hp.room
      rw [hstop]
      exact hr
    step with wildcard_spec current cursor symbols inputs hsy hcursor hp.inv hroom
      as ⟨accepted, out, hread, hshape⟩
    have hpaid : ReadPost s out (compileBudget inputs.val) :=
      (hp.trans hread).weaken (by rw [hstop]; exact Nat.le_refl _)
    split
    · rename_i hyes
      have he : source = fromSlots parsed := by
        have ht := hprefix [] (hshape hyes)
        simpa [fromSlots, hstop] using ht
      step with from_factors_spec P inputs capacity source encoded parsed hstop he hencoded
        as ⟨product, hproduct⟩
      exact ⟨hpaid, hproduct⟩
    · simp [WP.spec_ok, hpaid, ReportAt]
termination_by inputs.val - encoded.val.length
decreasing_by omega

/-- The returned product is an exact report for the whole source query.
Unsupported or over-capacity requests leave the original source available
in the retained arena. -/
theorem try_product_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs capacity : Usize) (P : Program) {source : Rel} (hsy : SymbolsAt nm symbols)
    (hq : ExprAt nm names s query source) (hi : Inv s) (hr : Room s (compileBudget inputs.val)) :
    boolean_union_plan.try_product s query symbols inputs capacity ⦃ report out =>
      Inv out ∧ out.nodes.val = s.nodes.val ∧ out.ticks.val ≤ s.ticks.val + compileBudget inputs.val ∧
        ReportAt P inputs.val capacity.val source report ⦄ := by
  unfold boolean_union_plan.try_product
  split
  · refine (WP.spec_ok _).mpr ⟨hi, rfl, Nat.le_add_right _ _, ?_⟩
    change capacity.val < inputs.val
    scalar_tac
  · refine WP.spec_mono (product_loop_spec s s query symbols inputs capacity P (Vec.new _) [] hsy
      rfl (Nat.zero_le _) (ReadPost.refl s hi _) hq (fun _ h => h) hr) ?_
    rintro ⟨report, out⟩ ⟨post, hreport⟩
    exact ⟨post.inv, post.nodes, post.cost, hreport⟩

end RwLogVerified.BooleanUnionPlan
