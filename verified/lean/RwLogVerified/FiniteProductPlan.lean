import RwLog.Optimized.FiniteProductPlan
import RwLogVerified.FiniteFactors
import RwLogVerified.FiniteSource

/-!
# Extracted guarded Boolean products

The Rust product retains one factor descriptor per tuple coordinate. The
ordered descriptors denote all assignments allowed by the source span.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.FiniteProductPlan

open RwLog.Optimized.FiniteProductPlan (Plan Pin Slot applyPin restrict factors pairs)
open RwLogVerified.FiniteSource (ReadPost SymbolsAt inspect_spec symbol_spec variable_spec binary_sort_spec)

variable {nm : Option Nat → Sym}

private abbrev SlotCode := finite_factors.BoolDomain
private abbrev Product := finite_product_plan.Product

/-- The ordered native domain descriptors are the plan's exact Cartesian
factor layout. -/
def ProductAt {n : Nat} (product : Product) (plan : Plan n) : Prop :=
  product.factors.val.map FiniteFactors.decode = factors plan

/-- The report's whole relation, decoded directly from its ordered factors. -/
def denotes (product : Product) : PRel :=
  {p | ∃ bits, RwLog.Optimized.FiniteFactors.Accepts (product.factors.val.map FiniteFactors.decode) bits ∧
    RwLog.Optimized.FiniteSource.decode product.factors.val.length bits = p}

theorem ProductAt.length {n : Nat} {product : Product} {plan : Plan n}
    (h : ProductAt product plan) : product.factors.val.length = n := by
  simpa only [List.length_map, RwLog.Optimized.FiniteProductPlan.factors_length] using congrArg List.length h

theorem ProductAt.denotes_eq {n : Nat} {product : Product} {plan : Plan n}
    (h : ProductAt product plan) : denotes product = pairs plan := by
  ext p
  rw [RwLog.Optimized.FiniteProductPlan.pairs_decoded]
  change (∃ bits, RwLog.Optimized.FiniteFactors.Accepts _ bits ∧
    RwLog.Optimized.FiniteSource.decode product.factors.val.length bits = p) ↔ _
  rw [h.length, show product.factors.val.map FiniteFactors.decode = factors plan from h]

/-- Borrowing the report exposes its exact ordered factor slice. -/
theorem factors_spec {n : Nat} (product : Product) (plan : Plan n) (h : ProductAt product plan) :
    finite_product_plan.Product.impl.factors product ⦃ out =>
      out.val.length = n ∧ out.val.map FiniteFactors.decode = factors plan ⦄ := by
  rw [finite_product_plan.Product.impl.factors, WP.spec_ok]
  simpa only [Vec.deref, Slice.from_val, ProductAt] using And.intro h.length h

private theorem ProductAt.coordinate {n : Nat} {product : Product} {plan : Plan n}
    (h : ProductAt product plan) (i : Nat) (hi : i < n) :
    FiniteFactors.decode (product.factors.val[i]'(h.length.symm ▸ hi)) = plan[i].factor := by
  have hm := congrArg (fun xs : List (List Bool) => xs[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (h.length.symm ▸ hi), Option.map_some,
    factors, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hm
  exact hm

private theorem narrow_slot (slot : Slot) (bit : Bool) :
    FiniteFactors.narrow slot.factor (some bit) = (slot.pin bit).factor := by
  cases slot with
  | free | conflict => cases bit <;> decide
  | fixed previous => cases previous <;> cases bit <;> decide

private theorem ProductAt.set {n : Nat} {product next : Product} {plan : Plan n}
    (h : ProductAt product plan) (i : Usize) (hi : i.val < n) (bit : Bool)
    (updated : SlotCode) (hout : next.factors.val = product.factors.val.set i.val updated)
    (hu : FiniteFactors.decode updated = (plan[i.val].pin bit).factor) :
    ProductAt next (applyPin plan ⟨⟨i.val, hi⟩, bit⟩) := by
  have hlen : next.factors.val.length = n := by rw [hout, List.length_set, h.length]
  apply List.ext_getElem (by simp [hlen])
  intro j hj₁ hj₂
  have hj : j < n := by simpa [hlen] using hj₁
  simp only [List.getElem_map, factors, List.getElem_ofFn]
  change FiniteFactors.decode (next.factors.val[j]'(hlen.symm ▸ hj)) =
    ((applyPin plan ⟨⟨i.val, hi⟩, bit⟩)[j]'hj).factor
  by_cases hij : i.val = j
  · subst j
    have he : next.factors.val[i.val]? = some updated := by
      rw [hout, List.getElem?_set_self (h.length.symm ▸ hi)]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hi), Option.some.injEq] at he
    rw [he]
    have hs : (applyPin plan ⟨⟨i.val, hi⟩, bit⟩)[i.val] = plan[i.val].pin bit :=
      Vector.getElem_set_self hi
    rw [hs]
    exact hu
  · have he : next.factors.val[j]? = product.factors.val[j]? := by
      rw [hout, List.getElem?_set_ne hij]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hj), List.getElem?_eq_getElem (h.length.symm ▸ hj),
      Option.some.injEq] at he
    rw [he]
    have hs : (applyPin plan ⟨⟨i.val, hi⟩, bit⟩)[j] = plan[j] := Vector.getElem_set_ne hi hj hij
    rw [hs]
    exact h.coordinate j hj

/-- Out-of-range requests leave the product unchanged. A successful request
updates exactly the certified plan's one coordinate. -/
theorem restrict_at_spec {n : Nat} (product : Product) (plan : Plan n) (index : Usize) (bit : Bool)
    (h : ProductAt product plan) : finite_product_plan.Product.restrict_at product index bit ⦃ b next =>
      if hi : index.val < n then b = true ∧ ProductAt next (applyPin plan ⟨⟨index.val, hi⟩, bit⟩)
      else b = false ∧ next = product ⦄ := by
  unfold finite_product_plan.Product.restrict_at
  dsimp only
  split
  · have hn : ¬ index.val < n := by have := h.length; scalar_tac
    simp [WP.spec_ok, hn]
  · have hb : index.val < product.factors.val.length := by scalar_tac
    have hi := h.length ▸ hb
    step with Vec.index_mut_usize_spec product.factors index hb as ⟨old, put, hold, hput⟩
    step with FiniteFactors.restrict_factor_spec old (some bit) as ⟨updated, hu⟩
    rw [dite_eq_left hi]
    apply h.set index hi bit updated
    · change (put updated).val = product.factors.val.set index.val updated
      rw [hput, Vec.set_val_eq]
    · rw [hu, hold, h.coordinate index.val hi]
      exact narrow_slot _ _

private theorem fuel_eq : finite_product_plan.VARIABLE_FUEL.val = 65 := by
  unfold finite_product_plan.VARIABLE_FUEL
  scalar_tac

private theorem read_pin_spec (s : store.Store) (term : store.TermId) (symbols : finite_source.Symbols)
    (hsy : SymbolsAt nm symbols) (hi : Inv s) (hr : Room s 69) :
    finite_product_plan.read_pin s term symbols ⦃ result out => ReadPost s out 69 ∧
      ∀ index bit, result = some (index, bit) →
        Repr nm s.nodes.val term.val (RwLog.Optimized.FiniteSource.pin index.val bit) ⦄ := by
  unfold finite_product_plan.read_pin
  step with inspect_spec s term hi (hr.mono (by omega)) as ⟨node, s1, hn, h1⟩
  have hp := h1.weaken (by omega : 1 ≤ 69)
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some node =>
    cases node with
    | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hp]
    | App head literal =>
      step with inspect_spec s1 head h1.inv ((hr.next h1.cost (by omega : 1 ≤ 69)).mono (by omega))
        as ⟨node, s2, hnode, h2⟩
      have h12 := h1.trans h2
      have hp := h12.weaken (by omega : 1 + 1 ≤ 69)
      cases node with
      | none => simp [WP.spec_ok, hp]
      | some node =>
        cases node with
        | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hp]
        | App op var =>
          step with symbol_spec (nm := nm) s2 op symbols.ne h2.inv
            ((hr.next h12.cost (by omega : 1 + 1 ≤ 69)).mono (by omega)) as ⟨b, s3, h3, hop⟩
          have h13 := h12.trans h3
          have hp := h13.weaken (by omega : 1 + 1 + 1 ≤ 69)
          split
          · rename_i htrue
            have hroom : Room s3 finite_product_plan.VARIABLE_FUEL.val :=
              h13.room (hr.mono (by rw [fuel_eq]; omega))
            step with variable_spec s3 var finite_product_plan.VARIABLE_FUEL h3.inv hroom
              as ⟨assigned, s4, h4, hv⟩
            have h14 := h13.trans h4
            have hp := h14.weaken (by rw [fuel_eq]; omega :
              1 + 1 + 1 + finite_product_plan.VARIABLE_FUEL.val ≤ 69)
            cases assigned with
            | none => simp [WP.spec_ok, hp]
            | some index =>
              have hroom : Room s4 1 := h14.room (hr.mono (by rw [fuel_eq]))
              step with inspect_spec s4 literal h4.inv hroom as ⟨node, s5, hliteral, h5⟩
              have hp : ReadPost s s5 69 := (h14.trans h5).weaken (by rw [fuel_eq])
              have hopAt : Repr nm s.nodes.val op.val (.sym neSym) :=
                h12.nodes ▸ (hsy.ne ▸ hop htrue)
              have hhead : Repr nm s.nodes.val head.val (.app (.sym neSym) (.var index.val)) :=
                .app (h1.nodes ▸ hnode.symm) hopAt (.var (h13.nodes ▸ hv _ rfl))
              cases node with
              | none => simp [WP.spec_ok, hp]
              | some node =>
                cases node with
                | V0 | VL _ | VR _ | App _ _ | Nil => simp [WP.spec_ok, hp]
                | Sym found =>
                  dsimp only
                  split
                  · rename_i he
                    subst found
                    rw [WP.spec_ok]
                    refine ⟨hp, fun i bit he => ?_⟩
                    cases he
                    have hbit := Repr.sym (nm := nm) (h14.nodes ▸ hliteral.symm)
                    rw [hsy.bit0] at hbit
                    exact .app hn.symm hhead hbit
                  · split
                    · rename_i he
                      subst found
                      rw [WP.spec_ok]
                      refine ⟨hp, fun i bit he => ?_⟩
                      cases he
                      have hbit := Repr.sym (nm := nm) (h14.nodes ▸ hliteral.symm)
                      rw [hsy.bit1] at hbit
                      exact .app hn.symm hhead hbit
                    · simp [WP.spec_ok, hp]
          · simp [WP.spec_ok, hp]

private theorem restrict_append {n : Nat} (plan : Plan n) (parsed suffix : List (Pin n)) :
    (restrict (restrict plan parsed).1 suffix).1 = (restrict plan (parsed ++ suffix)).1 := by
  induction parsed generalizing plan with
  | nil => rfl
  | cons pin rest ih => exact ih (applyPin plan pin)

private def pinsBudget (source : List Pat) : Nat := 70 * source.length + 1

private theorem apply_pins_spec (s : store.Store) (list : store.TermId) (symbols : finite_source.Symbols)
    (product : Product) {n : Nat} {plan : Plan n} {source : List Pat} (hsy : SymbolsAt nm symbols)
    (hplan : ProductAt product plan) (hrepr : Repr nm s.nodes.val list.val (encList (nm none) source))
    (hi : Inv s) (hr : Room s (pinsBudget source)) :
    finite_product_plan.apply_pins s list symbols product ⦃ b out result =>
      ReadPost s out (pinsBudget source) ∧ (b = true → ∃ pins : List (Pin n),
        source = pins.map Pin.source ∧ ProductAt result (restrict plan pins).1) ⦄ := by
  unfold finite_product_plan.apply_pins finite_product_plan.apply_pins_loop
  apply loop.spec_decr_nat (fun state : store.TermId × store.Store × Product => state.1.val)
    (fun state => ∃ (parsed : List (Pin n)) (remaining : List Pat),
      source = parsed.map Pin.source ++ remaining ∧
      Repr nm s.nodes.val state.1.val (encList (nm none) remaining) ∧
      ReadPost s state.2.1 (70 * parsed.length) ∧ ProductAt state.2.2 (restrict plan parsed).1)
  · rintro ⟨cursor, current, factors⟩ ⟨parsed, remaining, hs, hlist, hp, hproduct⟩
    unfold finite_product_plan.apply_pins_loop.body
    dsimp only at hs hlist hp hproduct ⊢
    have hsum : source.length = parsed.length + remaining.length := by simp [hs]
    have hlocal : Room current 1 := hp.room (hr.mono (by unfold pinsBudget; omega))
    step with inspect_spec current cursor hp.inv hlocal as ⟨node, s1, hn, h1⟩
    have h01 := hp.trans h1
    have hfail := h01.weaken (by unfold pinsBudget; omega : 70 * parsed.length + 1 ≤ pinsBudget source)
    cases node with
    | none => simp [WP.spec_ok, hfail]
    | some node =>
      cases node with
      | V0 | VL _ | VR _ | Sym _ => simp [WP.spec_ok, hfail]
      | Nil =>
        have hz : remaining = [] := encList_of_not_app hlist (hp.nodes ▸ hn.symm) (by intro a b h; cases h)
        rw [WP.spec_ok]
        exact ⟨hfail, fun _ => ⟨parsed, by simp [hs, hz], hproduct⟩⟩
      | App test rest =>
        have hnode := hp.nodes ▸ hn.symm
        obtain ⟨p, remaining', hshape, htest, hrest⟩ := encList_of_app hlist hnode
        have hlen : remaining.length = remaining'.length + 1 := by simp [hshape]
        have hroom : Room s1 69 := h01.room (hr.mono (by unfold pinsBudget; omega))
        step with read_pin_spec s1 test symbols hsy h1.inv hroom as ⟨operand, s2, h2, hread⟩
        have h02 : ReadPost s s2 (70 * parsed.length + 70) := h01.trans h2
        have hfail := h02.weaken (by unfold pinsBudget; omega : 70 * parsed.length + 70 ≤ pinsBudget source)
        cases operand with
        | none => simp [WP.spec_ok, hfail]
        | some id =>
          obtain ⟨index, bit⟩ := id
          dsimp only
          step with restrict_at_spec factors (restrict plan parsed).1 index bit hproduct as ⟨b, out, hu⟩
          by_cases hb : index.val < n
          · rw [dite_eq_left hb] at hu
            obtain ⟨rfl, hupdated⟩ := hu
            let pin : Pin n := ⟨⟨index.val, hb⟩, bit⟩
            have hpat : p = pin.source := htest.unique (h01.nodes ▸ hread index bit rfl)
            have hnext : rest.val < cursor.val :=
              (hp.inv.shape.fits cursor.val (.App test rest) hn.symm).2
            simp only [↓reduceIte, WP.spec_ok]
            refine ⟨⟨parsed ++ [pin], remaining', by simp [hs, hshape, hpat, List.append_assoc], hrest,
              ?_, ?_⟩, hnext⟩
            · exact h02.weaken (by simp; omega)
            · rw [← restrict_append]
              exact hupdated
          · rw [dite_eq_right hb] at hu
            obtain ⟨rfl, rfl⟩ := hu
            simp [WP.spec_ok, hfail]
  · exact ⟨[], source, rfl, hrepr, ReadPost.refl s hi _, hplan⟩

/-- Budget for structural recognition and the single pass over source pins. -/
def compileBudget (n : Nat) (source : Span) : Nat :=
  RwLogVerified.FiniteSource.spanReadBudget n 65 + pinsBudget source.c

/-- A successful native report retains the entire guarded source relation
with exactly one descriptor per coordinate. The search width is a caller
resource bound, and unsupported syntax stays available for fallback. -/
theorem try_product_spec (s : store.Store) (sorts : Slice sort_decision.Declaration)
    (span : span.Span) (symbols : finite_source.Symbols) (inputs capacity : Usize)
    {P : Program} {source : Span} (hnm : Function.Injective nm) (hsy : SymbolsAt nm symbols)
    (hs : SortDecision.SortsAt nm sorts P.sorts) (hspan : SpanAt nm s.nodes.val span source)
    (hi : Inv s) (hr : Room s (compileBudget inputs.val source)) :
    finite_product_plan.try_product s sorts span symbols inputs capacity ⦃ report out =>
      Inv out ∧ out.nodes.val = s.nodes.val ∧ out.ticks.val ≤ s.ticks.val + compileBudget inputs.val source ∧
      match report with
      | .Unsupported => True
      | .CapacityLimit => capacity.val < inputs.val
      | .Complete product => ∃ plan : Plan inputs.val,
          RwLog.Optimized.FiniteProductPlan.compile P inputs.val source = some (plan, source.c.length - inputs.val) ∧
          ProductAt product plan ∧ product.factors.val.length = inputs.val ∧ denotes product = P.pairs (.span source) ⦄ := by
  unfold finite_product_plan.try_product
  split
  · rw [WP.spec_ok]
    exact ⟨hi, rfl, by omega, by scalar_tac⟩
  · step with binary_sort_spec hnm sorts P.sorts hs symbols hsy as ⟨isBit, hsort⟩
    split
    · rename_i hyes
      let fuel := finite_product_plan.VARIABLE_FUEL
      let readCost := RwLogVerified.FiniteSource.spanReadBudget inputs.val fuel.val
      have hsum : readCost + pinsBudget source.c = compileBudget inputs.val source := by
        simp only [compileBudget, readCost, fuel, fuel_eq]
      have hread : readCost ≤ compileBudget inputs.val source := by rw [← hsum]; omega
      step with RwLogVerified.FiniteSource.span_tests_spec s span symbols inputs fuel hsy hspan hi
        (hr.mono hread) as ⟨testList, s1, h1, htests⟩
      cases testList with
      | none =>
        rw [WP.spec_ok]
        have hp := h1.weaken hread
        exact ⟨hp.inv, hp.nodes, hp.cost, trivial⟩
      | some tests =>
        obtain ⟨rest, hl, hright, hc, hrest⟩ := htests tests rfl
        have hcost : readCost + pinsBudget rest ≤ compileBudget inputs.val source := by
          rw [← hsum, hc, pinsBudget, pinsBudget, List.length_append]
          omega
        step with FiniteFactors.unrestricted_spec inputs as ⟨vec, hvec⟩
        let unrestricted := RwLog.Optimized.FiniteProductPlan.unrestricted inputs.val
        have hvec' : ProductAt ⟨vec⟩ unrestricted :=
          hvec.trans (RwLog.Optimized.FiniteProductPlan.unrestricted_factors _).symm
        step with apply_pins_spec s1 tests symbols ⟨vec⟩ hsy hvec' hrest h1.inv
          (h1.room (hr.mono hcost)) as ⟨result, s2, product, h2, hpins⟩
        have hp := (h1.trans h2).weaken hcost
        split
        · rename_i haccepted
          obtain ⟨pins, hrest, hproduct⟩ := hpins haccepted
          let plan := (restrict unrestricted pins).1
          have hg : (RwLog.Optimized.FiniteSource.guards inputs.val).length = inputs.val := by
            simp [RwLog.Optimized.FiniteSource.guards]
          have htake : source.c.take inputs.val = RwLog.Optimized.FiniteSource.guards inputs.val :=
            hc ▸ List.take_left' hg
          have hdrop : source.c.drop inputs.val = pins.map Pin.source :=
            (hc ▸ List.drop_left' hg).trans hrest
          have hcompile : RwLog.Optimized.FiniteProductPlan.compile P inputs.val source =
              some (restrict unrestricted pins) := by
            simp [RwLog.Optimized.FiniteProductPlan.compile, hsort hyes, hl, hright, htake, hdrop, unrestricted]
          have hw := RwLog.Optimized.FiniteProductPlan.compile_work hcompile
          rw [WP.spec_ok]
          refine ⟨hp.inv, hp.nodes, hp.cost, plan, ?_, hproduct, hproduct.length,
            hproduct.denotes_eq.trans (RwLog.Optimized.FiniteProductPlan.compile_correct hcompile)⟩
          simpa only [← hw, plan, Prod.eta] using hcompile
        · rw [WP.spec_ok]
          exact ⟨hp.inv, hp.nodes, hp.cost, trivial⟩
    · rw [WP.spec_ok]
      exact ⟨hi, rfl, by omega, trivial⟩

end RwLogVerified.FiniteProductPlan
