import RwLog.Optimized.BooleanUnionSolver
import RwLogVerified.BooleanUnionPlan
import RwLogVerified.FiniteSolver

/-!
# Extracted finite solving over legal Boolean unions

The native solver first recognizes the exact union product. Its circuit
then includes the product's factor conditions and the unguarded source
test span. A negative result refutes the unrestricted source relation.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.BooleanUnionSolver

open RwLog.Optimized.FiniteSolver (Circuit)
open RwLog.Optimized.FiniteProductPlan (Plan Slot)
open RwLog.Optimized.BooleanUnionSolver (slotCircuit conjunction guardedGates productCircuit)
open RwLogVerified.FiniteSolver (GateAt RowsAt)
open RwLogVerified.FiniteSource (Emitted ReadPost SymbolsAt push_bounded_spec symbol_spec tuple_spec tests_bounded_spec testsBudget residual_same)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def slotOf : finite_factors.BoolDomain → Slot
  | .Both => .free
  | .OnlyFalse => .fixed false
  | .OnlyTrue => .fixed true
  | .Empty => .conflict

private theorem decode_slot (domain : finite_factors.BoolDomain) :
    FiniteFactors.decode domain = (slotOf domain).factor := by cases domain <;> rfl

private theorem factor_inj : Function.Injective Slot.factor := by
  intro a b h
  cases a <;> cases b <;> simp_all [Slot.factor]

private theorem slot_gate_spec {n : Nat} (domain : finite_factors.BoolDomain) (index : Usize)
    (gates : Vec finite_solver.Gate) (capacity : Usize) {before : List (Circuit n)}
    (hi : index.val < n) (hrows : RowsAt n gates.val before) :
    boolean_union_solver.slot_gate domain index gates capacity ⦃ result out =>
      out.val.length ≤ max gates.val.length capacity.val ∧ match result with
      | .Err _ => True
      | .Ok cursor => Nonempty (Emitted before out cursor (slotCircuit ⟨index.val, hi⟩ (slotOf domain))) ⦄ := by
  cases domain with
  | Both => exact push_bounded_spec gates capacity (.Const true) hrows (.const true)
  | Empty => exact push_bounded_spec gates capacity (.Const false) hrows (.const false)
  | OnlyTrue => exact push_bounded_spec gates capacity (.Input index) hrows (.input index hi)
  | OnlyFalse =>
    unfold boolean_union_solver.slot_gate
    step with push_bounded_spec gates capacity (.Input index) hrows (.input index hi) as ⟨first, g1, hcap, hp⟩
    cases first with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same]
      omega
    | Ok cursor =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨row⟩ := hp
      step with push_bounded_spec g1 capacity (.Neg cursor) row.rows (.neg row.at_output) as ⟨result, out, hbound, hresult⟩
      refine ⟨hbound.trans (max_le hcap (Nat.le_max_right _ _)), ?_⟩
      cases result with
      | Err _ => trivial
      | Ok _ =>
        obtain ⟨last⟩ := hresult
        exact ⟨last.from_earlier row.added⟩

private theorem position_factor {n : Nat} (fs : Slice finite_factors.BoolDomain) (plan : Plan n)
    (h : fs.val.map FiniteFactors.decode = RwLog.Optimized.FiniteProductPlan.factors plan)
    (index : Usize) (hi : index.val < n) (domain : finite_factors.BoolDomain)
    (hd : fs.val[index.val]? = some domain) : slotOf domain = plan[index.val] := by
  apply factor_inj
  have he := congrArg (fun rows : List (List Bool) => rows[index.val]?) h
  simp only [List.getElem?_map, hd, Option.map_some, RwLog.Optimized.FiniteProductPlan.factors,
    List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at he
  rw [← decode_slot, he]
  rfl

private def suffixCircuit {n : Nat} (plan : Plan n) (start : Nat) : Circuit n :=
  conjunction ((guardedGates plan).drop start)

private theorem suffix_succ {n : Nat} (plan : Plan n) (i : Usize) (hi : i.val < n) :
    suffixCircuit plan i.val = (slotCircuit ⟨i.val, hi⟩ plan[i.val]).conj
      (suffixCircuit plan (i.val + 1)) := by
  unfold suffixCircuit
  have hlen : i.val < (guardedGates plan).length := by
    simpa only [RwLog.Optimized.BooleanUnionSolver.guardedGates_length] using hi
  rw [List.drop_eq_getElem_cons hlen]
  have he : (guardedGates plan)[i.val] = slotCircuit ⟨i.val, hi⟩ plan[i.val] := by
    simp [guardedGates]
  rw [he]
  rfl

private theorem product_gates_spec {n : Nat} (factors : Slice finite_factors.BoolDomain)
    (gates : Vec finite_solver.Gate) (capacity : Usize) (plan : Plan n) {before : List (Circuit n)}
    (hplan : factors.val.map FiniteFactors.decode = RwLog.Optimized.FiniteProductPlan.factors plan)
    (hrows : RowsAt n gates.val before) :
    boolean_union_solver.product_gates factors gates capacity ⦃ result out =>
      out.val.length ≤ max gates.val.length capacity.val ∧ match result with
      | .Err _ => True
      | .Ok cursor => Nonempty (Emitted before out cursor (productCircuit plan)) ⦄ := by
  unfold boolean_union_solver.product_gates
  have hlen : factors.val.length = n := by
    simpa only [List.length_map, RwLog.Optimized.FiniteProductPlan.factors_length] using congrArg List.length hplan
  step with push_bounded_spec gates capacity (.Const true) hrows (.const true) as ⟨start, initial, hcap, hinit⟩
  cases start with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same]
    omega
  | Ok output =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold boolean_union_solver.product_gates_loop
    apply loop.spec_decr_nat
      (fun c : Vec finite_solver.Gate × Usize × Usize => c.2.2.val)
      (fun c => c.2.2.val ≤ n ∧ c.1.val.length ≤ max gates.val.length capacity.val ∧
        Nonempty (Emitted before c.1 c.2.1 (suffixCircuit plan c.2.2.val)))
    · rintro ⟨current, output, index⟩ ⟨hindex, hcurrent, ⟨row⟩⟩
      unfold boolean_union_solver.product_gates_loop.body
      dsimp only at hindex hcurrent row ⊢
      split
      · rename_i hz
        have hzero : index.val = 0 := by scalar_tac
        rw [WP.spec_ok]
        refine ⟨hcurrent, ⟨?_⟩⟩
        simpa only [hzero, suffixCircuit, List.drop_zero, productCircuit] using row
      · rename_i hnz
        have hpositive : 0 < index.val := by scalar_tac
        step with Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val + 1 = index.val := by scalar_tac
        have hi : next.val < n := by omega
        have hf : next.val < factors.val.length := hlen.symm ▸ hi
        step with Slice.index_usize_spec factors next hf as ⟨domain, hdom⟩
        have hd : factors.val[next.val]? = some domain := by rw [List.getElem?_eq_getElem hf, ← hdom]
        have heq := position_factor factors plan hplan next hi domain hd
        step with slot_gate_spec domain next current capacity hi row.rows as ⟨emitted, gates1, hb, hemit⟩
        have hb1 := hb.trans (max_le hcurrent (Nat.le_max_right _ _))
        cases emitted with
        | Err error => exact (WP.spec_ok _).mpr ⟨hb1, trivial⟩
        | Ok coordinate =>
          obtain ⟨slotRow⟩ := hemit
          step with push_bounded_spec gates1 capacity (.Conj coordinate output) slotRow.rows
            (.conj slotRow.at_output (slotRow.earlier row.at_output)) as ⟨last, gates2, hb, hlast⟩
          have hb2 := hb.trans (max_le hb1 (Nat.le_max_right _ _))
          cases last with
          | Err error => exact (WP.spec_ok _).mpr ⟨hb2, trivial⟩
          | Ok cursor =>
            obtain ⟨newRow⟩ := hlast
            rw [WP.spec_ok]
            have hrow : Emitted before gates2 cursor (suffixCircuit plan next.val) := by
              rw [suffix_succ plan next hi, hnext, ← heq]
              exact (newRow.from_earlier slotRow.added).from_earlier row.added
            have hdecreases : next.val < index.val := by omega
            exact ⟨Nat.le_of_lt hi, hb2, ⟨hrow⟩, hdecreases⟩
    · have hl : (Slice.len factors).val = n := hlen
      obtain ⟨initRow⟩ := hinit
      have hd : (guardedGates plan).drop n = [] :=
        List.drop_eq_nil_of_le (RwLog.Optimized.BooleanUnionSolver.guardedGates_length plan).le
      have he : suffixCircuit plan (Slice.len factors).val = Circuit.const true := by
        rw [suffixCircuit, hl, hd]
        rfl
      exact ⟨hl.le, hcap, ⟨he.symm ▸ initRow⟩⟩

private def bareBudget (n : Nat) (source : Span) : Nat := 8 * n + 2 + testsBudget source.c

private theorem compile_tests_spec (s : store.Store) (span : span.Span) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize)
    {source : Span} {before : List (Circuit inputs.val)} (hsy : SymbolsAt nm symbols)
    (hspan : SpanAt nm s.nodes.val span source) (hrows : RowsAt inputs.val gates.val before)
    (hi : Inv s) (hr : Room s (bareBudget inputs.val source)) :
    boolean_union_solver.compile_tests s span symbols inputs gates capacity ⦃ result out rows =>
      ReadPost s out (bareBudget inputs.val source) ∧ rows.val.length ≤ max gates.val.length capacity.val ∧
        ∀ output, result = .Ok output → ∃ test,
        RwLog.Optimized.FiniteSource.compileTupleTests inputs.val source = some test ∧
          Nonempty (Emitted before rows output test) ⦄ := by
  unfold boolean_union_solver.compile_tests
  have hbudget : (1 + (7#usize).val) * inputs.val + 1 ≤ bareBudget inputs.val source := by
    unfold bareBudget
    scalar_tac
  step with tuple_spec s span.l symbols.tuple inputs 7#usize hsy.tuple hi (hr.mono hbudget)
    as ⟨b, t, hp, hl⟩
  split
  · rename_i hb
    have hlocal : Room t 1 := hp.room (hr.mono (by unfold bareBudget; scalar_tac))
    step with symbol_spec (nm := nm) t span.r symbols.unit hp.inv hlocal as ⟨b, u, ht, hr'⟩
    have hread := hp.trans ht
    have hbound : (1 + (7#usize).val) * inputs.val + 1 + 1 + testsBudget source.c ≤
        bareBudget inputs.val source := by unfold bareBudget; scalar_tac
    split
    · rename_i hu
      refine WP.spec_mono (tests_bounded_spec u span.c symbols inputs gates capacity hsy (hread.repr hspan.c)
        hrows ht.inv (hread.room (hr.mono hbound))) ?_
      rintro ⟨result, out, rows⟩ ⟨hp', hcap, hall⟩
      refine ⟨(hread.trans hp').weaken hbound, hcap, fun output he => ?_⟩
      obtain ⟨test, htest, hemit⟩ := hall output he
      have hleft := hspan.l.unique (hl hb)
      have hright : Repr nm t.nodes.val span.r.val RwLog.Optimized.FiniteSource.resultPattern := by
        simpa [RwLog.Optimized.FiniteSource.resultPattern, hsy.unit] using hr' hu
      have heright := hspan.r.unique (hp.nodes ▸ hright)
      exact ⟨test, by simp [RwLog.Optimized.FiniteSource.compileTupleTests, hleft, heright, htest], hemit⟩
    · have hfail := hread.weaken (by exact Nat.le_trans (Nat.le_add_right _ _) hbound)
      simp [WP.spec_ok, hfail]
  · have hfail := hp.weaken hbudget
    simp [WP.spec_ok, hfail]

private theorem compile_gates_spec (s : store.Store) (product : finite_product_plan.Product)
    (span : span.Span) (symbols : finite_source.Symbols) (inputs : Usize)
    (gates : Vec finite_solver.Gate) (capacity : Usize) {domain : Rel} {source : Span}
    {plan : Plan inputs.val} {before : List (Circuit inputs.val)} (hsy : SymbolsAt nm symbols)
    (hspan : SpanAt nm s.nodes.val span source)
    (hplan : RwLog.Optimized.BooleanUnionPlan.compile inputs.val domain = some plan)
    (hproduct : FiniteProductPlan.ProductAt product plan)
    (hrows : RowsAt inputs.val gates.val before) (hi : Inv s) (hr : Room s (bareBudget inputs.val source)) :
    boolean_union_solver.compile_gates s product span symbols inputs gates capacity ⦃ result out rows =>
      ReadPost s out (bareBudget inputs.val source) ∧ rows.val.length ≤ max gates.val.length capacity.val ∧
        ∀ output, result = .Ok output → ∃ c,
        RwLog.Optimized.BooleanUnionSolver.compile inputs.val (.and domain (.span source)) = some c ∧
          Nonempty (Emitted before rows output c) ⦄ := by
  unfold boolean_union_solver.compile_gates
  step with FiniteProductPlan.factors_spec product plan hproduct as ⟨factors, _, hfactors⟩
  step with product_gates_spec factors gates capacity plan hfactors hrows as ⟨guard, current, hcapg, hg⟩
  cases guard with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, ReadPost.refl s hi]
    omega
  | Ok guard =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨guardRow⟩ := hg
    step with compile_tests_spec s span symbols inputs current capacity hsy hspan guardRow.rows hi hr
      as ⟨test, out, rows, hpost, hcapr, ht⟩
    have hcapTest := hcapr.trans (max_le hcapg (Nat.le_max_right _ _))
    cases test with
    | Err error =>
      simp [residual_same, hpost]
      omega
    | Ok test =>
      obtain ⟨testCircuit, htest, ⟨testRow⟩⟩ := ht test rfl
      step with push_bounded_spec rows capacity (.Conj guard test) testRow.rows
        (.conj (testRow.earlier guardRow.at_output) testRow.at_output) as ⟨result, final, hcapFin, hf⟩
      refine ⟨hpost, hcapFin.trans (max_le hcapTest (Nat.le_max_right _ _)), fun output he => ?_⟩
      obtain rfl := he
      obtain ⟨row⟩ := hf
      exact ⟨_, by simp [RwLog.Optimized.BooleanUnionSolver.compile, hplan, htest],
        ⟨(row.from_earlier testRow.added).from_earlier guardRow.added⟩⟩

private theorem cast_product_at {product : finite_product_plan.Product} {n : Nat} (slots : List Slot)
    (h : slots.length = n) (hl : FiniteProductPlan.ProductAt product (RwLog.Optimized.BooleanUnionPlan.planOf slots)) :
    FiniteProductPlan.ProductAt product ((RwLog.Optimized.BooleanUnionPlan.planOf slots).cast h) := by
  subst n
  exact hl

private theorem compile_cast {n : Nat} (slots : List Slot) (h : slots.length = n) :
    RwLog.Optimized.BooleanUnionPlan.compile n (RwLog.Optimized.BooleanUnionPlan.fromSlots slots) =
      some ((RwLog.Optimized.BooleanUnionPlan.planOf slots).cast h) := by
  subst n
  exact RwLog.Optimized.BooleanUnionPlan.compile_fromSlots slots

/-- The arena work consists of recognizing the legal Boolean domain and
compiling the tuple-shaped test span. -/
def compileBudget (inputs : Nat) : Rel → Nat
  | .and _ (.span tests) => RwLogVerified.BooleanUnionPlan.compileBudget inputs + bareBudget inputs tests
  | _ => 0

/-- A completed solver observation is a source witness or a refutation of
all source pairs. A decline carries no solver visits. -/
def Observed (P : Program) (q : Rel) (inputs capacity : Nat)
    (decision : finite_source.Decision) (work : boolean_union_solver.Work) : Prop :=
  work.gate_rows.val ≤ capacity ∧ work.visits.val ≤ 2 ^ (inputs + 1) - 1 ∧
    match decision with
    | .Unsupported | .CapacityLimit => work.visits.val = 0
    | .Refuted => P.pairs q = ∅
    | .Witness bits => bits.val.length = inputs ∧
        RwLog.Optimized.FiniteSource.decode inputs bits.val ∈ P.pairs q

private theorem solve_source_spec (rust : finite_solver.Circuit) {P : Program} {q : Rel}
    {model : Circuit rust.inputs.val} (hvalid : FiniteSolver.Valid rust) (hmodel : FiniteSolver.Interprets rust model)
    (hcompile : RwLog.Optimized.BooleanUnionSolver.compile rust.inputs.val q = some model) :
    finite_solver.solve rust ⦃ witness visits =>
      visits.val ≤ 2 ^ (rust.inputs.val + 1) - 1 ∧
        match witness with
        | none => P.pairs q = ∅
        | some bits => bits.val.length = rust.inputs.val ∧
            RwLog.Optimized.FiniteSource.decode rust.inputs.val bits.val ∈ P.pairs q ⦄ := by
  refine WP.spec_mono (FiniteSolver.solve_decision_spec rust hvalid hmodel) ?_
  rintro ⟨witness, visits⟩ ⟨hb, hs⟩
  refine ⟨hb, ?_⟩
  cases witness with
  | none =>
    have hn : RwLog.Optimized.FiniteSolver.solve model = none := by
      cases he : RwLog.Optimized.FiniteSolver.solve model with
      | none => rfl
      | some bits => exact (hs ⟨_, (RwLog.Optimized.FiniteSolver.solve_some he).2⟩).elim
    apply (RwLog.Optimized.BooleanUnionSolver.solve_none_iff P hcompile).mp
    simp [RwLog.Optimized.FiniteSolver.solveEncoded, hn]
  | some bits => exact ⟨hs.1, ((RwLog.Optimized.BooleanUnionSolver.compile_correct P hcompile).2 _).mp hs.2⟩

/-- The native lowering and checked solver preserve exact source witnesses and
refutations. An unsupported or over-capacity attempt leaves the source arena
available for ordinary evaluation. -/
theorem try_decide_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs capacity : Usize) (P : Program) {q : Rel} (hsy : SymbolsAt nm symbols)
    (hq : ExprAt nm names s query q) (hi : Inv s) (hr : Room s (compileBudget inputs.val q)) :
    boolean_union_solver.try_decide s query symbols inputs capacity ⦃ report out =>
      ReadPost s out (compileBudget inputs.val q) ∧ Observed P q inputs.val capacity.val report.1 report.2 ⦄ := by
  unfold boolean_union_solver.try_decide
  split
  · exact (WP.spec_ok _).mpr ⟨.refl s hi _, by simp [Observed, boolean_union_solver.NO_WORK]⟩
  · cases hq with
    | zero | span _ | or _ _ | seq _ _ | conv _ | call _ =>
      exact (WP.spec_ok _).mpr ⟨.refl s hi _, by simp [Observed, boolean_union_solver.NO_WORK]⟩
    | @and encodedDomain encodedResidual domain residual hd ht =>
      cases ht with
      | zero | or _ _ | and _ _ | seq _ _ | conv _ | call _ =>
        exact (WP.spec_ok _).mpr ⟨.refl s hi _, by simp [Observed, boolean_union_solver.NO_WORK]⟩
      | @span raw tests htests =>
        let domainBudget := RwLogVerified.BooleanUnionPlan.compileBudget inputs.val
        have hdomainRoom : Room s domainBudget := hr.mono (Nat.le_add_right _ _)
        step with RwLogVerified.BooleanUnionPlan.try_product_spec s encodedDomain symbols inputs inputs P hsy
          hd hi hdomainRoom as ⟨report, current, hinv, hnodes, hticks, hreport⟩
        have hcurrent : ReadPost s current domainBudget := ⟨hinv, hnodes, hticks⟩
        have hfallback := hcurrent.weaken (Nat.le_add_right domainBudget (bareBudget inputs.val tests))
        cases report with
        | Unsupported | CapacityLimit =>
          exact (WP.spec_ok _).mpr ⟨hfallback, by simp [Observed, boolean_union_solver.NO_WORK]⟩
        | Complete product =>
          obtain ⟨slots, hwidth, hdq, hp, _, _⟩ := hreport
          have hsource : RwLog.Optimized.BooleanUnionPlan.compile inputs.val domain =
              some ((RwLog.Optimized.BooleanUnionPlan.planOf slots).cast hwidth) := by
            rw [hdq]
            exact compile_cast slots hwidth
          have hproduct := cast_product_at slots hwidth hp
          step with compile_gates_spec current product raw symbols inputs (Vec.new _) capacity hsy
            (htests.extends (Extends.of_eq hnodes)) hsource hproduct .nil hinv (hcurrent.room hr)
            as ⟨result, arena, gates, hpost, hbound, hcompile⟩
          have hcap : gates.val.length ≤ capacity.val := by simpa using hbound
          have hare := hcurrent.trans hpost
          cases result with
          | Err declined =>
            cases declined <;> exact (WP.spec_ok _).mpr ⟨hare, by simp [Observed, hcap]⟩
          | Ok output =>
            obtain ⟨model, hmodel, ⟨emitted⟩⟩ := hcompile output rfl
            step with FiniteSolver.validate_spec inputs (Vec.deref gates) output as ⟨check, hcheck⟩
            cases check with
            | Err error => cases error <;> exact (WP.spec_ok _).mpr ⟨hare, by simp [Observed, hcap]⟩
            | Ok machine =>
              obtain ⟨rfl, hvalid⟩ := hcheck
              have hmeaning : FiniteSolver.Interprets ⟨inputs, Vec.deref gates, output⟩ model :=
                ⟨emitted.meanings, by simpa only [Vec.deref, Slice.from_val] using emitted.rows, emitted.at_output⟩
              step with solve_source_spec (P := P) ⟨inputs, Vec.deref gates, output⟩ hvalid hmeaning hmodel
                as ⟨witness, visits, hvisits, hwitness⟩
              cases witness <;> exact (WP.spec_ok _).mpr ⟨hare, hcap, hvisits, hwitness⟩

end RwLogVerified.BooleanUnionSolver
