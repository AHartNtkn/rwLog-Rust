import RwLogVerified.FiniteClosure
import RwLogVerified.FinitePlanRead
import RwLogVerified.MemoObservation

/-!
# Verified finite plans

The source recognizer accepts right-linear recursion with finite ground seed
and edge relations. The worklist computes their closure, and its result is
returned as unconstrained ground spans.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.FinitePlan

open RwLog.Optimized.Closure (GroundPair groundPattern)
open RwLogVerified.FiniteClosure (Fact Within decodeFact)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def decode (terms : List GTerm) (index : Usize) : GTerm :=
  terms[index.val]?.getD (.sym "")

private theorem decode_at {terms : List GTerm} {i : Usize} {t : GTerm}
    (h : terms[i.val]? = some t) : decode terms i = t := by
  simp [decode, h]

private theorem decode_injective {nodes : List store.Node} {handles : List store.TermId}
    {terms : List GTerm} (h : VerticesAt nm nodes handles terms)
    (i j : Usize) (hi : i.val < handles.length) (hj : j.val < handles.length)
    (he : decode terms i = decode terms j) : i = j := by
  have hi' : i.val < terms.length := h.length ▸ hi
  have hj' : j.val < terms.length := h.length ▸ hj
  have ei := List.getElem?_eq_getElem hi'
  have ej := List.getElem?_eq_getElem hj'
  have ht := (decode_at ei).symm.trans (he.trans (decode_at ej))
  have hv := h.term_index_unique ei (ht.symm ▸ ej)
  scalar_tac

private theorem groundSpan_mem (M : Interp) (p q : GroundPair) :
    p ∈ (answerSpan q).denAt M ↔ p = q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  change (∃ σ : Nat → GTerm,
    x = (groundPattern u).bind σ ∧ y = (groundPattern v).bind σ ∧
    ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ (x, y) = (u, v)
  simp only [RwLog.Optimized.Closure.groundPattern_bind, List.not_mem_nil, false_implies,
    implies_true, and_true, Prod.mk.injEq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => .sym "", h⟩⟩

private theorem groundSpan_pairs (M : Interp) (facts : List GroundPair) :
    Answer.pairs M (facts.map answerSpan) = {p | p ∈ facts} := by
  ext p
  simp only [Answer.pairs, Set.mem_iUnion, Set.mem_ofPred_eq, Answer.den, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
    exact (groundSpan_mem M p q).mp hp ▸ hq
  · intro hp
    exact ⟨answerSpan p, ⟨p, hp, rfl⟩, (groundSpan_mem M p p).mpr rfl⟩

private theorem facts_decode {terms : List GTerm} {facts : List Fact} {pairs : List GroundPair}
    (h : FactsAt terms facts pairs) : facts.map (decodeFact (decode terms)) = pairs := by
  induction h with
  | nil => rfl
  | @cons f p _ _ hf _ ih =>
    have he : decodeFact (decode terms) f = p :=
      Prod.ext (decode_at hf.1) (decode_at hf.2)
    rw [List.map_cons, he, ih]

private theorem make_answers_pairs (arena : store.Store) (vertices : Slice store.TermId)
    (facts : Slice Fact) (nil : Usize) (terms : List GTerm) (M : Interp)
    (hvertices : VerticesAt nm arena.nodes.val vertices.val terms)
    (hnil : arena.nodes.val[nil.val]? = some .Nil)
    (hwithin : ∀ p ∈ facts.val, Within vertices.val.length p) :
    finite_plan.make_answers facts vertices nil ⦃ out =>
      rustAnswerPairs nm arena M out = {p | p ∈ facts.val.map (decodeFact (decode terms))} ⦄ := by
  have hfact (i : Nat) (f : Fact) (p : GroundPair)
      (hf : facts.val[i]? = some f)
      (hp : (facts.val.map (decodeFact (decode terms)))[i]? = some p) : FactAt terms f p := by
    rw [List.getElem?_map, hf, Option.map_some, Option.some.injEq] at hp
    subst p
    have hw := hwithin f (List.mem_of_getElem? hf)
    have hl : f.1.val < terms.length := hvertices.length ▸ hw.1
    have hr : f.2.val < terms.length := hvertices.length ▸ hw.2
    exact ⟨by simp [decodeFact, decode, List.getElem?_eq_getElem hl],
      by simp [decodeFact, decode, List.getElem?_eq_getElem hr]⟩
  refine WP.spec_mono (make_answers_spec arena facts vertices nil hnil hvertices (by simp) hfact) ?_
  intro out h
  rw [h.pairs_eq M]
  exact groundSpan_pairs M _

/-- Tick allowance for reading a recognized plan, including the clear and
the allocation of the empty constraint store. -/
def closeBudget (arena : store.Store) (P : Program) : Rel → Nat
  | .call n =>
    match P.body n with
    | .or seed (.seq (.call _) edge) =>
      1 + readFactsBudget arena.nodes.val.length seed +
        readFactsBudget arena.nodes.val.length edge + 1
    | _ => 0
  | _ => 0

private def CompletesExactly (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (arena : store.Store) : finite_plan.PlanResult → Prop
  | .Complete answers => rustAnswerPairs nm arena P.sorts.interp answers = P.pairs q
  | .Unsupported | .CapacityLimit => True

private theorem run_plan_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (queryName : Name) (seed edge : Rel) (seedExpr edgeExpr : eval.Expr) (pairCapacity : Usize)
    (hi : Inv arena) (hbody : P.body queryName = .or seed (.seq (.call queryName) edge))
    (hseed : ExprAt nm names arena seedExpr seed) (hedge : ExprAt nm names arena edgeExpr edge)
    (hr : Room arena (closeBudget arena P (.call queryName))) :
    (do
      let a1 ← store.Store.clear arena .A
      let (bs, a2, vertices, seeds) ←
        finite_plan.read_facts a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
      if bs then
        let (be, a3, vertices', edges) ←
          finite_plan.read_facts a2 vertices (Vec.new Fact) edgeExpr
        if be then
          let result ← finite_closure.saturate vertices'.len seeds.deref edges.deref pairCapacity
          match result with
          | .Complete facts =>
            let (nil, a4) ← store.Store.alloc a3 .Nil
            let answers ← finite_plan.make_answers facts.deref vertices'.deref nil
            ok (finite_plan.PlanResult.Complete answers, a4)
          | .InvalidVertex => ok (finite_plan.PlanResult.Unsupported, a3)
          | .InsufficientCapacity => ok (finite_plan.PlanResult.CapacityLimit, a3)
        else ok (finite_plan.PlanResult.Unsupported, a3)
      else ok (finite_plan.PlanResult.Unsupported, a2)) ⦃ result out =>
        Inv out ∧ Extends arena out ∧
          out.ticks.val ≤ arena.ticks.val + closeBudget arena P (.call queryName) ∧
          CompletesExactly nm P (.call queryName) out result ⦄ := by
  have hbudget : closeBudget arena P (.call queryName) =
      1 + readFactsBudget arena.nodes.val.length seed +
        readFactsBudget arena.nodes.val.length edge + 1 := by simp [closeBudget, hbody]
  rw [hbudget] at hr ⊢
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hI1, hc, _⟩
  have hseedRoom : Room a1 (readFactsBudget a1.nodes.val.length seed) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  have hseedCapacity : (Vec.new Fact).val.length + readFactsSlots seed ≤ Usize.max := by
    have hle := readFactsSlots_le_budget arena.nodes.val.length seed
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  step with read_facts_spec a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
    hnm hI1 (hseed.extends (Extends.of_eq hn1)) (groundMemo_empty hc)
    VerticesAt.empty FactsAt.nil hseedRoom hseedCapacity as ⟨bs, a2, vertices, seeds, terms, ps, hps⟩
  have hn2 := hps.nodes.trans hn1
  have ht2 := hps.cost
  rw [hn1] at ht2
  cases bs with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hps.inv, Extends.of_eq hn2, by omega, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hedgeRoom : Room a2 (readFactsBudget a2.nodes.val.length edge) := by
      rw [hn2]
      unfold Room at hr ⊢
      omega
    have hedgeCapacity : (Vec.new Fact).val.length + readFactsSlots edge ≤ Usize.max := by
      have hle := readFactsSlots_le_budget arena.nodes.val.length edge
      simp only [Vec.from_val, List.length_nil, Nat.zero_add]
      unfold Room at hr
      omega
    step with read_facts_spec a2 vertices (Vec.new Fact) edgeExpr
      hnm hps.inv (hedge.extends (Extends.of_eq hn2)) hps.memo
      hps.vertices FactsAt.nil hedgeRoom hedgeCapacity as ⟨be, a3, vertices', edges, terms', pe, hpe⟩
    have hn3 := hpe.nodes.trans hn2
    have ht3 := hpe.cost
    rw [hn2] at ht3
    cases be with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hpe.inv, Extends.of_eq hn3, by omega, trivial⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      obtain ⟨hsfree, hsden⟩ := hps.supported rfl
      obtain ⟨hefree, heden⟩ := hpe.supported rfl
      obtain ⟨suffix, hterms⟩ := hpe.vertex_ext
      have hseeds : FactsAt terms' seeds.deref.val ps := by
        rw [hterms]
        have hs : FactsAt terms seeds.val ps := by simpa using hps.factsAt
        simpa [Vec.deref] using hs.grow suffix
      have hedges : FactsAt terms' edges.deref.val pe := by
        simpa [Vec.deref] using hpe.factsAt
      have hinj (x y : Usize) (hx : x.val < vertices'.len.val) (hy : y.val < vertices'.len.val)
          (hxy : decode terms' x = decode terms' y) : x = y :=
        decode_injective hpe.vertices x y (by scalar_tac) (by scalar_tac) hxy
      have hsDen : P.pairs seed = {p | p ∈ seeds.deref.val.map (decodeFact (decode terms'))} := by
        rw [facts_decode hseeds, hsden P]
      have heDen : P.pairs edge = {p | p ∈ edges.deref.val.map (decodeFact (decode terms'))} := by
        rw [facts_decode hedges, heden P]
      step with WP.spec_and
        (FiniteClosure.saturate_outcome_spec vertices'.len seeds.deref edges.deref pairCapacity)
        (FiniteClosure.saturate_call_spec vertices'.len seeds.deref edges.deref pairCapacity
          (decode terms') hinj hbody hsfree hefree hsDen heDen) as ⟨result, hout, hcall⟩
      cases result with
      | InvalidVertex =>
        rw [WP.spec_ok]
        exact ⟨hpe.inv, Extends.of_eq hn3, by omega, trivial⟩
      | InsufficientCapacity =>
        rw [WP.spec_ok]
        exact ⟨hpe.inv, Extends.of_eq hn3, by omega, trivial⟩
      | Complete facts =>
        obtain ⟨_, hsNumeric, heNumeric, _, hreach⟩ := hout
        have hroomNil : Room a3 1 := by unfold Room at hr ⊢; omega
        step with alloc_spec a3 .Nil hpe.inv trivial hroomNil
          as ⟨nil, out, hi', ht', _, more, hn, hnil⟩
        have hvertices : VerticesAt nm out.nodes.val vertices'.deref.val terms' := by
          rw [hn]
          simpa [Vec.deref] using hpe.vertices.append_nodes more
        have hw (p : Fact) (hp : p ∈ facts.deref.val) : Within vertices'.deref.val.length p := by
          have h := FiniteClosure.reach_within hsNumeric heNumeric ((hreach p).mp (by
            simpa [Vec.deref] using hp))
          simpa [Vec.deref] using h
        step with make_answers_pairs out vertices'.deref facts.deref nil terms' P.sorts.interp
          hvertices hnil hw as ⟨answers, hanswers⟩
        refine ⟨hi', (Extends.of_eq hn3).trans ⟨more, hn⟩, by omega, ?_⟩
        exact hanswers.trans (by simpa [Vec.deref] using hcall.symm)

private theorem usize_ne_spec (left right : Usize) :
    core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqUsize left right ⦃ b =>
      b = decide (left ≠ right) ⦄ := by
  change WP.spec (ok (decide (left ≠ right))) _
  exact (WP.spec_ok _).mpr rfl

/-- The finite planner preserves arena references and returns exact source
answers whenever it reports completion. Unsupported queries and capacity
limits leave the query available to the general evaluator. -/
theorem try_close_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (q : Rel) (expr : eval.Expr) (pairCapacity : Usize)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hr : Room arena (closeBudget arena P q)) :
    finite_plan.try_close arena defs expr pairCapacity ⦃ result out =>
      Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => True ⦄ := by
  change finite_plan.try_close arena defs expr pairCapacity ⦃ result out =>
    Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
      CompletesExactly nm P q out result ⦄
  have unsupported :
      Inv arena ∧ Extends arena arena ∧ arena.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
        CompletesExactly nm P q arena .Unsupported :=
    ⟨hi, Extends.refl arena, Nat.le_add_right _ _, trivial⟩
  unfold finite_plan.try_close
  cases hq <;> try exact (WP.spec_ok _).mpr unsupported
  rename_i index
  dsimp only
  split
  · exact (WP.spec_ok _).mpr unsupported
  · rename_i hbound
    have hindex : index.val < defs.val.length := by scalar_tac
    step with Slice.index_usize_spec defs index hindex as ⟨body, hraw⟩
    have hexpr := hP index.val
    rw [List.getElem?_eq_getElem hindex, ← hraw] at hexpr
    generalize hbody : P.body (names index.val) = sourceBody at hexpr
    cases hexpr <;> try exact (WP.spec_ok _).mpr unsupported
    case or hseed hstep =>
      cases hstep <;> try exact (WP.spec_ok _).mpr unsupported
      case seq hrec hedge =>
        cases hrec <;> try exact (WP.spec_ok _).mpr unsupported
        case call recursiveIndex =>
          step with usize_ne_spec index recursiveIndex as ⟨different, hdifferent⟩
          cases different with
          | true =>
            rw [ite_eq_left (rfl : (true : Bool) = true)]
            exact (WP.spec_ok _).mpr unsupported
          | false =>
            rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
            have heq : index = recursiveIndex := by
              by_contra hn
              simp [hn] at hdifferent
            subst recursiveIndex
            exact run_plan_spec hnm arena P (names index.val) _ _ _ _ pairCapacity
              hi hbody hseed hedge hr


/-- Arena ticks for one attempted triangle recognition, including the
ground memo reset and answer renderer's empty store. -/
def triangleBudget (arena : store.Store) : Rel → Nat
  | .and (.seq a b) c =>
    1 + readFactsBudget arena.nodes.val.length a + readFactsBudget arena.nodes.val.length b +
      readFactsBudget arena.nodes.val.length c + 1
  | _ => 0

private def TrianglePost (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (arena : store.Store) (result : finite_plan.PlanResult) (out : store.Store) : Prop :=
  Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + triangleBudget arena q ∧
    match result with
    | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
    | .Unsupported | .CapacityLimit => out.nodes.val = arena.nodes.val

private theorem read_triangle_side (s : store.Store) (vertices : Vec store.TermId)
    (expr : eval.Expr) {r : Rel} {terms : List GTerm}
    (hnm : Function.Injective nm) (hi : Inv s) (he : ExprAt nm names s expr r) (hm : GroundMemo nm s)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hr : Room s (readFactsBudget s.nodes.val.length r)) :
    finite_plan.read_facts s vertices (Vec.new Fact) expr ⦃ b out vs fs =>
      ∃ next pairs, ReadFactsPost nm s out vertices.val vs.val [] fs.val terms next [] pairs r b ⦄ := by
  have hslots : (Vec.new Fact).val.length + readFactsSlots r ≤ Usize.max := by
    have hle := readFactsSlots_le_budget s.nodes.val.length r
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  exact read_facts_spec s vertices (Vec.new Fact) expr hnm hi he hm hv FactsAt.nil hr hslots

private theorem run_triangle_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (left middle right : Rel) (leftExpr middleExpr rightExpr : eval.Expr) (pairCapacity : Usize)
    (hi : Inv arena) (ha : ExprAt nm names arena leftExpr left)
    (hb : ExprAt nm names arena middleExpr middle) (hc : ExprAt nm names arena rightExpr right)
    (hr : Room arena (triangleBudget arena (.and (.seq left middle) right))) :
    finite_plan.run_triangle arena leftExpr middleExpr rightExpr pairCapacity ⦃ result out =>
      TrianglePost nm P (.and (.seq left middle) right) arena result out ⦄ := by
  unfold finite_plan.run_triangle
  simp only [triangleBudget] at hr
  simp only [TrianglePost, triangleBudget]
  step with clear_spec arena .A hi (hr.mono (Nat.le_add_left 1 _)) as ⟨a1, hn1, ht1, hi1, hclear, _⟩
  have hroomA : Room a1 (readFactsBudget a1.nodes.val.length left) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  step with read_triangle_side a1 (Vec.new store.TermId) leftExpr hnm hi1
    (ha.extends (Extends.of_eq hn1)) (groundMemo_empty hclear) VerticesAt.empty hroomA
    as ⟨okA, a2, vA, ab, termsA, pairsA, hA⟩
  have hn2 := hA.nodes.trans hn1
  have ht2 := hA.cost
  rw [hn1] at ht2
  cases okA with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hA.inv, Extends.of_eq hn2, by omega, hn2⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hroomB : Room a2 (readFactsBudget a2.nodes.val.length middle) := by
      rw [hn2]
      unfold Room at hr ⊢
      omega
    step with read_triangle_side a2 vA middleExpr hnm hA.inv (hb.extends (Extends.of_eq hn2))
      hA.memo hA.vertices hroomB as ⟨okB, a3, vB, bc, termsB, pairsB, hB⟩
    have hn3 := hB.nodes.trans hn2
    have ht3 := hB.cost
    rw [hn2] at ht3
    cases okB with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hB.inv, Extends.of_eq hn3, by omega, hn3⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hroomC : Room a3 (readFactsBudget a3.nodes.val.length right) := by
        rw [hn3]
        unfold Room at hr ⊢
        omega
      step with read_triangle_side a3 vB rightExpr hnm hB.inv (hc.extends (Extends.of_eq hn3))
        hB.memo hB.vertices hroomC as ⟨okC, a4, vertices, ac, terms, pairsC, hC⟩
      have hn4 := hC.nodes.trans hn3
      have ht4 := hC.cost
      rw [hn3] at ht4
      cases okC with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hC.inv, Extends.of_eq hn4, by omega, hn4⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        obtain ⟨_, hdenA⟩ := hA.supported rfl
        obtain ⟨_, hdenB⟩ := hB.supported rfl
        obtain ⟨_, hdenC⟩ := hC.supported rfl
        obtain ⟨suffixB, hgrowB⟩ := hB.vertex_ext
        obtain ⟨suffixC, hgrowC⟩ := hC.vertex_ext
        have hfactsA : FactsAt terms ab.deref.val pairsA := by
          rw [hgrowC, hgrowB]
          have h := (hA.factsAt.grow suffixB).grow suffixC
          simpa [Vec.deref] using h
        have hfactsB : FactsAt terms bc.deref.val pairsB := by
          rw [hgrowC]
          simpa [Vec.deref] using hB.factsAt.grow suffixC
        have hfactsC : FactsAt terms ac.deref.val pairsC := by
          simpa [Vec.deref] using hC.factsAt
        have hinj (x y : Usize) (hx : x.val < vertices.len.val) (hy : y.val < vertices.len.val)
            (hxy : decode terms x = decode terms y) : x = y :=
          decode_injective hC.vertices x y (by scalar_tac) (by scalar_tac) hxy
        have hleft : P.pairs left = {p | p ∈ ab.deref.val.map (decodeFact (decode terms))} := by
          rw [facts_decode hfactsA, hdenA P]
        have hmid : P.pairs middle = {p | p ∈ bc.deref.val.map (decodeFact (decode terms))} := by
          rw [facts_decode hfactsB, hdenB P]
        have hright : P.pairs right = {p | p ∈ ac.deref.val.map (decodeFact (decode terms))} := by
          rw [facts_decode hfactsC, hdenC P]
        step with WP.spec_and
          (FiniteClosure.triangle_outcome_spec vertices.len ab.deref bc.deref ac.deref pairCapacity)
          (FiniteClosure.triangle_source_spec vertices.len ab.deref bc.deref ac.deref pairCapacity
            (decode terms) hinj hleft hmid hright) as ⟨result, hout, hsource⟩
        cases result with
        | InvalidVertex =>
          rw [WP.spec_ok]
          exact ⟨hC.inv, Extends.of_eq hn4, by omega, hn4⟩
        | InsufficientCapacity =>
          rw [WP.spec_ok]
          exact ⟨hC.inv, Extends.of_eq hn4, by omega, hn4⟩
        | Complete facts =>
          obtain ⟨_, ⟨_, _, hvalidAC⟩, _, hresult⟩ := hout
          have hroomNil : Room a4 1 := by unfold Room at hr ⊢; omega
          step with alloc_spec a4 .Nil hC.inv trivial hroomNil
            as ⟨nil, out, hi', ht', _, more, hn, hnil⟩
          have hvertices : VerticesAt nm out.nodes.val vertices.deref.val terms := by
            rw [hn]
            simpa [Vec.deref] using hC.vertices.append_nodes more
          have hw (p : Fact) (hp : p ∈ facts.deref.val) : Within vertices.deref.val.length p := by
            have h := FiniteClosure.triangle_within hvalidAC ((hresult p).mp (by
              simpa [Vec.deref] using hp))
            simpa [Vec.deref] using h
          step with make_answers_pairs out vertices.deref facts.deref nil terms P.sorts.interp
            hvertices hnil hw as ⟨answers, hanswers⟩
          exact ⟨hi', (Extends.of_eq hn4).trans ⟨more, hn⟩, by omega,
            hanswers.trans (by simpa [Vec.deref] using hsource.symm)⟩

/-- Only a recognized closed ground triangle can finish. A declined attempt
keeps all earlier term handles and the same arena node list. -/
theorem try_triangle_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (expr : eval.Expr) (pairCapacity : Usize) (hi : Inv arena)
    (hq : ExprAt nm names arena expr q) (hr : Room arena (triangleBudget arena q)) :
    finite_plan.try_triangle arena expr pairCapacity ⦃ result out =>
      Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + triangleBudget arena q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => out.nodes.val = arena.nodes.val ⦄ := by
  change finite_plan.try_triangle arena expr pairCapacity ⦃ result out =>
    TrianglePost nm P q arena result out ⦄
  have unsupported (r : Rel) : TrianglePost nm P r arena .Unsupported arena :=
    ⟨hi, Extends.refl arena, Nat.le_add_right _ _, rfl⟩
  unfold finite_plan.try_triangle
  cases hq <;> try exact (WP.spec_ok _).mpr (unsupported _)
  case and hsequence hright =>
    cases hsequence <;> try exact (WP.spec_ok _).mpr (unsupported _)
    case seq hleft hmiddle =>
      exact run_triangle_spec hnm arena P _ _ _ _ _ _ pairCapacity hi hleft hmiddle hright hr

end RwLogVerified.FinitePlan
