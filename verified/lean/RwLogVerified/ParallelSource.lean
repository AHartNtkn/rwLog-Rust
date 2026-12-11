import RwLogVerified.FinitePlan
import RwLogVerified.ParallelClosure
import RwLogVerified.SearchInit
import RwLogVerified.SearchPinned

/-!
# Source closure by explicit worker events

A dense index represents one ordered pair of ground vertices. The
coordinator follows the adjacency row of the second vertex, preserving
the first vertex at each step. Its final report uses the original checked
source representation and the ordinary finite-plan answer renderer.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog
open RwLog.Optimized (SemiNaive)
open RwLog.Optimized.ParallelClosure (Invariant complete_exact)
open RwLogVerified.FiniteClosure (Fact Within Reach slot slot_bound slot_div slot_inj decodeFact)
open RwLogVerified.ParallelClosure (outgoing seedFacts snapshot RulesAt)

namespace RwLogVerified.ParallelSource

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Every encoded seed and transition is accounted for by the source
pair graph. Steps outside the carrier are unreachable from the seeds. -/
structure Encoding (vertices : Nat) (seeds edges : List Fact)
    (next : Nat → Finset Nat) (initial : Finset Nat) : Prop where
  seedsWithin : ∀ p ∈ seeds, Within vertices p
  edgesWithin : ∀ p ∈ edges, Within vertices p
  seeded : ∀ i, i ∈ initial ↔ ∃ p ∈ seeds, slot vertices p = i
  follows : ∀ x y, Within vertices (x, y) → ∀ i,
    i ∈ next (slot vertices (x, y)) ↔ ∃ z, (y, z) ∈ edges ∧ slot vertices (x, z) = i

theorem Encoding.reaches {vertices : Nat} {seeds edges : List Fact}
    {next : Nat → Finset Nat} {initial : Finset Nat}
    (enc : Encoding vertices seeds edges next initial) (i : Nat) :
    SemiNaive.Reach next initial i ↔ ∃ p, Reach seeds edges p ∧ slot vertices p = i := by
  constructor
  · intro h
    induction h with
    | seed hs =>
      obtain ⟨p, hp, rfl⟩ := (enc.seeded _).mp hs
      exact ⟨p, .seed hp, rfl⟩
    | step _ hg ih =>
      obtain ⟨⟨x, y⟩, hreach, rfl⟩ := ih
      have hw := FiniteClosure.reach_within enc.seedsWithin enc.edgesWithin hreach
      obtain ⟨z, hz, hslot⟩ := (enc.follows x y hw _).mp hg
      exact ⟨(x, z), .step hreach hz, hslot⟩
  · rintro ⟨p, h, rfl⟩
    induction h with
    | seed hs => exact .seed ((enc.seeded _).mpr ⟨_, hs, rfl⟩)
    | @step x y z hx hz ih =>
      have hw := FiniteClosure.reach_within enc.seedsWithin enc.edgesWithin hx
      exact .step ih ((enc.follows x y hw _).mpr ⟨z, hz, rfl⟩)

theorem Encoding.final_pairs {vertices : Nat} {seeds edges : List Fact}
    {next : Nat → Finset Nat} {initial : Finset Nat}
    {state : RwLog.Optimized.ParallelClosure.State Nat}
    (enc : Encoding vertices seeds edges next initial)
    (hi : Invariant next initial state) (hc : state.complete = true)
    (p : Fact) (hp : Within vertices p) :
    slot vertices p ∈ state.known ↔ Reach seeds edges p := by
  rw [complete_exact hi hc, enc.reaches]
  constructor
  · rintro ⟨q, hreach, heq⟩
    have hq := FiniteClosure.reach_within enc.seedsWithin enc.edgesWithin hreach
    rwa [slot_inj hq hp heq] at hreach
  · exact fun h => ⟨p, h, rfl⟩


open RwLogVerified.FinitePlan (VerticesAt FactsAt readFactsBudget readFactsSlots
  readFactsSlots_le_budget read_facts_spec closeBudget decode decode_injective facts_decode
  make_answers_pairs usize_ne_spec)

structure GroundGraphAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program)
    (seed edge : Rel) (graph : parallel_source.Graph) (terms : List GTerm) : Prop where
  vertices : VerticesAt nm arena.nodes.val graph.vertices.val terms
  seedsWithin : ∀ p ∈ graph.seeds.val, Within graph.vertices.val.length p
  edgesWithin : ∀ p ∈ graph.edges.val, Within graph.vertices.val.length p
  seedFree : seed.CallFree
  edgeFree : edge.CallFree
  seedPairs : P.pairs seed = {p | p ∈ graph.seeds.val.map (decodeFact (decode terms))}
  edgePairs : P.pairs edge = {p | p ∈ graph.edges.val.map (decodeFact (decode terms))}

def GraphAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program) (q : Rel)
    (graph : parallel_source.Graph) : Prop :=
  ∃ decl seed edge, q = .call decl ∧ P.body decl = .or seed (.seq (.call decl) edge) ∧
    ∃ terms, GroundGraphAt nm arena P seed edge graph terms

private theorem facts_within {terms : List GTerm} {facts : List Fact}
    {pairs : List RwLog.Optimized.Closure.GroundPair} (h : FactsAt terms facts pairs) :
    ∀ p ∈ facts, Within terms.length p := by
  induction h with
  | nil => simp
  | @cons f p _ _ hf _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨List.getElem?_eq_some_iff.mp hf.1 |>.1,
        List.getElem?_eq_some_iff.mp hf.2 |>.1⟩
    · exact ih _ hq

private def graphBudget (arena : store.Store) (seed edge : Rel) : Nat :=
  1 + readFactsBudget arena.nodes.val.length seed + readFactsBudget arena.nodes.val.length edge

private theorem read_graph_spec (hnm : Function.Injective nm) (arena : store.Store)
    (P : Program) (seed edge : Rel) (seedExpr edgeExpr : eval.Expr)
    (hi : Inv arena) (hs : ExprAt nm names arena seedExpr seed)
    (he : ExprAt nm names arena edgeExpr edge) (hr : Room arena (graphBudget arena seed edge)) :
    parallel_source.read_graph arena seedExpr edgeExpr ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + graphBudget arena seed edge ∧
        match result with
        | none => True
        | some graph => ∃ terms, GroundGraphAt nm out P seed edge graph terms ⦄ := by
  unfold parallel_source.read_graph
  unfold graphBudget at hr ⊢
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hI1, hc, _⟩
  have hsroom : Room a1 (readFactsBudget a1.nodes.val.length seed) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  have hscap : (Vec.new Fact).val.length + readFactsSlots seed ≤ Usize.max := by
    have := readFactsSlots_le_budget arena.nodes.val.length seed
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  step with read_facts_spec a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
    hnm hI1 (hs.extends (Extends.of_eq hn1)) (FinitePlan.groundMemo_empty hc)
    VerticesAt.empty FactsAt.nil hsroom hscap as ⟨bs, a2, vertices, seeds, terms, ps, hps⟩
  have hn2 := hps.nodes.trans hn1
  have ht2 := hps.cost
  rw [hn1] at ht2
  cases bs with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
             exact ⟨hps.inv, hn2, by omega, trivial⟩
  | true =>
    simp only [↓reduceIte]
    have heroom : Room a2 (readFactsBudget a2.nodes.val.length edge) := by
      rw [hn2]
      unfold Room at hr ⊢
      omega
    have hecap : (Vec.new Fact).val.length + readFactsSlots edge ≤ Usize.max := by
      have := readFactsSlots_le_budget arena.nodes.val.length edge
      simp only [Vec.from_val, List.length_nil, Nat.zero_add]
      unfold Room at hr
      omega
    step with read_facts_spec a2 vertices (Vec.new Fact) edgeExpr
      hnm hps.inv (he.extends (Extends.of_eq hn2)) hps.memo
      hps.vertices FactsAt.nil heroom hecap as ⟨be, a3, handles, edges, ground, pe, hpe⟩
    have hn3 := hpe.nodes.trans hn2
    have ht3 := hpe.cost
    rw [hn2] at ht3
    cases be with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨hpe.inv, hn3, by omega, trivial⟩
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      obtain ⟨hsfree, hsden⟩ := hps.supported rfl
      obtain ⟨hefree, heden⟩ := hpe.supported rfl
      obtain ⟨suffix, hterms⟩ := hpe.vertex_ext
      have hseedFacts : FactsAt ground seeds.val ps := by
        rw [hterms]
        simpa using hps.factsAt.grow suffix
      have hedgeFacts : FactsAt ground edges.val pe := by
        simpa using hpe.factsAt
      refine ⟨hpe.inv, hn3, by omega, ground, hpe.vertices, ?_, ?_, hsfree, hefree, ?_, ?_⟩
      · change ∀ p ∈ seeds.val, Within handles.val.length p
        rw [hpe.vertices.length]
        exact facts_within hseedFacts
      · change ∀ p ∈ edges.val, Within handles.val.length p
        rw [hpe.vertices.length]
        exact facts_within hedgeFacts
      · change P.pairs seed = {p | p ∈ seeds.val.map (decodeFact (decode ground))}
        rw [facts_decode hseedFacts, hsden P]
      · change P.pairs edge = {p | p ∈ edges.val.map (decodeFact (decode ground))}
        rw [facts_decode hedgeFacts, heden P]

/-- Recognition reuses the established ground reader. Every accepted table
represents the complete seed and edge relations of one isolated recurrence. -/
theorem recognize_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (q : Rel) (expr : eval.Expr)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hr : Room arena (closeBudget arena P q)) :
    parallel_source.recognize arena defs expr ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
        match result with
        | none => True
        | some graph => GraphAt nm out P q graph ⦄ := by
  have unsupported :
      Inv arena ∧ arena.nodes.val = arena.nodes.val ∧
        arena.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧ True :=
    ⟨hi, rfl, Nat.le_add_right _ _, trivial⟩
  unfold parallel_source.recognize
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
            rename_i seedExpr seed edgeExpr edge
            have hbudget : closeBudget arena P (.call (names index.val)) =
                graphBudget arena seed edge + 1 := by simp [closeBudget, graphBudget, hbody]
            rw [hbudget] at hr ⊢
            step with read_graph_spec hnm arena P _ _ _ _ hi hseed hedge
              (hr.mono (Nat.le_add_right _ _)) as ⟨out, arena', hInv, hn, ht, hg⟩
            refine ⟨hInv, hn, by omega, ?_⟩
            cases out with
            | none => trivial
            | some graph => exact ⟨_, _, _, rfl, hbody, hg⟩


open RwLogVerified.FiniteClosure (rowAt RowsAt rowAt_get)

private theorem targets_loop_spec (base : Usize) (row : Slice Usize)
    (out : Vec Usize) (index : Usize)
    (hadds : ∀ u ∈ row.val, base.val + u.val ≤ Usize.max)
    (hi : index.val ≤ row.val.length)
    (hprefix : out.val.map (·.val) = (row.val.take index.val).map (fun u => base.val + u.val)) :
    parallel_source.targets_loop base row out index ⦃ final =>
      final.val.map (·.val) = row.val.map (fun u => base.val + u.val) ⦄ := by
  unfold parallel_source.targets_loop
  apply loop.spec_decr_nat (fun (state : Vec Usize × Usize) => row.val.length - state.2.val)
    (fun state => state.2.val ≤ row.val.length ∧
      state.1.val.map (·.val) = (row.val.take state.2.val).map (fun u => base.val + u.val))
  · rintro ⟨current, cursor⟩ ⟨hc, hcurrent⟩
    unfold parallel_source.targets_loop.body
    dsimp only
    split
    · rename_i hlt
      have hj : cursor.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row cursor hj as ⟨value, he⟩
      have ham := hadds value (he ▸ List.getElem_mem hj)
      step with Usize.add_spec (x := base) (y := value) ham as ⟨target, ht⟩
      have hcount := congrArg List.length hcurrent
      simp only [List.length_map, List.length_take, Nat.min_eq_left hc] at hcount
      step with Vec.push_spec current target (by scalar_tac) as ⟨updated, hupdated⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hupdated, List.map_append, List.map_singleton, hn,
        List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton, hcurrent, ← he]
      congr 2
    · rename_i hg
      have hfull : cursor.val = row.val.length := by scalar_tac
      simpa [WP.spec_ok, hfull] using hcurrent
  · exact ⟨hi, hprefix⟩

private theorem targets_spec (base : Usize) (row : Slice Usize)
    (hadds : ∀ u ∈ row.val, base.val + u.val ≤ Usize.max) :
    parallel_source.targets base row ⦃ out =>
      out.val.map (·.val) = row.val.map (fun u => base.val + u.val) ⦄ := by
  unfold parallel_source.targets
  exact targets_loop_spec base row (Vec.new Usize) 0#usize hadds (by simp) (by simp)

private def RuleAt (rows : List (Vec Usize)) (workers i : Nat) (r : parallel_closure.Rule) :
    Prop :=
  r.owner.val = (i % rows.length) % workers ∧
    r.consequences.val.map (·.val) =
      (rowAt rows (i % rows.length)).map (fun z => i - i % rows.length + z.val) ∧
    ∀ target ∈ r.consequences.val, target.val < rows.length * rows.length

private def RulesPrefix (rows : List (Vec Usize)) (workers i : Nat)
    (rules : List parallel_closure.Rule) : Prop :=
  rules.length = i ∧ ∀ j r, rules[j]? = some r → RuleAt rows workers j r

private theorem rules_loop_spec (rows : Slice (Vec Usize)) (workers slots : Usize)
    (out : Vec parallel_closure.Rule) (index : Usize) (hw : 0 < workers.val)
    (hslots : slots.val = rows.val.length * rows.val.length)
    (hrows : ∀ (j u : Usize), u ∈ rowAt rows.val j.val → u.val < rows.val.length)
    (hi : index.val ≤ slots.val)
    (hp : RulesPrefix rows.val workers.val index.val out.val) :
    parallel_source.rules_loop rows workers slots out index ⦃ final =>
      RulesPrefix rows.val workers.val slots.val final.val ⦄ := by
  unfold parallel_source.rules_loop
  apply loop.spec_decr_nat (fun (state : Vec parallel_closure.Rule × Usize) =>
    slots.val - state.2.val) (fun state => state.2.val ≤ slots.val ∧
      RulesPrefix rows.val workers.val state.2.val state.1.val)
  · rintro ⟨current, cursor⟩ ⟨hc, hcount, hrules⟩
    unfold parallel_source.rules_loop.body
    dsimp only
    split
    · rename_i hlt
      have hj : cursor.val < slots.val := by scalar_tac
      have hpositive : 0 < rows.val.length := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hslots
        omega
      have hnonzero : (Slice.len rows).val ≠ 0 := by scalar_tac
      step with Usize.rem_spec cursor (y := Slice.len rows) hnonzero as ⟨right, hright⟩
      have hr : right.val = cursor.val % rows.val.length := by scalar_tac
      step with Usize.rem_spec right (y := workers) (by omega) as ⟨owner, ho⟩
      step with Usize.sub_spec (x := cursor) (y := right) (by rw [hr]; exact Nat.mod_le _ _)
        as ⟨base, hb⟩
      have hbase : base.val = (cursor.val / rows.val.length) * rows.val.length := by
        have hf := Nat.div_add_mod cursor.val rows.val.length
        rw [Nat.mul_comm rows.val.length] at hf
        change base.val = cursor.val - right.val at hb
        omega
      have hri : right.val < rows.val.length := by rw [hr]; exact Nat.mod_lt _ hpositive
      step with Slice.index_usize_spec rows right hri as ⟨row, hrow⟩
      have hrowEq : row.val = rowAt rows.val right.val := by rw [rowAt_get hri, ← hrow]
      have hsafe (u : Usize) (hu : u ∈ row.deref.val) :
          base.val + u.val < slots.val := by
        have hval : u.val < rows.val.length := hrows right u (by simpa [Vec.deref, hrowEq] using hu)
        have hquot : cursor.val / rows.val.length < rows.val.length :=
          (Nat.div_lt_iff_lt_mul hpositive).mpr (hslots ▸ hj)
        calc
          base.val + u.val < (cursor.val / rows.val.length + 1) * rows.val.length := by
            rw [hbase, Nat.add_mul, Nat.one_mul]
            omega
          _ ≤ slots.val := hslots.symm ▸ Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hquot)
      step with targets_spec base row.deref (fun u hu => by have := hsafe u hu; scalar_tac)
        as ⟨consequences, hconsequences⟩
      let entry : parallel_closure.Rule := ⟨owner, consequences⟩
      step with Vec.push_spec current entry (by scalar_tac) as ⟨appended, ha⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ⟨?_, ?_⟩, by omega⟩
      · simp [ha, hcount, hn]
      · intro j rule he
        rw [ha] at he
        by_cases hh : j < current.val.length
        · rw [List.getElem?_append_left hh] at he
          exact hrules _ _ he
        · rw [List.getElem?_append_right (Nat.le_of_not_gt hh), hcount] at he
          have hj' : j - cursor.val = 0 ∧ entry = rule := by
            simpa [List.getElem?_singleton, entry] using he
          have hle : cursor.val ≤ j := hcount ▸ Nat.le_of_not_gt hh
          obtain ⟨hj', rfl⟩ := hj'
          have hj'' : j = cursor.val := by omega
          subst j
          refine ⟨by change owner.val = _; scalar_tac, ?_, ?_⟩
          · change consequences.val.map (·.val) = _
            simp only [Vec.deref, Slice.from_val] at hconsequences
            rw [hconsequences, hrowEq, hr]
            change base.val = cursor.val - right.val at hb
            rw [hb, hr]
          · intro target htarget
            change target ∈ consequences.val at htarget
            have hmem := List.mem_map_of_mem (f := fun u : Usize => u.val) htarget
            rw [hconsequences, List.mem_map] at hmem
            obtain ⟨u, hu, hv⟩ := hmem
            rw [← hslots, ← hv]
            exact hsafe u hu
    · rename_i hg
      have hfull : cursor.val = slots.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hcount.trans hfull, hrules⟩
  · exact ⟨hi, hp⟩

private theorem rules_spec (rows : Slice (Vec Usize)) (workers slots : Usize)
    (hw : 0 < workers.val) (hslots : slots.val = rows.val.length * rows.val.length)
    (hrows : ∀ (j u : Usize), u ∈ rowAt rows.val j.val → u.val < rows.val.length) :
    parallel_source.rules rows workers slots ⦃ final =>
      RulesPrefix rows.val workers.val slots.val final.val ⦄ := by
  unfold parallel_source.rules
  exact rules_loop_spec rows workers slots (Vec.new parallel_closure.Rule) 0#usize hw hslots
    hrows (by simp) ⟨by simp, by simp⟩


private theorem slot_mod {n : Nat} {p : Fact} (hp : Within n p) :
    slot n p % n = p.2.val := by
  rw [slot, Nat.add_mod]
  simp [Nat.mod_eq_of_lt hp.2]

private theorem quotient_pair {n : Nat} (i : Usize)
    (hi : i.val < n * n) (n' : Usize) (he : n'.val = n)
    (x y : Usize) (hx : x.val = i.val / n'.val) (hy : y.val = i.val % n'.val) :
    Within n (x, y) ∧ slot n (x, y) = i.val := by
  have hn : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hi
  rw [he] at hx hy
  refine ⟨⟨hx ▸ ?_, hy ▸ ?_⟩, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hn).mpr hi
  · exact Nat.mod_lt _ hn
  · rw [slot, Prod.fst, Prod.snd, hx, hy, Nat.mul_comm]
    exact Nat.div_add_mod _ _

private def CollectAt (vertices : Nat) (known : Finset Nat) (index : Nat) (facts : List Fact) :
    Prop :=
  facts.length ≤ index ∧ ∀ p, p ∈ facts ↔
    Within vertices p ∧ slot vertices p < index ∧ slot vertices p ∈ known

private theorem collect_advance {vertices index : Nat} {known : Finset Nat} {facts : List Fact}
    (h : CollectAt vertices known index facts) (p : Fact) (hp : Within vertices p)
    (hs : slot vertices p = index) (hk : index ∈ known) :
    CollectAt vertices known (index + 1) (facts ++ [p]) := by
  refine ⟨by simp; have := h.1; omega, fun q => ?_⟩
  rw [List.mem_append, List.mem_singleton, h.2]
  constructor
  · rintro (⟨hq, hq', hmem⟩ | rfl)
    · exact ⟨hq, by omega, hmem⟩
    · exact ⟨hp, by omega, hs.symm ▸ hk⟩
  · rintro ⟨hq, hq', hmem⟩
    by_cases hbefore : slot vertices q < index
    · exact Or.inl ⟨hq, hbefore, hmem⟩
    · exact Or.inr (slot_inj hq hp (by omega))

private theorem collect_skip {vertices index : Nat} {known : Finset Nat} {facts : List Fact}
    (h : CollectAt vertices known index facts) (hk : index ∉ known) :
    CollectAt vertices known (index + 1) facts := by
  refine ⟨Nat.le_succ_of_le h.1, fun p => (h.2 p).trans ?_⟩
  constructor
  · rintro ⟨hw, hs, hm⟩
    exact ⟨hw, by omega, hm⟩
  · rintro ⟨hw, hs, hm⟩
    refine ⟨hw, ?_, hm⟩
    by_contra! hbad
    exact hk ((show slot vertices p = index by omega) ▸ hm)

private theorem collect_loop_spec (coordinator : parallel_closure.Coordinator)
    (vertices slots : Usize) (facts : Vec Fact) (index : Usize)
    (hslots : slots.val = vertices.val * vertices.val) (hi : index.val ≤ slots.val)
    (hf : CollectAt vertices.val (snapshot coordinator).known index.val facts.val) :
    parallel_source.collect_loop coordinator vertices slots facts index ⦃ out =>
      CollectAt vertices.val (snapshot coordinator).known slots.val out.val ⦄ := by
  unfold parallel_source.collect_loop
  apply loop.spec_decr_nat (fun (s : Vec Fact × Usize) => slots.val - s.2.val)
    (fun s => s.2.val ≤ slots.val ∧ CollectAt vertices.val (snapshot coordinator).known s.2.val s.1.val)
  · rintro ⟨current, cursor⟩ ⟨hc, hcurrent⟩
    unfold parallel_source.collect_loop.body
    dsimp only
    split
    · rename_i hlt
      have hj : cursor.val < slots.val := by scalar_tac
      have hn : vertices.val ≠ 0 := by
        intro h
        simp [h] at hslots
        omega
      step with ParallelClosure.published_spec coordinator cursor as ⟨b, hpub⟩
      have hb : (if b then
          (do
            let x ← cursor / vertices
            let y ← cursor % vertices
            current.push (x, y))
          else ok current) ⦃ next =>
            CollectAt vertices.val (snapshot coordinator).known (cursor.val + 1) next.val ⦄ := by
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact collect_skip hcurrent (fun h => by cases hpub.mpr h)
        | true =>
          simp only [↓reduceIte]
          step with Usize.div_spec cursor (y := vertices) hn as ⟨x, hx⟩
          step with Usize.rem_spec cursor (y := vertices) hn as ⟨y, hy⟩
          have hcount := hcurrent.1
          step with Vec.push_spec current (x, y) (by scalar_tac) as ⟨added, ha⟩
          have ⟨hxy, hs⟩ := quotient_pair cursor (hslots ▸ hj) vertices rfl x y hx hy
          rw [ha]
          exact collect_advance hcurrent (x, y) hxy hs (hpub.mp rfl)
      step with hb as ⟨updated, hu⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      have he : next.val = cursor.val + 1 := by scalar_tac
      exact ⟨by omega, he.symm ▸ hu, by omega⟩
    · rename_i hge
      have he : cursor.val = slots.val := by scalar_tac
      exact (WP.spec_ok _).mpr (he ▸ hcurrent)
  · exact ⟨hi, hf⟩

private theorem collect_spec (coordinator : parallel_closure.Coordinator)
    (vertices slots : Usize) (hslots : slots.val = vertices.val * vertices.val) :
    parallel_source.collect coordinator vertices slots ⦃ facts => ∀ p,
      p ∈ facts.val ↔ Within vertices.val p ∧ slot vertices.val p ∈ (snapshot coordinator).known ⦄ := by
  unfold parallel_source.collect
  refine WP.spec_mono (collect_loop_spec coordinator vertices slots (Vec.new Fact) 0#usize
    hslots (by simp) (by simp [CollectAt])) ?_
  intro facts h p
  refine (h.2 p).trans ⟨fun ⟨hw, _, hk⟩ => ⟨hw, hk⟩, fun ⟨hw, hk⟩ => ⟨hw, ?_, hk⟩⟩
  exact hslots.symm ▸ slot_bound hw


private theorem rules_valid {rows : List (Vec Usize)} {workers : Nat}
    {rules : List parallel_closure.Rule}
    (hr : RulesPrefix rows workers (rows.length * rows.length) rules)
    (hw : 0 < workers) : RulesAt rules workers := by
  intro rule hmem
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
  have hd := hr.2 j rule ((List.getElem?_eq_getElem hj).trans (congrArg some he))
  refine ⟨hd.1 ▸ Nat.mod_lt _ hw, fun target hm => hr.1.symm ▸ hd.2.2 target hm⟩

private theorem rules_follow {vertices : Nat} {edges : List Fact} {rows : List (Vec Usize)}
    {workers : Nat} {rules : List parallel_closure.Rule}
    (hrows : RowsAt vertices edges rows)
    (hrules : RulesPrefix rows workers (vertices * vertices) rules)
    (x y : Usize) (hw : Within vertices (x, y)) (i : Nat) :
    i ∈ outgoing rules (slot vertices (x, y)) ↔
      ∃ z, (y, z) ∈ edges ∧ slot vertices (x, z) = i := by
  have hj : slot vertices (x, y) < rules.length := by rw [hrules.1]; exact slot_bound hw
  have hr := hrules.2 _ _ (List.getElem?_eq_getElem hj)
  unfold outgoing ParallelClosure.targets ParallelClosure.targetIds
  rw [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hr.2.1,
    List.mem_toFinset, List.mem_map, hrows.size, slot_mod hw]
  constructor
  · rintro ⟨z, hz, hzi⟩
    refine ⟨z, (hrows.lookup y z).mp hz, ?_⟩
    simpa [slot] using hzi
  · rintro ⟨z, hz, hzi⟩
    refine ⟨z, (hrows.lookup y z).mpr hz, ?_⟩
    simpa [slot] using hzi

open RwLogVerified.FiniteClosure (MarksAt bit)

private theorem seed_lookup (vertices slots : Usize) (seeds : List Fact) (flags : List Bool)
    (hslots : slots.val = vertices.val * vertices.val) (hm : MarksAt vertices.val seeds flags)
    (hb : ∀ p ∈ seeds, Within vertices.val p) (i : Nat) :
    i ∈ seedFacts flags flags.length ↔ ∃ p ∈ seeds, slot vertices.val p = i := by
  simp only [seedFacts, Finset.mem_filter, Finset.mem_range]
  have hbit (k : Nat) : flags[k]? = some true ↔ bit flags k = true := by
    unfold bit
    cases flags[k]? <;> simp
  rw [hbit]
  constructor
  · rintro ⟨hi, hv⟩
    have hcount := hm.size
    have hi' : i < slots.val := by omega
    let id := Usize.ofNatCore i (by scalar_tac)
    have hid : id.val = i := Usize.ofNatCore_val_eq _
    let x := Usize.ofNatCore (i / vertices.val) (by
      have := Nat.div_le_self i vertices.val
      scalar_tac)
    let y := Usize.ofNatCore (i % vertices.val) (by
      have := Nat.mod_le i vertices.val
      scalar_tac)
    obtain ⟨hw, hs⟩ := quotient_pair id (by rw [hid, ← hslots]; exact hi') vertices rfl x y
      (by rw [hid, Usize.ofNatCore_val_eq]) (by rw [hid, Usize.ofNatCore_val_eq])
    rw [hid] at hs
    exact ⟨(x, y), (hm.lookup _ hw).mp (hs.symm ▸ hv), hs⟩
  · rintro ⟨p, hp, rfl⟩
    have hw := hb p hp
    exact ⟨hm.size.symm ▸ slot_bound hw, (hm.lookup p hw).mpr hp⟩


open RwLog.Optimized.ParallelClosure (initial_invariant advance_invariant)
open RwLogVerified.FiniteClosure (adjacency_spec fits_capacity_spec empty_membership_spec
  mark_closing_facts_spec)

def MachineAt (vertices : Nat) (seeds edges : List Fact) (state : parallel_closure.Coordinator) :
    Prop :=
  ParallelClosure.Inv state ∧ ∃ start,
    Encoding vertices seeds edges (outgoing state.rules.val) start ∧
      Invariant (outgoing state.rules.val) start (snapshot state)

def Fits (graph : parallel_source.Graph) (workers capacity : Usize) : Prop :=
  0 < workers.val ∧ workers.val ≤ capacity.val ∧ capacity.val ≤ ProducerStreams.maxSlots ∧
    graph.vertices.val.length * graph.vertices.val.length ≤ capacity.val

def GraphStartAt (graph : parallel_source.Graph) (source : parallel_source.Fallback)
    (workers capacity : Usize) : parallel_source.Start → Prop
  | .Ready result =>
    Fits graph workers capacity ∧ result.source = source ∧
      result.vertices = graph.vertices ∧
      result.slots.val = graph.vertices.val.length * graph.vertices.val.length ∧
      MachineAt graph.vertices.val.length graph.seeds.val graph.edges.val result.coordinator
  | .CapacityLimit kept => kept = source ∧ ¬ Fits graph workers capacity
  | .Invalid _ | .Unsupported _ => False

/-- The extracted constructor builds exactly one unary rule for every dense
pair slot and starts the existing coordinator with exactly the encoded seeds. -/
theorem start_graph_spec (source : parallel_source.Fallback) (graph : parallel_source.Graph)
    (workers capacity : Usize)
    (hs : ∀ p ∈ graph.seeds.val, Within graph.vertices.val.length p)
    (he : ∀ p ∈ graph.edges.val, Within graph.vertices.val.length p) :
    parallel_source.start_graph source graph workers capacity ⦃ started =>
      GraphStartAt graph source workers capacity started ⦄ := by
  unfold parallel_source.start_graph
  dsimp only
  split
  · rename_i hzero
    refine (WP.spec_ok _).mpr ⟨rfl, fun hfit => ?_⟩
    have := hfit.1
    scalar_tac
  · rename_i hworker
    have hw : 0 < workers.val := by scalar_tac
    split
    · rename_i hge
      refine (WP.spec_ok _).mpr ⟨rfl, fun hfit => ?_⟩
      have := hfit.2.1
      scalar_tac
    · rename_i hle
      have hwcap : workers.val ≤ capacity.val := by scalar_tac
      step with ParallelClosure.max_slots_spec as ⟨limit, hlimit⟩
      split
      · rename_i hlarge
        refine (WP.spec_ok _).mpr ⟨rfl, fun hfit => ?_⟩
        have := hfit.2.2.1
        scalar_tac
      · rename_i hsmall
        have hcap : capacity.val ≤ ProducerStreams.maxSlots := by scalar_tac
        let vertices := graph.vertices.len
        have hv : vertices.val = graph.vertices.val.length := by scalar_tac
        step with fits_capacity_spec vertices capacity as ⟨b, hb⟩
        split
        · rename_i hfits
          have hbound := hb.mp hfits
          step with Usize.mul_spec (x := vertices) (y := vertices) (by scalar_tac)
            as ⟨slots, hslots⟩
          have hslot : slots.val = vertices.val * vertices.val := by scalar_tac
          step with adjacency_spec vertices graph.edges.deref (by simpa [Vec.deref, hv] using he)
            as ⟨rows, hrows⟩
          have hrows' : RowsAt vertices.val graph.edges.val rows.deref.val := by
            simpa only [Vec.deref, Slice.from_val] using hrows
          have hsize : rows.deref.val.length = vertices.val := hrows'.size
          have hrowsWithin (j u : Usize) (hu : u ∈ rowAt rows.deref.val j.val) :
              u.val < rows.deref.val.length := by
            have hmem := (hrows'.lookup j u).mp hu
            rw [hsize, hv]
            exact (he _ hmem).2
          step with rules_spec rows.deref workers slots hw (by rw [hsize]; exact hslot) hrowsWithin
            as ⟨rules, hrules⟩
          step with empty_membership_spec slots as ⟨empty, hempty⟩
          simp only [Vec.deref_mut, lift, bind_ok]
          step with mark_closing_facts_spec vertices graph.seeds.deref
            (by simpa [Vec.deref, hv] using hs) empty.slice
            (by change empty.val = _; rw [hempty, hslot]) as ⟨flags, hflags⟩
          let seeded : Vec Bool := { slice := flags }
          have hseedLen : seeded.deref.val.length = rules.val.length := by
            rw [Vec.deref, Slice.from_val]
            change flags.val.length = rules.val.length
            rw [hflags.size, hrules.1, hslot]
          have hrules' : RulesPrefix rows.deref.val workers.val
              (rows.deref.val.length * rows.deref.val.length) rules.val := by
            rw [hsize, ← hslot]
            exact hrules
          have hvalid := rules_valid hrules' hw
          step with ParallelClosure.start_spec rules seeded.deref workers capacity as ⟨result, hresult⟩
          cases result with
          | Ready coordinator =>
            obtain ⟨hi, hg, _, hseed, _⟩ := hresult
            refine (WP.spec_ok _).mpr ⟨⟨hw, hwcap, hcap, by rwa [← hv]⟩, rfl, rfl,
              by rwa [← hv], hi, seedFacts flags.val flags.val.length, ?_, ?_⟩
            · change Encoding graph.vertices.val.length graph.seeds.val graph.edges.val
                (outgoing coordinator.rules.val) _
              rw [hg, ← hv]
              refine ⟨by simpa [hv] using hs, by simpa [hv] using he, ?_, ?_⟩
              · intro i
                have hflags' : MarksAt vertices.val graph.seeds.val flags.val := by
                  simpa only [Vec.deref, Slice.from_val] using hflags
                exact seed_lookup vertices slots graph.seeds.val flags.val hslot hflags'
                  (by simpa [hv] using hs) i
              · intro x y h i
                exact rules_follow hrows' (by rwa [← hslot]) x y h i
            · change Invariant (outgoing coordinator.rules.val)
                (seedFacts flags.val flags.val.length) (snapshot coordinator)
              rw [hseed]
              simpa only [Vec.deref, Slice.from_val, Vec.val] using
                (initial_invariant (outgoing coordinator.rules.val) (seedFacts flags.val flags.val.length))
          | CapacityLimit =>
            change ProducerStreams.maxSlots < capacity.val ∨
              capacity.val < rules.val.length ∨ capacity.val < workers.val at hresult
            have hlen := hrules.1
            exact False.elim (by omega)
          | InvalidSeeds => exact False.elim (hresult hseedLen)
          | InvalidRules => exact False.elim (hresult hvalid)
        · rename_i hfailed
          refine (WP.spec_ok _).mpr ⟨rfl, fun hfit => hfailed (hb.mpr ?_)⟩
          rw [hv]
          exact hfit.2.2.2


open RwLogVerified.SourceValidation (DenseProgramAt checkBudget)

structure FallbackAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (source : parallel_source.Fallback) : Prop where
  unfolding : UnfoldingAt nm names P source.unfolding
  query : ExprAt nm names source.unfolding.arena source.query q
  checked : RwLog.Optimized.Validation.structural P q = true

structure KeepsSource (initial : eval.Unfolding) (query : eval.Expr)
    (source : parallel_source.Fallback) : Prop where
  definitions : source.unfolding.definitions = initial.definitions
  memo : source.unfolding.memo = initial.memo
  query : source.query = query

structure SourceAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (source : parallel_source.SourceClosure) : Prop where
  checked : FallbackAt nm names P q source.source
  graph : ∃ (graph : parallel_source.Graph), GraphAt nm source.source.unfolding.arena P q graph ∧
    source.vertices = graph.vertices ∧
    source.slots.val = graph.vertices.val.length * graph.vertices.val.length ∧
    MachineAt graph.vertices.val.length graph.seeds.val graph.edges.val source.coordinator

private theorem unfolding_recognize_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (hu : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q) (hv : RwLog.Optimized.Validation.structural P q = true)
    (hr : Room initial.arena (closeBudget initial.arena P q)) :
    initial.recognize_parallel query ⦃ found next =>
      FallbackAt nm names P q ⟨next, query⟩ ∧ KeepsSource initial query ⟨next, query⟩ ∧
        match found with
        | none => True
        | some graph => GraphAt nm next.arena P q graph ⦄ := by
  unfold eval.Unfolding.recognize_parallel
  step with recognize_spec hnm initial.arena initial.definitions.deref P q query
    hu.arena hu.definitions hq hr as ⟨result, arena, hi, hn, _, hg⟩
  have he := Extends.of_eq hn
  exact ⟨⟨⟨hi, hu.definitions.extends he, hu.memo.extends he⟩, hq.extends he, hv⟩,
     ⟨rfl, rfl, rfl⟩, hg⟩

def SourceStartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial : eval.Unfolding) (query : eval.Expr) : parallel_source.Start → Prop
  | .Ready result => SourceAt nm names P q result ∧ KeepsSource initial query result.source
  | .Unsupported source | .CapacityLimit source =>
    FallbackAt nm names P q source ∧ KeepsSource initial query source
  | .Invalid next =>
    RwLog.Optimized.Validation.structural P q = false ∧ UnfoldingAt nm names P next ∧
      KeepsSource initial query ⟨next, query⟩

/-- The owning constructor admits only checked source. Every declined valid
query retains the same definitions, memo and query for ordinary search. -/
theorem source_start_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (workers capacity : Usize)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (checkBudget P q + closeBudget initial.arena P q)) :
    parallel_source.SourceClosure.start initial query workers capacity ⦃ result =>
      SourceStartAt nm names P q initial query result ⦄ := by
  unfold parallel_source.SourceClosure.start
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (by omega))
    as ⟨valid, accepted, ha, hv⟩
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hbad : RwLog.Optimized.Validation.structural P q = false := by cases he : RwLog.Optimized.Validation.structural P q <;> simp_all
    exact ⟨hbad, ha.unfolding, ha.definitions, ha.memo, rfl⟩
  | true =>
    simp only [↓reduceIte]
    have hb : closeBudget accepted.arena P q = closeBudget initial.arena P q := by
      simp [closeBudget, ha.nodes]
    have hr' : Room accepted.arena (closeBudget accepted.arena P q) := by
      rw [hb]
      have ht := ha.ticks
      unfold Room at hr ⊢
      omega
    step with unfolding_recognize_spec hnm accepted P q query ha.unfolding ha.query (hv.mp rfl) hr'
      as ⟨found, retained, hc, hr, hg⟩
    let source : parallel_source.Fallback := ⟨retained, query⟩
    have hk : KeepsSource initial query source :=
      ⟨hr.definitions.trans ha.definitions, hr.memo.trans ha.memo, rfl⟩
    cases found with
    | none => exact (WP.spec_ok _).mpr ⟨hc, hk⟩
    | some graph =>
      obtain ⟨decl, seed, edge, hq, hb, terms, hground⟩ := hg
      step with start_graph_spec source graph workers capacity hground.seedsWithin hground.edgesWithin
        as ⟨result, hresult⟩
      cases result with
      | Ready state =>
        obtain ⟨_, hkept, hvertices, hslots, hm⟩ := hresult
        have hgraph : GraphAt nm state.source.unfolding.arena P q graph := by
          rw [hkept]
          exact ⟨decl, seed, edge, hq, hb, terms, hground⟩
        exact ⟨⟨hkept.symm ▸ hc, graph, hgraph, hvertices, hslots, hm⟩, hkept.symm ▸ hk⟩
      | Invalid _ | Unsupported _ => exact False.elim hresult
      | CapacityLimit fallback =>
        obtain ⟨hkept, _⟩ := hresult
        exact ⟨hkept.symm ▸ hc, hkept.symm ▸ hk⟩

/-- A declined valid query starts the established search at reference depth
zero with the same snapshot and represented query. -/
theorem resume_spec (hnames : Function.Injective names) (P : Program) (q : Rel)
    (source : parallel_source.Fallback) (hs : FallbackAt nm names P q source) :
    source.resume ⦃ state =>
      SearchAt nm names P q state ∧ state.unfolding = source.unfolding ∧
        state.query = source.query ∧ state.depth.val = 0 ⦄ := by
  exact search_new_spec hnames source.unfolding P q source.query hs.unfolding hs.query

/-- Declining the parallel plan still gives a sound reference round and
the established exact report whenever that round completes. -/
theorem resume_pinned_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (P : Program) (q : Rel) (source : parallel_source.Fallback)
    (hs : FallbackAt nm names P q source)
    (hr : Room source.unfolding.arena ((pinnedPolicy (nm none) P q).budget 0)) :
    (do
      let state ← source.resume
      state.advance_pinned) ⦃ event =>
        event.pairs nm P ⊆ P.pairs q ∧
        (event.isComplete → event.pairs nm P = P.pairs q) ⦄ := by
  step with resume_spec hnames P q source hs as ⟨state, hstate, hsame, _, hdepth⟩
  have hroom : Room state.unfolding.arena ((pinnedPolicy (nm none) P q).budget state.depth.val) := by
    rwa [hsame, hdepth]
  refine WP.spec_mono (search_advance_pinned_spec hnm hnames state hstate hroom) ?_
  exact fun _ h => ⟨h.sound, h.exact_report⟩

/-- Every accepted Rust event refines its checked coordinator transition.
Rejected requests preserve the coordinator and all source fields. -/
theorem apply_spec (P : Program) (q : Rel) (state : parallel_source.SourceClosure)
    (action : parallel_closure.Action) (hs : SourceAt nm names P q state) :
    state.apply action ⦃ event next =>
      SourceAt nm names P q next ∧ next.source = state.source ∧
        next.vertices = state.vertices ∧ next.slots = state.slots ∧
        ParallelClosure.StepAt state.coordinator next.coordinator action event ⦄ := by
  obtain ⟨graph, hg, hv, hslots, hi, start, henc, hlogical⟩ := hs.graph
  unfold parallel_source.SourceClosure.apply
  step with ParallelClosure.apply_spec state.coordinator action hi as ⟨event, after, hstep⟩
  have hnext : SourceAt nm names P q {state with coordinator := after} := by
    refine ⟨hs.checked, graph, hg, hv, hslots, hstep.invariant, start, ?_, ?_⟩
    · change Encoding _ _ _ (outgoing after.rules.val) _
      rwa [hstep.graph]
    · change Invariant (outgoing after.rules.val) start (snapshot after)
      rw [hstep.graph]
      have href := hstep.refinement
      cases ha : ParallelClosure.actionOf event with
      | none =>
        rw [ha] at href
        rw [show after = state.coordinator from href]
        exact hlogical
      | some action =>
        rw [ha] at href
        exact advance_invariant hlogical href
  exact ⟨hnext, hstep⟩

theorem ready_spec (state : parallel_source.SourceClosure) (worker : Usize) :
    state.ready worker ⦃ result =>
      result = ((state.coordinator.workers.val[worker.val]?).bind
        fun queue => queue.facts.val[queue.next.val]?) ⦄ :=
  ParallelClosure.ready_spec state.coordinator worker

theorem outstanding_spec (P : Program) (q : Rel) (state : parallel_source.SourceClosure)
    (hs : SourceAt nm names P q state) :
    state.outstanding ⦃ count => count.val = (snapshot state.coordinator).inFlight.card ⦄ := by
  obtain ⟨_, _, _, _, hi, _⟩ := hs.graph
  exact ParallelClosure.outstanding_spec state.coordinator hi

private theorem render_spec (initial : store.Store) (P : Program)
    (facts : Slice Fact) (vertices : Slice store.TermId) (terms : List GTerm)
    (hi : Inv initial) (hv : VerticesAt nm initial.nodes.val vertices.val terms)
    (hw : ∀ p ∈ facts.val, Within vertices.val.length p) (hr : Room initial 1) :
    parallel_source.render initial facts vertices ⦃ answers next =>
      Inv next ∧ Extends initial next ∧ rustAnswerPairs nm next P.sorts.interp answers =
        {p | p ∈ facts.val.map (decodeFact (decode terms))} ⦄ := by
  unfold parallel_source.render
  step with alloc_spec initial .Nil hi trivial hr as ⟨nil, arena, hI, _, _, more, hn, hnil⟩
  have hvertices : VerticesAt nm arena.nodes.val vertices.val terms := by
    rw [hn]
    exact hv.append_nodes more
  step with make_answers_pairs arena vertices facts nil terms P.sorts.interp hvertices hnil hw
    as ⟨answers, hans⟩
  exact ⟨hI, ⟨more, hn⟩, hans⟩

private theorem render_parallel_spec (initial : eval.Unfolding) (P : Program)
    (facts : Slice Fact) (vertices : Slice store.TermId) (terms : List GTerm)
    (hi : UnfoldingAt nm names P initial)
    (hv : VerticesAt nm initial.arena.nodes.val vertices.val terms)
    (hw : ∀ p ∈ facts.val, Within vertices.val.length p) (hr : Room initial.arena 1) :
    initial.render_parallel facts vertices ⦃ answers next =>
      UnfoldingAt nm names P next ∧ next.definitions = initial.definitions ∧
        next.memo = initial.memo ∧ Extends initial.arena next.arena ∧
        rustAnswerPairs nm next.arena P.sorts.interp answers =
          {p | p ∈ facts.val.map (decodeFact (decode terms))} ⦄ := by
  unfold eval.Unfolding.render_parallel
  step with render_spec initial.arena P facts vertices terms hi.arena hv hw hr
    as ⟨answers, arena, hI, he, hans⟩
  exact ⟨⟨hI, hi.definitions.extends he, hi.memo.extends he⟩, he, hans⟩

def FinishAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial : parallel_source.SourceClosure) : parallel_source.Finish → Prop
  | .Pending next => next = initial ∧ (snapshot initial.coordinator).complete = false
  | .Complete answers source =>
    (snapshot initial.coordinator).complete = true ∧
      FallbackAt nm names P q source ∧ KeepsSource initial.source.unfolding initial.source.query source ∧
      Extends initial.source.unfolding.arena source.unfolding.arena ∧
      rustAnswerPairs nm source.unfolding.arena P.sorts.interp answers = P.pairs q

/-- Quiescence requires every pending expansion and delivery to be exhausted.
The native final result then denotes the original source query exactly. -/
theorem finish_spec (P : Program) (q : Rel) (initial : parallel_source.SourceClosure)
    (hs : SourceAt nm names P q initial) (hr : Room initial.source.unfolding.arena 1) :
    initial.finish ⦃ result => FinishAt nm names P q initial result ⦄ := by
  obtain ⟨graph, hg, hv, hslots, hi, start, henc, hlogical⟩ := hs.graph
  obtain ⟨decl, seed, edge, hq, hbody, terms, hground⟩ := hg
  unfold parallel_source.SourceClosure.finish
  step with ParallelClosure.completion_spec initial.coordinator hi as ⟨b, hb⟩
  cases b with
  | false =>
    exact (WP.spec_ok _).mpr ⟨rfl, hb.symm⟩
  | true =>
    simp only [↓reduceIte]
    have hslot : initial.slots.val = initial.vertices.len.val * initial.vertices.len.val := by
      rw [hv]
      scalar_tac
    step with collect_spec initial.coordinator initial.vertices.len initial.slots hslot
      as ⟨facts, hf⟩
    have hvalid (p : Fact) (hp : p ∈ facts.deref.val) : Within initial.vertices.deref.val.length p := by
      have hp' : p ∈ facts.val := by simpa only [Vec.deref, Slice.from_val] using hp
      simpa only [Vec.deref, Slice.from_val, Vec.len_val] using ((hf p).mp hp').1
    have hvertices : VerticesAt nm initial.source.unfolding.arena.nodes.val
        initial.vertices.deref.val terms := by
      simpa [Vec.deref, hv] using hground.vertices
    step with render_parallel_spec initial.source.unfolding P facts.deref initial.vertices.deref terms
      hs.checked.unfolding hvertices hvalid hr as ⟨answers, next, hn, hd, hm, he, hpairs⟩
    refine ⟨hb.symm, ⟨hn, hs.checked.query.extends he, hs.checked.checked⟩, ⟨hd, hm, rfl⟩, he, ?_⟩
    have hexact (p : Fact) : p ∈ facts.val ↔ Reach graph.seeds.val graph.edges.val p := by
      have hcheck := hf p
      simp only [Vec.len_val] at hcheck
      change p ∈ facts.val ↔ Within initial.vertices.val.length p ∧
        slot initial.vertices.val.length p ∈ (snapshot initial.coordinator).known at hcheck
      rw [hv] at hcheck
      constructor
      · intro hp
        obtain ⟨hw, hk⟩ := hcheck.mp hp
        exact (henc.final_pairs hlogical hb.symm p hw).mp hk
      · intro hp
        have hw := FiniteClosure.reach_within henc.seedsWithin henc.edgesWithin hp
        exact hcheck.mpr ⟨hw, (henc.final_pairs hlogical hb.symm p hw).mpr hp⟩
    have hinj (x y : Usize) := decode_injective hground.vertices x y
    rw [hpairs, hq, RwLog.Optimized.Closure.pairs_call_eq_reach hbody hground.seedFree
      hground.edgeFree, hground.seedPairs, hground.edgePairs]
    ext p
    simp only [Set.mem_ofPred_eq, List.mem_map, Vec.deref, Slice.from_val, hexact]
    simpa only [List.mem_map] using
      (FiniteClosure.map_reach_iff (decode terms) hinj hground.seedsWithin hground.edgesWithin p)


/-- A native source trace includes successful work and unsuccessful polls. -/
inductive Interleaving : parallel_source.SourceClosure → List parallel_closure.Action →
    List parallel_closure.Event → parallel_source.SourceClosure → Prop where
  | stop (state : parallel_source.SourceClosure) : Interleaving state [] [] state
  | step {state next final : parallel_source.SourceClosure} {action : parallel_closure.Action}
      {event : parallel_closure.Event} {actions : List parallel_closure.Action}
      {events : List parallel_closure.Event}
      (hstep : state.apply action = ok (event, next))
      (rest : Interleaving next actions events final) :
    Interleaving state (action :: actions) (event :: events) final

theorem Interleaving.preserves {P : Program} {q : Rel}
    {initial final : parallel_source.SourceClosure} {actions : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving initial actions events final) (hs : SourceAt nm names P q initial) :
    SourceAt nm names P q final ∧ final.source = initial.source ∧ final.vertices = initial.vertices ∧
      final.slots = initial.slots ∧
      ParallelClosure.Interleaving initial.coordinator actions events final.coordinator := by
  induction trace with
  | stop state => exact ⟨hs, rfl, rfl, rfl, .stop _⟩
  | @step state next final action event actions events hs0 rest ih =>
    have h := apply_spec P q state action hs
    rw [hs0, WP.spec_ok] at h
    obtain ⟨nextValid, source, vertices, slots, _⟩ := h
    obtain ⟨finalValid, hs1, hv1, hslots, tail⟩ := ih nextValid
    have front : state.coordinator.apply action = ok (event, next.coordinator) := by
      unfold parallel_source.SourceClosure.apply at hs0
      cases he : state.coordinator.apply action using Result.cases with
      | ret pair =>
        obtain ⟨observed, after⟩ := pair
        rw [he, bind_ok] at hs0
        obtain ⟨hevent, hnext⟩ := Prod.mk.inj (Result.ok_injective hs0)
        rw [← hevent, ← hnext]
      | vis error => simp [he] at hs0
      | div => simp [he] at hs0
    exact ⟨finalValid, hs1.trans source, hv1.trans vertices, hslots.trans slots, .step front tail⟩

/-- Completed reports from every checked event sequence are extensionally
equal to the same original source query. -/
theorem Interleaving.finish_exact {P : Program} {q : Rel}
    {initial final : parallel_source.SourceClosure} {actions : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving initial actions events final) (hs : SourceAt nm names P q initial)
    (hr : Room initial.source.unfolding.arena 1) :
    final.finish ⦃ result => FinishAt nm names P q final result ⦄ := by
  obtain ⟨hf, hsame, _, _, _⟩ := trace.preserves hs
  exact finish_spec P q final hf (hsame.symm ▸ hr)

/-- Successful expansion/delivery events and scanned rule entries are
separate charges. Unsuccessful polls never count as successful service. -/
theorem Interleaving.work_bound {P : Program} {q : Rel}
    {initial final : parallel_source.SourceClosure} {actions : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving initial actions events final) (hs : SourceAt nm names P q initial) :
    (snapshot initial.coordinator).work + (ParallelClosure.logicalActions events).length ≤
        2 * initial.coordinator.rules.val.length ∧
      (events.map ParallelClosure.scanCharge).sum ≤
        ∑ fact ∈ Finset.range initial.coordinator.rules.val.length,
          (ParallelClosure.targets initial.coordinator.rules.val fact).length := by
  obtain ⟨_, _, _, _, erased⟩ := trace.preserves hs
  obtain ⟨_, _, _, _, hi, _, _, hstart⟩ := hs.graph
  exact ⟨erased.event_bound hi hstart, erased.scan_bound hi⟩

/-- Reaching the successful-event bound forces the exact source report.
The hypothesis charges successful worker service, including deliveries. -/
theorem Interleaving.finish_at_event_bound {P : Program} {q : Rel}
    {initial final : parallel_source.SourceClosure} {actions : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving initial actions events final) (hs : SourceAt nm names P q initial)
    (hr : Room initial.source.unfolding.arena 1)
    (hbudget : 2 * initial.coordinator.rules.val.length ≤
      (snapshot initial.coordinator).work + (ParallelClosure.logicalActions events).length) :
    final.finish ⦃ result => ∃ answers source, result = .Complete answers source ∧
      rustAnswerPairs nm source.unfolding.arena P.sorts.interp answers = P.pairs q ⦄ := by
  obtain ⟨hf, _, _, _, erased⟩ := trace.preserves hs
  obtain ⟨_, _, _, _, hi, _, _, hseed⟩ := hs.graph
  obtain ⟨_, _, _, _, hfinal, _⟩ := hf.graph
  have ⟨_, hb, hc⟩ := WP.spec_exists (WP.spec_and
    (erased.complete_at_event_bound hi hseed hbudget)
    (ParallelClosure.completion_spec final.coordinator hfinal))
  have hdone : (snapshot final.coordinator).complete = true := hc.symm.trans hb
  refine WP.spec_mono (trace.finish_exact hs hr) ?_
  intro result h
  cases result with
  | Pending remaining => exact Bool.noConfusion (h.2.symm.trans hdone)
  | Complete answers source => exact ⟨answers, source, rfl, h.2.2.2.2⟩

theorem delayed_delivery_pending {P : Program} {q : Rel} (state : parallel_source.SourceClosure)
    (hs : SourceAt nm names P q state) (hf : (snapshot state.coordinator).inFlight.Nonempty) :
    state.finish ⦃ result => result = .Pending state ⦄ := by
  obtain ⟨_, _, _, _, hi, _⟩ := hs.graph
  unfold parallel_source.SourceClosure.finish
  step with ParallelClosure.delayed_delivery_blocks_completion state.coordinator hi hf as ⟨b, hb⟩
  simp [hb]

end RwLogVerified.ParallelSource
