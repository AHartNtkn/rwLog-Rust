import RwLogVerified.ParallelSource
import RwLogVerified.SearchFork

/-!
# Two checked right-linear demand variants

Both variants reuse the indexed edge relation. The original query scope is
checked before allocating either fresh key. The residual bodies are closed
source declarations whose fixed points give the restricted source answers.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.Polyvariant

open RwLog.Optimized.Closure (GroundPair groundPattern groundPattern_bind groundRelation
  groundRelation_callFree denoteAt_groundRelation denoteAt_congr_calls pairs_call_eq_reach)
open RwLogVerified.FiniteClosure (Fact Within Reach decodeFact map_reach_iff reach_within)
open RwLogVerified.FinitePlan (VerticesAt FactsAt GroundMemo FactAt decode decode_injective
  facts_decode answerSpan read_facts_spec readFactsSlots readFactsBudget readFactsSlots_le_budget)
open RwLogVerified.SourceValidation (DenseProgramAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def declared (P : Program) : List Name := P.defs.map Prod.fst

def ClosedCalls (P : Program) : Prop :=
  ∀ key ∈ declared P, ∀ dependency ∈ (P.body key).calls, dependency ∈ declared P

def appendDecls (P : Program) (extra : List (Name × Rel)) : Program :=
  { P with defs := P.defs ++ extra }

private theorem lookup_declared {P : Program} {key : Name} (h : key ∈ declared P) :
    ∃ body, P.defs.lookup key = some body := by
  have hsome : (P.defs.lookup key).isSome := by
    obtain ⟨entry, hp, he⟩ := List.mem_map.mp (show key ∈ P.defs.map Prod.fst from h)
    exact List.lookup_isSome_iff.mpr ⟨entry, hp, beq_iff_eq.mpr he.symm⟩
  cases hl : P.defs.lookup key with
  | none => simp [hl] at hsome
  | some body => exact ⟨body, rfl⟩

private theorem lookup_undeclared {P : Program} {key : Name} (h : key ∉ declared P) :
    P.defs.lookup key = none := by
  apply List.lookup_eq_none_iff.mpr
  intro entry he
  apply bne_iff_ne.mpr
  intro heq
  exact h (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) he)

private theorem appendDecls.old_body (P : Program) (extra : List (Name × Rel))
    {key : Name} (h : key ∈ declared P) :
    (appendDecls P extra).body key = P.body key := by
  obtain ⟨body, he⟩ := lookup_declared h
  simp only [appendDecls, ProgramOf.body, List.lookup_append, he, Option.some_or, Option.getD_some]

private theorem checked_closed {P : Program} {q : Rel}
    (h : RwLog.Optimized.Validation.structural P q = true) : ClosedCalls P := by
  intro key hk dependency hd
  obtain ⟨body, hb⟩ := lookup_declared hk
  have he : P.body key = body := by simp only [ProgramOf.body, hb, Option.getD_some]
  obtain ⟨before, after, hl, _⟩ := List.lookup_eq_some_iff.mp hb
  have hmem : (key, body) ∈ P.defs := by rw [hl]; simp
  exact ((RwLog.Optimized.Validation.structural_iff P q).mp h).2.1 _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(key, body), hmem, he ▸ hd⟩))

/-- Appending declarations keeps the least fixed point on the old closed
source scope, including original mutually recursive definitions. -/
theorem appendDecls.conservative (P : Program) (extra : List (Name × Rel))
    (closed : ClosedCalls P) (M : Interp) (key : Name) (hk : key ∈ declared P) :
    (appendDecls P extra).meaningAt M key = P.meaningAt M key := by
  classical
  let P' := appendDecls P extra
  let restrict : Name → PRel := fun n => if n ∈ declared P then P'.meaningAt M n else ∅
  have hrestrict : P.stepAt M restrict ≤ restrict := by
    intro n p h
    change p ∈ denoteAt M restrict (P.body n) at h
    by_cases hn : n ∈ declared P
    · have henv : denoteAt M restrict (P.body n) = denoteAt M (P'.meaningAt M) (P.body n) := by
        apply denoteAt_congr_calls
        intro m hm
        exact ite_eq_left (closed n hn m hm)
      rw [henv, ← appendDecls.old_body P extra hn, ← P'.meaningAt_eq M n] at h
      simpa only [restrict, ite_eq_left hn] using h
    · rw [show P.body n = .zero by
        simp only [ProgramOf.body, lookup_undeclared hn, Option.getD_none]] at h
      exact h.elim
  let extend : Name → PRel := fun n => if n ∈ declared P then P.meaningAt M n else Set.univ
  have hextend : P'.stepAt M extend ≤ extend := by
    intro n p h
    change p ∈ denoteAt M extend (P'.body n) at h
    by_cases hn : n ∈ declared P
    · have henv : denoteAt M extend (P.body n) = denoteAt M (P.meaningAt M) (P.body n) := by
        apply denoteAt_congr_calls
        intro m hm
        exact ite_eq_left (closed n hn m hm)
      rw [appendDecls.old_body P extra hn, henv, ← P.meaningAt_eq M n] at h
      simpa only [extend, ite_eq_left hn] using h
    · rw [show extend n = Set.univ from ite_eq_right hn]
      trivial
  apply le_antisymm
  · intro pair hp
    have ht : pair ∈ extend key := OrderHom.lfp_le (P'.stepAt M) hextend key hp
    simpa only [extend, ite_eq_left hk] using ht
  · intro pair hp
    have ht : pair ∈ restrict key := OrderHom.lfp_le (P.stepAt M) hrestrict key hp
    simpa only [restrict, ite_eq_left hk] using ht

private theorem appendDecls.first_body (P : Program) (first second : Name) (a b : Rel)
    (h : first ∉ declared P) :
    (appendDecls P [(first, a), (second, b)]).body first = a := by
  simp only [appendDecls, ProgramOf.body, List.lookup_append, lookup_undeclared h,
    Option.none_or, List.lookup_cons_self, Option.getD_some]

private theorem appendDecls.second_body (P : Program) (first second : Name) (a b : Rel)
    (h : second ∉ declared P) (hne : first ≠ second) :
    (appendDecls P [(first, a), (second, b)]).body second = b := by
  have he : (second == first) = false := by simp [Ne.symm hne]
  simp only [appendDecls, ProgramOf.body, List.lookup_append, lookup_undeclared h,
    Option.none_or, List.lookup_cons, he, beq_self_eq_true,
    Option.getD_some]

private theorem ground_call (P : Program) (key : Name) (facts : List GroundPair)
    (h : P.body key = groundRelation facts) : P.pairs (.call key) = {pair | pair ∈ facts} := by
  change P.meaningAt P.sorts.interp key = _
  rw [P.meaningAt_eq, h, denoteAt_groundRelation]

def restrictInput (input : GTerm) (relation : PRel) : PRel :=
  {pair | pair ∈ relation ∧ pair.1 = input}

def pinned (input : GTerm) (key : Name) : Rel :=
  .seq (.span (answerSpan (input, input))) (.call key)

theorem pinned_exact (P : Program) (input : GTerm) (key : Name) :
    P.pairs (pinned input key) = restrictInput input (P.pairs (.call key)) := by
  ext ⟨left, right⟩
  change (∃ mid, (left, mid) ∈ (answerSpan (input, input)).denAt P.sorts.interp ∧
      (mid, right) ∈ P.pairs (.call key)) ↔ (left, right) ∈ P.pairs (.call key) ∧ left = input
  constructor
  · rintro ⟨mid, ⟨σ, hl, hm, _⟩, h⟩
    change left = (groundPattern input).bind σ at hl
    change mid = (groundPattern input).bind σ at hm
    rw [groundPattern_bind] at hl hm
    subst left mid
    exact ⟨h, rfl⟩
  · rintro ⟨h, he⟩
    subst left
    exact ⟨input, ⟨fun _ => input, (groundPattern_bind _ _).symm,
      (groundPattern_bind _ _).symm, fun _ hn => (List.not_mem_nil hn).elim⟩, h⟩

private theorem restrict_reach {seeds edges selected : List Fact} (pin : Usize)
    (hseed : ∀ fact, fact ∈ selected ↔ fact ∈ seeds ∧ fact.1 = pin) (fact : Fact) :
    Reach selected edges fact ↔ Reach seeds edges fact ∧ fact.1 = pin := by
  constructor
  · intro hr
    induction hr with
    | seed h =>
      obtain ⟨ho, he⟩ := (hseed _).mp h
      exact ⟨.seed ho, he⟩
    | step _ hEdge ih => exact ⟨.step ih.1 hEdge, ih.2⟩
  · rintro ⟨hr, he⟩
    induction hr with
    | seed h => exact .seed ((hseed _).mpr ⟨h, he⟩)
    | step _ hEdge ih => exact .step (ih he) hEdge

/-- Filtering the seeds is exact because a right extension keeps its first
coordinate. The edge index has the same denotation for both variants. -/
theorem specialization_exact {P : Program} {key : Name} {seed edge : Rel}
    {vertices : Nat} {seeds edges selected outputs : List Fact} (pin : Usize)
    (decode : Usize → GTerm)
    (hinj : ∀ x y, x.val < vertices → y.val < vertices → decode x = decode y → x = y)
    (hpin : pin.val < vertices)
    (hs : ∀ p ∈ seeds, Within vertices p) (he : ∀ p ∈ edges, Within vertices p)
    (hpartition : ∀ p, p ∈ selected ↔ p ∈ seeds ∧ p.1 = pin)
    (hclosed : ∀ p, p ∈ outputs ↔ Reach selected edges p)
    (hbody : P.body key = .or seed (.seq (.call key) edge))
    (hfreeS : seed.CallFree) (hfreeE : edge.CallFree)
    (hseed : P.pairs seed = {p | p ∈ seeds.map (decodeFact decode)})
    (hedge : P.pairs edge = {p | p ∈ edges.map (decodeFact decode)}) :
    P.pairs (pinned (decode pin) key) = {p | p ∈ outputs.map (decodeFact decode)} := by
  rw [pinned_exact, pairs_call_eq_reach hbody hfreeS hfreeE, hseed, hedge]
  ext pair
  change (RwLog.Optimized.Closure.Reach {p | p ∈ seeds.map (decodeFact decode)}
      {p | p ∈ edges.map (decodeFact decode)} pair ∧ pair.1 = decode pin) ↔
    pair ∈ outputs.map (decodeFact decode)
  rw [← map_reach_iff decode hinj hs he]
  constructor
  · rintro ⟨⟨raw, hr, rfl⟩, hfirst⟩
    have eq := hinj raw.1 pin (reach_within hs he hr).1 hpin hfirst
    exact List.mem_map.mpr ⟨raw, (hclosed raw).mpr ((restrict_reach pin hpartition raw).mpr ⟨hr, eq⟩), rfl⟩
  · intro h
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp h
    obtain ⟨hreach, hleft⟩ := (restrict_reach pin hpartition raw).mp ((hclosed raw).mp hraw)
    exact ⟨⟨raw, hreach, rfl⟩, congrArg decode hleft⟩


/-- The guard is a checked occurrence of the original first coordinate. -/
structure PinnedAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program) (guard : Span)
    (vertices : Vec store.TermId) (terms : List GTerm) (pin : Usize) : Prop where
  verticesAt : VerticesAt nm arena.nodes.val vertices.val terms
  live : pin.val < vertices.val.length
  guard_eq : P.pairs (.span guard) = {pair | pair = (decode terms pin, decode terms pin)}

private theorem guard_pinned (P : Program) (guard : Span) (value : GTerm) (key : Name)
    (h : P.pairs (.span guard) = {pair | pair = (value, value)}) :
    P.pairs (.seq (.span guard) (.call key)) = P.pairs (pinned value key) := by
  rw [pinned_exact]
  change (P.pairs (.span guard)).comp (P.pairs (.call key)) = restrictInput value (P.pairs (.call key))
  rw [h]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨mid, he, hp⟩
    have he' : (a, mid) = (value, value) := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, he⟩
    change a = value at he
    subst a
    exact ⟨value, rfl, hp⟩

private theorem decode_prefix (terms rest : List GTerm) (index : Usize)
    (h : index.val < terms.length) : decode (terms ++ rest) index = decode terms index := by
  unfold decode
  rw [List.getElem?_append_left h]

private theorem demand_spec (arena : store.Store) (query : eval.Expr) (q : Rel)
    (h : ExprAt nm names arena query q) :
    polyvariant.demand query ⦃ result =>
      match result with
      | none => True
      | some (raw, key) =>
        ∃ guard, q = .seq (.span guard) (.call (names key.val)) ∧ SpanAt nm arena.nodes.val raw guard ⦄ := by
  unfold polyvariant.demand
  cases h <;> try exact (WP.spec_ok _).mpr trivial
  case seq left right =>
    cases left <;> try exact (WP.spec_ok _).mpr trivial
    case span hg =>
      cases right <;> try exact (WP.spec_ok _).mpr trivial
      exact (WP.spec_ok _).mpr ⟨_, rfl, hg⟩

private def PinPost (nm : Option Nat → Sym) (arena out : store.Store) (P : Program) (guard : Span)
    (before after : Vec store.TermId) (terms : List GTerm) (result : Option Usize) : Prop :=
  Inv out ∧ out.nodes.val = arena.nodes.val ∧ GroundMemo nm out ∧
    out.ticks.val ≤ arena.ticks.val + readFactsBudget arena.nodes.val.length (.span guard) ∧
    match result with
    | none => True
    | some pin => before.val.length ≤ after.val.length ∧
        ∃ extra, PinnedAt nm out P guard after (terms ++ extra) pin

private theorem read_pin_spec (hnm : Function.Injective nm) (arena : store.Store)
    (vertices : Vec store.TermId) (P : Program) (raw : span.Span) (guard : Span)
    (terms : List GTerm) (hi : Inv arena) (hm : GroundMemo nm arena)
    (hs : SpanAt nm arena.nodes.val raw guard) (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hr : Room arena (readFactsBudget arena.nodes.val.length (.span guard))) :
    polyvariant.read_pin arena vertices raw ⦃ result out after =>
      PinPost nm arena out P guard vertices after terms result ⦄ := by
  unfold polyvariant.read_pin
  have hroom : (Vec.new Fact).val.length + readFactsSlots (.span guard) ≤ Usize.max := by
    simp only [Vec.from_val, List.length_nil, Nat.zero_add, readFactsSlots]
    scalar_tac
  step with read_facts_spec (names := fun _ => "") arena vertices (Vec.new Fact) (.Span raw) hnm hi (.span hs)
    hm hv FinitePlan.FactsAt.nil hr hroom as ⟨accepted, out, after, facts, grown, added, hread⟩
  have noPin : PinPost nm arena out P guard vertices after terms none :=
    ⟨hread.inv, hread.nodes, hread.memo, hread.cost, trivial⟩
  split
  · rename_i hy
    split
    · exact (WP.spec_ok _).mpr noPin
    have hfOne : facts.val.length = 1 := by scalar_tac
    have hi : (0#usize).val < facts.val.length := by scalar_tac
    step with Vec.index_usize_spec facts 0#usize hi as ⟨left, right, hraw⟩
    change (if left = right then ok (some left, out, after) else ok (none, out, after))
      ⦃ result out' after' => PinPost nm arena out' P guard vertices after' terms result ⦄
    split
    · rename_i he
      subst right
      have factsShape : facts.val = [(left, left)] := by
        obtain ⟨oneFact, hsingle⟩ := List.length_eq_one_iff.mp hfOne
        have hr : facts.val[(0#usize).val]? = some (left, left) := by
          rw [List.getElem?_eq_getElem hi]
          exact congrArg some hraw.symm
        rw [hsingle] at hr ⊢
        exact congrArg (fun f : Fact => [f]) (Option.some.inj hr)
      have hdecode := facts_decode hread.factsAt
      simp only [List.nil_append, factsShape, List.map_cons, List.map_nil] at hdecode
      have hs' := (hread.supported hy).2 P
      rw [← hdecode] at hs'
      have hguard : P.pairs (.span guard) = {pair | pair = (decode grown left, decode grown left)} := by
        ext pair
        simp only [hs', Set.mem_ofPred_eq, List.mem_singleton, decodeFact]
      have hlive : left.val < after.val.length := by
        have hfacts : FactsAt grown [(left, left)] added := by
          simpa only [factsShape, List.nil_append] using hread.factsAt
        cases hfacts with
        | cons hfact _ =>
          exact hread.vertices.length.symm ▸ (List.getElem?_eq_some_iff.mp hfact.1).1
      obtain ⟨more, hmore⟩ := hread.handles_ext
      obtain ⟨extra, rfl⟩ := hread.vertex_ext
      exact (WP.spec_ok _).mpr ⟨hread.inv, hread.nodes, hread.memo, hread.cost,
        by rw [hmore, List.length_append]; omega, extra, hread.vertices, hlive, hguard⟩
    · exact (WP.spec_ok _).mpr noPin
  · exact (WP.spec_ok _).mpr noPin

private def select (pin : Usize) (seeds : List Fact) : List Fact :=
  seeds.filter fun pair => pair.1 == pin

private theorem select_mem (pin : Usize) (seeds : List Fact) (pair : Fact) :
    pair ∈ select pin seeds ↔ pair ∈ seeds ∧ pair.1 = pin := by
  simp only [select, List.mem_filter, beq_iff_eq]

private theorem collect_pair_spec (first second : Usize) (raw : Fact)
    (a b : Vec Fact) (hrA : a.val.length < Usize.max) (hrB : b.val.length < Usize.max)
    (hd : first ≠ second) :
    (if raw.1 = first then do
        let out ← Vec.push a raw
        ok (out, b)
      else do
        let out ← if raw.1 = second then Vec.push b raw else ok b
        ok (a, out)) ⦃ outA outB => outA.val = a.val ++ select first [raw] ∧
          outB.val = b.val ++ select second [raw] ⦄ := by
  split
  · rename_i hy
    have hn : raw.1 ≠ second := fun he => hd (hy.symm.trans he)
    step with Vec.push_spec a raw hrA as ⟨out, hpush⟩
    constructor
    · simpa [select, hy] using hpush
    · simp [select, hn]
  · rename_i hfirst
    split
    · rename_i hy
      step with Vec.push_spec b raw hrB as ⟨out, hpush⟩
      constructor
      · simp [select, hfirst]
      · simpa [select, hy] using hpush
    · rename_i hn
      simp [select, hfirst, hn]

private def PartitionAt (first second : Usize) (seeds : List Fact) (pos : Nat)
    (a b : List Fact) : Prop :=
  pos ≤ seeds.length ∧ a = select first (seeds.take pos) ∧ b = select second (seeds.take pos)

private theorem partition_loop_spec (seeds : Slice Fact) (first second cursor : Usize)
    (a b : Vec Fact) (hd : first ≠ second) (h : PartitionAt first second seeds.val cursor.val a.val b.val) :
    polyvariant.partition_loop seeds first second a b cursor ⦃ outA outB =>
      outA.val = select first seeds.val ∧ outB.val = select second seeds.val ⦄ := by
  unfold polyvariant.partition_loop
  apply loop.spec_decr_nat (fun state : Vec Fact × Vec Fact × Usize => seeds.val.length - state.2.2.val)
    (fun state => PartitionAt first second seeds.val state.2.2.val state.1.val state.2.1.val)
  · rintro ⟨a, b, cursor⟩ ⟨hle, ha, hb⟩
    change cursor.val ≤ seeds.val.length at hle
    change a.val = select first (seeds.val.take cursor.val) at ha
    change b.val = select second (seeds.val.take cursor.val) at hb
    unfold polyvariant.partition_loop.body
    dsimp only
    split
    · have hi : cursor.val < seeds.val.length := by scalar_tac
      have hRoom (out : List Fact) (pin : Usize)
          (h : out = select pin (seeds.val.take cursor.val)) : out.length < Usize.max := by
        rw [h, select]
        have hlen := List.length_filter_le (p := fun pair : Fact => pair.1 == pin) (seeds.val.take cursor.val)
        exact (hlen.trans (List.length_take_le _ _)).trans_lt (hi.trans_le seeds.length_ineq)
      step with Slice.index_usize_spec seeds cursor hi as ⟨left, right, hf⟩
      step with collect_pair_spec first second (left, right) a b
        (hRoom a.val first ha) (hRoom b.val second hb) hd as ⟨nextA, nextB, hA, hB⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have hafter' : after.val = cursor.val + 1 := by scalar_tac
      have ht : seeds.val.take after.val = (seeds.val.take cursor.val) ++ [(left, right)] := by
        rw [hafter']
        rw [hf]
        exact List.take_succ_eq_append_getElem hi
      have hp (pin : Usize) :
          select pin (seeds.val.take after.val) = select pin (seeds.val.take cursor.val) ++
            select pin [(left, right)] := by rw [ht, select, List.filter_append]; rfl
      exact ⟨⟨by omega, by rw [hA, ha, hp], by rw [hB, hb, hp]⟩, by omega⟩
    · have he : cursor.val = seeds.val.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      change a.val = select first seeds.val ∧ b.val = select second seeds.val
      simpa only [he, List.take_length] using And.intro ha hb
  · exact h

private theorem partition_spec (seeds : Slice Fact) (first second : Usize) (hd : first ≠ second) :
    polyvariant.partition seeds first second ⦃ outA outB =>
      outA.val = select first seeds.val ∧ outB.val = select second seeds.val ⦄ := by
  apply partition_loop_spec seeds first second 0#usize (Vec.new Fact) (Vec.new Fact) hd
  simp [PartitionAt, select]

private theorem residual_loop_spec (arena : store.Store) (vertices : Slice store.TermId)
    (facts : Slice Fact) (nil : store.TermId) (body : eval.Expr) (next : Usize)
    (terms : List GTerm) (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hnil : arena.nodes.val[nil.val]? = some .Nil)
    (hw : ∀ fact ∈ facts.val, Within vertices.val.length fact)
    (hbound : next.val ≤ facts.val.length)
    (hbody : ExprAt nm names arena body (groundRelation ((facts.val.drop next.val).map (decodeFact (decode terms))))) :
    polyvariant.residual_loop vertices facts nil body next ⦃ out =>
      ExprAt nm names arena out (groundRelation (facts.val.map (decodeFact (decode terms)))) ⦄ := by
  unfold polyvariant.residual_loop
  apply loop.spec_decr_nat (fun state : eval.Expr × Usize => state.2.val)
    (fun state => state.2.val ≤ facts.val.length ∧ ExprAt nm names arena state.1
      (groundRelation ((facts.val.drop state.2.val).map (decodeFact (decode terms)))))
  · rintro ⟨body, cursor⟩ ⟨hle, hacc⟩
    change cursor.val ≤ facts.val.length at hle
    change ExprAt nm names arena body (groundRelation ((facts.val.drop cursor.val).map (decodeFact (decode terms)))) at hacc
    unfold polyvariant.residual_loop.body
    dsimp only
    split
    · have hpos : 0 < cursor.val := by scalar_tac
      step with Usize.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨before, hbefore⟩
      have hb : before.val + 1 = cursor.val := by scalar_tac
      have hi : before.val < facts.val.length := by omega
      step with Slice.index_usize_spec facts before hi as ⟨fact, hf⟩
      obtain ⟨left, right⟩ := fact
      have live := hw (left, right) (hf ▸ List.getElem_mem hi)
      step with Slice.index_usize_spec vertices left live.1 as ⟨l, hl⟩
      step with Slice.index_usize_spec vertices right live.2 as ⟨r, hr⟩
      obtain ⟨a, ha, hA⟩ := hv.lookup (hl ▸ List.getElem?_eq_getElem live.1)
      obtain ⟨b, hb', hB⟩ := hv.lookup (hr ▸ List.getElem?_eq_getElem live.2)
      have hspan : SpanAt nm arena.nodes.val ⟨l, r, nil⟩ (answerSpan (a, b)) := ⟨hA.repr, hB.repr, .nil hnil⟩
      have hdecode : decodeFact (decode terms) (left, right) = (a, b) := by
        simp only [decodeFact, decode, ha, hb', Option.getD_some]
      refine ⟨by omega, ?_, by omega⟩
      rw [List.drop_eq_getElem_cons hi, hb, List.map_cons, ← hf, hdecode]
      exact .or (.span hspan) hacc
    · have hz : cursor.val = 0 := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [hz, List.drop_zero] using hacc)
  · exact ⟨hbound, hbody⟩

private theorem residual_spec (arena : store.Store) (vertices : Slice store.TermId)
    (facts : Slice Fact) (nil : store.TermId) (terms : List GTerm)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hnil : arena.nodes.val[nil.val]? = some .Nil)
    (hw : ∀ fact ∈ facts.val, Within vertices.val.length fact) :
    polyvariant.residual vertices facts nil ⦃ out =>
      ExprAt nm names arena out (groundRelation (facts.val.map (decodeFact (decode terms)))) ⦄ := by
  have hlen : facts.len.val = facts.val.length := by scalar_tac
  exact residual_loop_spec arena vertices facts nil .Zero facts.len terms hv hnil hw hlen.le
    (by rw [hlen, List.drop_length]; exact .zero)


private theorem usize_bound (n : Usize) : n.val ≤ Usize.max := by scalar_tac

private theorem max_slots_two : 2 ≤ ProducerStreams.maxSlots := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [ProducerStreams.maxSlots, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, h]

private structure Materialized (nm : Option Nat → Sym) (names : Nat → Name) (out : store.Store)
    (original : Vec eval.Expr) (terms : List GTerm) (seeds edges : List Fact) (first second : Usize)
    (plan : polyvariant.Plan) : Prop where
  first_key : plan.first.val = original.val.length
  second_key : plan.second.val = original.val.length + 1
  seed_records : plan.work.seed_records.val = seeds.length
  edge_records : plan.work.edge_records.val = edges.length
  variants : ∃ (firstFacts secondFacts : List Fact) (firstBody secondBody : eval.Expr),
    (∀ p, p ∈ firstFacts ↔ Reach (select first seeds) edges p) ∧
    (∀ p, p ∈ secondFacts ↔ Reach (select second seeds) edges p) ∧
    plan.definitions.val = original.val ++ [firstBody, secondBody] ∧
    plan.work.first_answers.val = firstFacts.length ∧ plan.work.second_answers.val = secondFacts.length ∧
    ExprAt nm names out firstBody (groundRelation (firstFacts.map (decodeFact (decode terms)))) ∧
    ExprAt nm names out secondBody (groundRelation (secondFacts.map (decodeFact (decode terms))))

private def PlanPost (nm : Option Nat → Sym) (names : Nat → Name) (arena out : store.Store)
    (original : Vec eval.Expr) (terms : List GTerm) (seeds edges : List Fact) (first second : Usize)
    (result : polyvariant.Decision) : Prop :=
  Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + 1 ∧
    match result with
    | .Ready plan => Materialized nm names out original terms seeds edges first second plan
    | .Invalid retained | .Unsupported retained | .CapacityLimit retained => retained = original

private theorem plan_spec (arena : store.Store) (definitions : Vec eval.Expr)
    (vertices : Vec store.TermId) (seeds edges : Vec Fact) (first second : Usize)
    (limits : polyvariant.Limits) (terms : List GTerm) (hi : Inv arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hs : ∀ p ∈ seeds.val, Within vertices.val.length p) (he : ∀ p ∈ edges.val, Within vertices.val.length p)
    (hd : first ≠ second) (hr : Room arena 1) :
    polyvariant.plan arena definitions vertices seeds edges first second limits ⦃ result out =>
      PlanPost nm names arena out definitions terms seeds.val edges.val first second result ⦄ := by
  unfold polyvariant.plan
  dsimp only
  have refused : PlanPost nm names arena arena definitions terms seeds.val edges.val first second
      (.CapacityLimit definitions) := ⟨hi, Extends.refl _, Nat.le_add_right _ _, rfl⟩
  step with ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  have hcap : 2 ≤ limit.val := hlimit.symm ▸ max_slots_two
  step with Usize.sub_spec (x := limit) (y := 2#usize) (by scalar_tac) as ⟨available, havailable⟩
  split
  · exact (WP.spec_ok _).mpr refused
  have hdefinitions : definitions.val.length + 2 ≤ limit.val := by scalar_tac
  split
  · exact (WP.spec_ok _).mpr refused
  have hEdgeCap : edges.len.val ≤ limits.fact_records.val := by scalar_tac
  step with Usize.sub_spec (x := limits.fact_records) (y := edges.len) hEdgeCap as ⟨_, _⟩
  split
  · exact (WP.spec_ok _).mpr refused
  step with FiniteClosure.fits_capacity_spec vertices.len limits.pair_slots as ⟨fits, hfits⟩
  split
  · rename_i hfit
    have ha := (hfits.mp hfit).trans (usize_bound limits.pair_slots)
    step with Usize.mul_spec (x := vertices.len) (y := vertices.len) ha as ⟨slots, hslots⟩
    step with FiniteClosure.max_pair_slots_spec as ⟨_, _⟩
    split
    · exact (WP.spec_ok _).mpr refused
    have hw : vertices.len.val = vertices.val.length := by scalar_tac
    have he' : ∀ fact ∈ edges.deref.val, Within vertices.len.val fact := by
      simpa only [Vec.deref, Slice.from_val, hw] using he
    step with FiniteClosure.adjacency_spec vertices.len edges.deref he' as ⟨rows, hrows⟩
    step with partition_spec seeds.deref first second hd as ⟨selectedA, selectedB, hA, hB⟩
    have hsA : ∀ fact ∈ selectedA.deref.val, Within vertices.len.val fact := by
      intro fact hm
      apply hw.symm ▸ hs fact ?_
      have hp : fact ∈ select first seeds.val := by
        simpa only [Vec.deref, Slice.from_val, hA] using hm
      exact ((select_mem first seeds.val fact).mp hp).1
    have hsB : ∀ fact ∈ selectedB.deref.val, Within vertices.len.val fact := by
      intro fact hm
      apply hw.symm ▸ hs fact ?_
      have hp : fact ∈ select second seeds.val := by
        simpa only [Vec.deref, Slice.from_val, hB] using hm
      exact ((select_mem second seeds.val fact).mp hp).1
    have hrows' : FiniteClosure.RowsAt vertices.len.val edges.val rows.deref.val := by
      simpa only [Vec.deref, Slice.from_val] using hrows
    step with FiniteClosure.saturate_rows_spec vertices.len slots rows.deref selectedA.deref edges.val
      hslots hsA (by simpa only [hw] using he) hrows' as ⟨factsA, _, hdoneA⟩
    step with FiniteClosure.saturate_rows_spec vertices.len slots rows.deref selectedB.deref edges.val
      hslots hsB (by simpa only [hw] using he) hrows' as ⟨factsB, _, hdoneB⟩
    have hreachA (p : Fact) : p ∈ factsA.val ↔ Reach (select first seeds.val) edges.val p := by
      simpa only [Vec.deref, Slice.from_val, hA] using hdoneA p
    have hreachB (p : Fact) : p ∈ factsB.val ↔ Reach (select second seeds.val) edges.val p := by
      simpa only [Vec.deref, Slice.from_val, hB] using hdoneB p
    have hwithinA : ∀ fact ∈ factsA.deref.val, Within vertices.deref.val.length fact := by
      intro fact hm
      simp only [Vec.deref, Slice.from_val] at hm ⊢
      exact reach_within (fun x hx => hs x ((select_mem first seeds.val x).mp hx).1) he
        ((hreachA fact).mp hm)
    have hwithinB : ∀ fact ∈ factsB.deref.val, Within vertices.deref.val.length fact := by
      intro fact hm
      simp only [Vec.deref, Slice.from_val] at hm ⊢
      exact reach_within (fun x hx => hs x ((select_mem second seeds.val x).mp hx).1) he
        ((hreachB fact).mp hm)
    step with alloc_spec arena .Nil hi trivial hr as ⟨nil, out, hI, ht, _, extra, hn, hnil⟩
    have hv' : VerticesAt nm out.nodes.val vertices.deref.val terms := by
      rw [hn]
      simpa only [Vec.deref, Slice.from_val] using hv.append_nodes extra
    have hmax := usize_bound limit
    have hroom : definitions.val.length + 1 ≤ Usize.max := by omega
    step with Usize.add_spec (x := definitions.len) (y := 1#usize) (by simpa using hroom)
      as ⟨secondKey, hsecond⟩
    step with residual_spec (names := names) out vertices.deref factsA.deref nil terms hv' hnil hwithinA
      as ⟨bodyA, hbodyA⟩
    step with Vec.push_spec definitions bodyA (by omega) as ⟨extendedA, hextA⟩
    step with residual_spec (names := names) out vertices.deref factsB.deref nil terms hv' hnil hwithinB
      as ⟨bodyB, hbodyB⟩
    have hroomB : extendedA.val.length < Usize.max := by
      rw [hextA, List.length_append, List.length_singleton]
      omega
    step with Vec.push_spec extendedA bodyB hroomB as ⟨extended, hext⟩
    have hdefs : extended.val = definitions.val ++ [bodyA, bodyB] := by
      rw [hext, hextA, List.append_assoc]
      rfl
    refine ⟨hI, ⟨extra, hn⟩, ht.le, by scalar_tac, by scalar_tac, by scalar_tac,
      by scalar_tac, factsA.val, factsB.val, bodyA, bodyB, hreachA, hreachB, hdefs,
      by scalar_tac, by scalar_tac, ?_, ?_⟩
    · simpa only [Vec.deref, Slice.from_val] using hbodyA
    · simpa only [Vec.deref, Slice.from_val] using hbodyB
  · exact (WP.spec_ok _).mpr refused

private theorem dense_append {out : store.Store} {original residual : Vec eval.Expr} {P : Program}
    {rawA rawB : eval.Expr} {bodyA bodyB : Rel}
    (h : DenseProgramAt nm names out original.deref P)
    (hraw : residual.val = original.val ++ [rawA, rawB])
    (ha : ExprAt nm names out rawA bodyA) (hb : ExprAt nm names out rawB bodyB) :
    DenseProgramAt nm names out residual.deref
      (appendDecls P [(names original.val.length, bodyA), (names (original.val.length + 1), bodyB)]) := by
  refine ⟨h.injective, ?_, ?_⟩
  · simp only [appendDecls, Vec.deref, Slice.from_val]
    have hn := h.names_eq
    simp only [Vec.deref, Slice.from_val] at hn
    rw [List.map_append, hn, hraw, List.length_append]
    change (List.range original.val.length).map names ++
      [names original.val.length, names (original.val.length + 1)] =
        (List.range (original.val.length + 2)).map names
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
    rfl
  · rw [show residual.deref.val = original.deref.val ++ [rawA, rawB] by
      simpa only [Vec.deref, Slice.from_val] using hraw]
    exact List.rel_append h.entries (.cons ha (.cons hb .nil))

private theorem map_prefix (terms more : List GTerm) {facts : List Fact}
    (h : ∀ p ∈ facts, Within terms.length p) :
    facts.map (decodeFact (decode (terms ++ more))) = facts.map (decodeFact (decode terms)) := by
  apply List.map_congr_left
  intro p hp
  rw [decodeFact, decodeFact, decode_prefix _ _ _ (h p hp).1, decode_prefix _ _ _ (h p hp).2]

private def callee : Rel → Rel
  | .seq (.span _) (.call n) => .call n
  | _ => .zero

private def guardPart : Rel → Rel
  | .seq (.span guard) (.call _) => .span guard
  | _ => .zero

/-- The caller supplies arena room for input validation, graph and guard
reads, one scratch reset, and the single output constraint cell. -/
def compileBudget (arena : store.Store) (P : Program) (first second : Rel) : Nat :=
  SourceValidation.checkBudget P (.or first second) +
    FinitePlan.closeBudget arena P (callee first) +
    readFactsBudget arena.nodes.val.length (guardPart first) +
    readFactsBudget arena.nodes.val.length (guardPart second) + 2

/-- The emitted residuals are ordinary fresh rwLog declarations. Their
ground bodies execute with the existing evaluator. Every admitted
plan retains the original declaration meanings for all interpretations. -/
structure ReadyAt (nm : Option Nat → Sym) (names : Nat → Name) (out : store.Store)
    (original : Vec eval.Expr) (P : Program) (first second : Rel) (plan : polyvariant.Plan) : Prop where
  first_key : plan.first.val = original.val.length
  second_key : plan.second.val = original.val.length + 1
  residuals : ∃ factsA factsB : List GroundPair,
    let compiled := appendDecls P [(names plan.first.val, groundRelation factsA),
      (names plan.second.val, groundRelation factsB)]
    DenseProgramAt nm names out plan.definitions.deref compiled ∧
    plan.work.first_answers.val = factsA.length ∧ plan.work.second_answers.val = factsB.length ∧
    (∀ M key, key ∈ declared P → compiled.meaningAt M key = P.meaningAt M key) ∧
    compiled.pairs (.call (names plan.first.val)) = P.pairs first ∧
    compiled.pairs (.call (names plan.second.val)) = P.pairs second

private theorem readyAt {out : store.Store} {original : Vec eval.Expr} {P : Program}
    {key : Name} {seed edge : Rel} {seeds edges : List Fact} {terms : List GTerm}
    {first second : Usize} {plan : polyvariant.Plan}
    (gA gB : Span) (hD : DenseProgramAt nm names out original.deref P) (hClosed : ClosedCalls P)
    (hPlan : Materialized nm names out original terms seeds edges first second plan)
    (hinj : ∀ x y, x.val < terms.length → y.val < terms.length → decode terms x = decode terms y → x = y)
    (hA : first.val < terms.length) (hB : second.val < terms.length)
    (hs : ∀ p ∈ seeds, Within terms.length p) (he : ∀ p ∈ edges, Within terms.length p)
    (hguardA : P.pairs (.span gA) = {p | p = (decode terms first, decode terms first)})
    (hguardB : P.pairs (.span gB) = {p | p = (decode terms second, decode terms second)})
    (hbody : P.body key = .or seed (.seq (.call key) edge))
    (hfreeS : seed.CallFree) (hfreeE : edge.CallFree)
    (hseed : P.pairs seed = {p | p ∈ seeds.map (decodeFact (decode terms))})
    (hedge : P.pairs edge = {p | p ∈ edges.map (decodeFact (decode terms))}) :
    ReadyAt nm names out original P (.seq (.span gA) (.call key)) (.seq (.span gB) (.call key)) plan := by
  obtain ⟨factsA, factsB, rawA, rawB, hrA, hrB, hraw, hWorkA, hWorkB, hAexpr, hBexpr⟩ := hPlan.variants
  let bodyA := groundRelation (factsA.map (decodeFact (decode terms)))
  let bodyB := groundRelation (factsB.map (decodeFact (decode terms)))
  let firstName := names plan.first.val
  let secondName := names plan.second.val
  let extra := [(firstName, bodyA), (secondName, bodyB)]
  refine ⟨hPlan.first_key, hPlan.second_key, factsA.map (decodeFact (decode terms)),
    factsB.map (decodeFact (decode terms)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPlan.first_key, hPlan.second_key]
    exact dense_append hD hraw hAexpr hBexpr
  · simpa only [List.length_map] using hWorkA
  · simpa only [List.length_map] using hWorkB
  · exact fun M n hn => appendDecls.conservative P extra hClosed M n hn
  · have hfresh : firstName ∉ declared P := by
      intro hm
      have hbound := (hD.mem_names plan.first.val).mp hm
      rw [hPlan.first_key] at hbound
      exact (Nat.lt_irrefl _) (by simpa only [Vec.deref, Slice.from_val] using hbound)
    rw [ground_call _ _ _ (appendDecls.first_body P firstName secondName bodyA bodyB hfresh),
      guard_pinned P gA (decode terms first) key hguardA,
      specialization_exact first (decode terms) hinj hA hs he (select_mem first seeds)
        hrA hbody hfreeS hfreeE hseed hedge]
  · have hfresh : secondName ∉ declared P := by
      intro hm
      have hbound := (hD.mem_names plan.second.val).mp hm
      simp only [hPlan.second_key, Vec.deref, Slice.from_val] at hbound
      omega
    have hne : firstName ≠ secondName := by
      intro heq
      have hkeys := hD.injective heq
      change plan.first.val = plan.second.val at hkeys
      rw [hPlan.first_key, hPlan.second_key] at hkeys
      omega
    rw [ground_call _ _ _ (appendDecls.second_body P firstName secondName bodyA bodyB hfresh hne),
      guard_pinned P gB (decode terms second) key hguardB,
      specialization_exact second (decode terms) hinj hB hs he (select_mem second seeds)
        hrB hbody hfreeS hfreeE hseed hedge]

def CompilePost (nm : Option Nat → Sym) (names : Nat → Name) (arena out : store.Store)
    (original : Vec eval.Expr) (P : Program) (first second : Rel) (result : polyvariant.Decision) : Prop :=
  Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + compileBudget arena P first second ∧
    match result with
    | .Ready plan => ReadyAt nm names out original P first second plan
    | .Invalid retained | .Unsupported retained | .CapacityLimit retained => retained = original


/-- The native compiler either returns the original table or appends two
fresh exact specializations to a conservatively extended program. -/
theorem compile_spec (hnm : Function.Injective nm) (arena : store.Store)
    (original : Vec eval.Expr) (rawA rawB : eval.Expr) (limits : polyvariant.Limits)
    (P : Program) (first second : Rel) (hi : Inv arena)
    (hD : DenseProgramAt nm names arena original.deref P)
    (hA : ExprAt nm names arena rawA first) (hB : ExprAt nm names arena rawB second)
    (hr : Room arena (compileBudget arena P first second)) :
    polyvariant.compile arena original rawA rawB limits ⦃ result out =>
      CompilePost nm names arena out original P first second result ⦄ := by
  unfold polyvariant.compile
  have decline : CompilePost nm names arena arena original P first second (.Unsupported original) :=
    ⟨hi, Extends.refl _, Nat.le_add_right _ _, rfl⟩
  step with demand_spec arena rawA first hA as ⟨demandA, hdA⟩
  cases demandA with
  | none => exact (WP.spec_ok _).mpr decline
  | some pairA =>
    obtain ⟨firstGuard, relation⟩ := pairA
    step with demand_spec arena rawB second hB as ⟨demandB, hdB⟩
    cases demandB with
    | none => exact (WP.spec_ok _).mpr decline
    | some pairB =>
      obtain ⟨secondGuard, other⟩ := pairB
      change (if (relation != other) = true
        then ok (.Unsupported original, arena) else _) ⦃ result out =>
          CompilePost nm names arena out original P first second result ⦄
      split
      · exact (WP.spec_ok _).mpr decline
      rename_i hsame
      have heq : relation = other := of_not_not (fun hne => hsame (bne_iff_ne.mpr hne))
      subst other
      obtain ⟨gA, rfl, hgA⟩ := hdA
      obtain ⟨gB, rfl, hgB⟩ := hdB
      let key := names relation.val
      let qA : Rel := .seq (.span gA) (.call key)
      let qB : Rel := .seq (.span gB) (.call key)
      let validation := SourceValidation.checkBudget P (.or qA qB)
      let recognition := FinitePlan.closeBudget arena P (.call key)
      let readA := readFactsBudget arena.nodes.val.length (.span gA)
      let readB := readFactsBudget arena.nodes.val.length (.span gB)
      have hbudget : compileBudget arena P qA qB = validation + recognition + readA + readB + 2 := rfl
      have hr' : 40 * (arena.ticks.val + (validation + recognition + readA + readB + 2)) + 100 ≤ Usize.max := by
        change Room arena (compileBudget arena P qA qB) at hr
        simpa only [hbudget, Room] using hr
      step with copy_expr_spec rawA as ⟨copyA, hcopyA⟩
      subst copyA
      step with copy_expr_spec rawB as ⟨copyB, hcopyB⟩
      subst copyB
      have roomCheck : Room arena validation := by unfold Room; omega
      step with SourceValidation.check_spec hnm arena original.deref P (.Or rawA rawB) (.or qA qB)
        hi hD (.or hA hB) roomCheck as ⟨valid, checked, hIc, hnc, htc, hvalid⟩
      change checked.ticks.val ≤ arena.ticks.val + validation at htc
      split
      · rename_i hAccepted
        have hClosed := checked_closed (hvalid.mp hAccepted)
        have hxC : Extends arena checked := Extends.of_eq hnc
        have hrRecognize : Room checked (FinitePlan.closeBudget checked P (.call key)) := by
          have hcost : FinitePlan.closeBudget checked P (.call key) = recognition := by
            simp only [recognition, FinitePlan.closeBudget, hnc]
          unfold Room
          rw [hcost]
          omega
        step with ParallelSource.recognize_spec hnm checked original.deref P (.call key) (.Call relation)
          hIc (hD.extends hxC).programAt (.call relation) hrRecognize as
          ⟨graph, recognized, hIg, hng, htg, hgraph⟩
        have hnG := hng.trans hnc
        have htg' : recognized.ticks.val ≤ checked.ticks.val + recognition := by
          simpa only [recognition, FinitePlan.closeBudget, hnc] using htg
        cases graph with
        | none =>
          exact (WP.spec_ok _).mpr ⟨hIg, Extends.of_eq hnG, by rw [hbudget]; omega, rfl⟩
        | some graph =>
          obtain ⟨decl, seed, edge, eqKey, hbody, terms, hG⟩ := hgraph
          have eq : key = decl := RelOf.call.inj eqKey
          subst decl
          have hrClear : Room recognized 1 := by unfold Room; omega
          step with clear_spec recognized .A hIg hrClear as ⟨cleared, hn0, ht0, hI0, hc, _⟩
          have hn0' := hn0.trans hnG
          have hrA : Room cleared (readFactsBudget cleared.nodes.val.length (.span gA)) := by
            unfold Room
            rw [hn0']
            change 40 * (cleared.ticks.val + readA) + 100 ≤ Usize.max
            omega
          have hgA' : SpanAt nm cleared.nodes.val firstGuard gA := hn0'.symm ▸ hgA
          have hv0 : VerticesAt nm cleared.nodes.val graph.vertices.val terms := hn0.symm ▸ hG.vertices
          step with read_pin_spec hnm cleared graph.vertices P firstGuard gA terms hI0
            (FinitePlan.groundMemo_empty hc) hgA' hv0 hrA as ⟨pinA, afterA, verticesA, hpa⟩
          obtain ⟨hIA, hnA, hmA, htA, hpA⟩ := hpa
          have hnA' := hnA.trans hn0'
          have htA' : afterA.ticks.val ≤ cleared.ticks.val + readA := by simpa only [readA, hn0'] using htA
          cases pinA with
          | none =>
            exact (WP.spec_ok _).mpr ⟨hIA, Extends.of_eq hnA', by rw [hbudget]; omega, rfl⟩
          | some pinA =>
            obtain ⟨hWidthA, moreA, hPinA⟩ := hpA
            have hrB : Room afterA (readFactsBudget afterA.nodes.val.length (.span gB)) := by
              unfold Room
              rw [hnA']
              change 40 * (afterA.ticks.val + readB) + 100 ≤ Usize.max
              omega
            have hgB' : SpanAt nm afterA.nodes.val secondGuard gB := hnA'.symm ▸ hgB
            step with read_pin_spec hnm afterA verticesA P secondGuard gB (terms ++ moreA) hIA hmA
              hgB' hPinA.verticesAt hrB as ⟨pinB, afterB, verticesB, hpb⟩
            obtain ⟨hIB, hnB, _, htB, hpB⟩ := hpb
            have hnB' := hnB.trans hnA'
            have htB' : afterB.ticks.val ≤ afterA.ticks.val + readB := by simpa only [readB, hnA'] using htB
            have unsupported : CompilePost nm names arena afterB original P qA qB (.Unsupported original) :=
              ⟨hIB, Extends.of_eq hnB', by rw [hbudget]; omega, rfl⟩
            cases pinB with
            | none => exact (WP.spec_ok _).mpr unsupported
            | some pinB =>
              obtain ⟨hWidthB, moreB, hPinB⟩ := hpB
              change (if pinA = pinB then ok (.Unsupported original, afterB)
                else polyvariant.plan afterB original verticesB graph.seeds graph.edges pinA pinB limits)
                ⦃ result out => CompilePost nm names arena out original P qA qB result ⦄
              split
              · exact (WP.spec_ok _).mpr unsupported
              rename_i hDifferent
              have hWidth := hWidthA.trans hWidthB
              have hs : ∀ fact ∈ graph.seeds.val, Within verticesB.val.length fact :=
                fun fact hf => ⟨(hG.seedsWithin fact hf).1.trans_le hWidth, (hG.seedsWithin fact hf).2.trans_le hWidth⟩
              have he : ∀ fact ∈ graph.edges.val, Within verticesB.val.length fact :=
                fun fact hf => ⟨(hG.edgesWithin fact hf).1.trans_le hWidth, (hG.edgesWithin fact hf).2.trans_le hWidth⟩
              have hrPlan : Room afterB 1 := by unfold Room; omega
              step with plan_spec (names := names) afterB original verticesB graph.seeds graph.edges pinA pinB limits
                ((terms ++ moreA) ++ moreB) hIB hPinB.verticesAt hs he hDifferent hrPlan as
                ⟨result, out, hPlan⟩
              obtain ⟨hIo, hxo, hto, hresult⟩ := hPlan
              have hxo' := (Extends.of_eq hnB').trans hxo
              refine ⟨hIo, hxo', by rw [hbudget]; omega, ?_⟩
              cases result with
              | Invalid retained | Unsupported retained | CapacityLimit retained => exact hresult
              | Ready plan =>
                let grown := (terms ++ moreA) ++ moreB
                have hs' : ∀ fact ∈ graph.seeds.val, Within grown.length fact := hPinB.verticesAt.length ▸ hs
                have he' : ∀ fact ∈ graph.edges.val, Within grown.length fact := hPinB.verticesAt.length ▸ he
                have hinj (i j : Usize) (hI : i.val < grown.length) (hJ : j.val < grown.length) :
                    decode grown i = decode grown j → i = j :=
                  decode_injective hPinB.verticesAt i j (hPinB.verticesAt.length.symm ▸ hI)
                    (hPinB.verticesAt.length.symm ▸ hJ)
                have liveA : pinA.val < (terms ++ moreA).length := hPinA.verticesAt.length ▸ hPinA.live
                have pinA' : pinA.val < grown.length :=
                  hPinB.verticesAt.length ▸ hPinA.live.trans_le hWidthB
                have pinB' : pinB.val < grown.length := hPinB.verticesAt.length ▸ hPinB.live
                have hguardA : P.pairs (.span gA) = {p | p = (decode grown pinA, decode grown pinA)} := by
                  rw [show decode grown pinA = decode (terms ++ moreA) pinA from decode_prefix _ _ _ liveA]
                  exact hPinA.guard_eq
                have originalWidth {facts : List Fact} (h : ∀ fact ∈ facts, Within graph.vertices.val.length fact) :
                    ∀ fact ∈ facts, Within terms.length fact := hG.vertices.length ▸ h
                have hseed : P.pairs seed = {p | p ∈ graph.seeds.val.map (decodeFact (decode grown))} := by
                  change P.pairs seed = {p | p ∈ graph.seeds.val.map (decodeFact (decode ((terms ++ moreA) ++ moreB)))}
                  rw [List.append_assoc, map_prefix _ _ (originalWidth hG.seedsWithin)]
                  exact hG.seedPairs
                have hedge : P.pairs edge = {p | p ∈ graph.edges.val.map (decodeFact (decode grown))} := by
                  change P.pairs edge = {p | p ∈ graph.edges.val.map (decodeFact (decode ((terms ++ moreA) ++ moreB)))}
                  rw [List.append_assoc, map_prefix _ _ (originalWidth hG.edgesWithin)]
                  exact hG.edgePairs
                exact readyAt gA gB (hD.extends hxo') hClosed hresult hinj pinA' pinB' hs' he' hguardA
                  hPinB.guard_eq hbody hG.seedFree hG.edgeFree hseed hedge
      · exact (WP.spec_ok _).mpr ⟨hIc, Extends.of_eq hnc, by rw [hbudget]; omega, rfl⟩

end RwLogVerified.Polyvariant
