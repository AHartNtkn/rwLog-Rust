import RwLogVerified.ProductiveDemandSource
import RwLogVerified.FinitePlan

/-! Pair indexing and projection for the native productive source reader. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.ProductiveSource

open FiniteClosure (Fact)
open RwLog.Optimized.FiniteJoinPlan (GroundPair)

def PairInserted (before : List Fact) (pair : Fact) (after : List Fact) : Prop :=
  (after = before ∧ pair ∈ before) ∨ (after = before ++ [pair] ∧ pair ∉ before)

private theorem pair_id_loop_spec (pairs : Vec Fact) (pair : Fact) (index : Usize)
    (hroom : pairs.val.length < Usize.max) (hindex : index.val ≤ pairs.val.length)
    (hmiss : pair ∉ pairs.val.take index.val) :
    productive_source.pair_id_loop pairs pair index ⦃ out =>
      PairInserted pairs.val pair out.2.val ∧ out.2.val[out.1.val]? = some pair ⦄ := by
  obtain ⟨left, right⟩ := pair
  unfold productive_source.pair_id_loop
  apply loop.spec_decr_nat (fun cursor : Usize => pairs.val.length - cursor.val)
    (fun cursor => cursor.val ≤ pairs.val.length ∧ (left, right) ∉ pairs.val.take cursor.val)
  · intro cursor ⟨hi, hnew⟩
    unfold productive_source.pair_id_loop.body
    dsimp only
    split
    · have hb : cursor.val < pairs.val.length := by scalar_tac
      step with Vec.index_usize_spec pairs cursor hb as ⟨x, y, hfact⟩
      have next_spec (hne : (x, y) ≠ (left, right)) :
          ((do let next ← cursor + 1#usize
               ok (cont next)) : Result (ControlFlow Usize (Usize × Vec Fact))) ⦃ event =>
            match event with
            | done out => PairInserted pairs.val (left, right) out.2.val ∧
                out.2.val[out.1.val]? = some (left, right)
            | cont next => next.val ≤ pairs.val.length ∧ (left, right) ∉ pairs.val.take next.val ∧
                pairs.val.length - next.val < pairs.val.length - cursor.val ⦄ := by
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hn, List.take_succ_eq_append_getElem hb, ← hfact, List.mem_append, List.mem_singleton]
        exact fun hm => hm.elim hnew (fun eq => hne eq.symm)
      change WP.spec (if x = left then if y = right then ok (done (cursor, pairs)) else
        (do let next ← cursor + 1#usize; ok (cont next)) else
        (do let next ← cursor + 1#usize; ok (cont next))) _
      split
      · rename_i hx
        split
        · rename_i hy
          subst x
          subst y
          have hm : (left, right) ∈ pairs.val :=
            by simpa only [← hfact] using List.getElem_mem hb
          rw [WP.spec_ok]
          exact ⟨Or.inl ⟨rfl, hm⟩, by rw [List.getElem?_eq_getElem hb, ← hfact]⟩
        · rename_i hne
          refine WP.spec_mono (next_spec fun eq => hne (congrArg Prod.snd eq)) ?_
          intro event hevent
          cases event <;> exact hevent
      · rename_i hne
        refine WP.spec_mono (next_spec fun eq => hne (congrArg Prod.fst eq)) ?_
        intro event hevent
        cases event <;> exact hevent
    · have he : cursor.val = pairs.val.length := by scalar_tac
      have fresh : (left, right) ∉ pairs.val := by simpa [he] using hnew
      step with Vec.push_spec pairs (left, right) hroom as ⟨extended, hext⟩
      refine ⟨Or.inr ⟨hext, fresh⟩, ?_⟩
      simp [he, hext]
  · exact ⟨hindex, hmiss⟩

theorem pair_id_spec (pairs : Vec Fact) (pair : Fact) (hr : pairs.val.length < Usize.max) :
    productive_source.pair_id pairs pair ⦃ out =>
      PairInserted pairs.val pair out.2.val ∧ out.2.val[out.1.val]? = some pair ⦄ := by
  unfold productive_source.pair_id
  exact pair_id_loop_spec pairs pair 0#usize hr (by simp) (by simp)

theorem add_edge_spec (edges : Vec Fact) (child parent : Usize) (hr : edges.val.length < Usize.max) :
    productive_source.add_edge edges child parent ⦃ out => PairInserted edges.val (child, parent) out.val ⦄ := by
  unfold productive_source.add_edge
  step with pair_id_spec edges (child, parent) hr as ⟨_, out, he, _⟩
  exact he

def select (root : Usize) (pairs : List Fact) (facts : List Fact) : List Fact :=
  facts.filterMap fun fact => if fact.1 = root then pairs[fact.2.val]? else none

private theorem root_pairs_loop_spec (root : Usize) (facts pairs : Slice Fact)
    (hids : ∀ fact ∈ facts.val, fact.2.val < pairs.val.length)
    (selected : Vec Fact) (cursor : Usize) (hi : cursor.val ≤ facts.val.length)
    (hselected : selected.val = select root pairs.val (facts.val.take cursor.val)) :
    productive_source.root_pairs_loop root facts pairs selected cursor ⦃ out =>
      out.val = select root pairs.val facts.val ⦄ := by
  unfold productive_source.root_pairs_loop
  apply loop.spec_decr_nat (fun state : Vec Fact × Usize => facts.val.length - state.2.val)
    (fun state => state.2.val ≤ facts.val.length ∧
      state.1.val = select root pairs.val (facts.val.take state.2.val))
  · rintro ⟨selected, cursor⟩ ⟨hc, hsel⟩
    unfold productive_source.root_pairs_loop.body
    dsimp only at hc hsel ⊢
    split
    · have hb : cursor.val < facts.val.length := by scalar_tac
      step with Slice.index_usize_spec facts cursor hb as ⟨tag, hfact⟩
      obtain ⟨key, id⟩ := tag
      have hm : (key, id) ∈ facts.val := by
        simpa only [← hfact] using List.getElem_mem hb
      have hLen : selected.val.length ≤ cursor.val := by
        rw [hsel, select]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hroom : selected.val.length < Usize.max := by scalar_tac
      have hselect :
          (if key = root then do
            let pair ← Slice.index_usize pairs id
            Vec.push selected pair
          else ok selected) ⦃ out =>
            out.val = selected.val ++ select root pairs.val [(key, id)] ⦄ := by
        split
        · rename_i hkey
          have hId := hids _ hm
          step with Slice.index_usize_spec pairs id hId as ⟨pair, hpair⟩
          step with Vec.push_spec selected pair hroom as ⟨out, hout⟩
          simp [select, hkey, List.getElem?_eq_getElem hId, ← hpair, hout]
        · rename_i hkey
          rw [WP.spec_ok]
          simp [select, hkey]
      step with hselect as ⟨next, hnext⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨i, hi⟩
      have hn : i.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hb, ← hfact, hnext, hsel]
      simp only [select, List.filterMap_append]
    · have he : cursor.val = facts.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [he, List.take_length] using hsel
  · exact ⟨hi, hselected⟩

theorem root_pairs_spec (root : Usize) (facts pairs : Slice Fact)
    (hids : ∀ fact ∈ facts.val, fact.2.val < pairs.val.length) :
    productive_source.root_pairs root facts pairs ⦃ out =>
      out.val = select root pairs.val facts.val ⦄ := by
  unfold productive_source.root_pairs
  exact root_pairs_loop_spec root facts pairs hids (Vec.new Fact) 0#usize (by simp) (by simp [select])

open FinitePlan (VerticesAt FactsAt FactAt facts_decode decode make_answers_pairs)
open FiniteClosure (Within decodeFact)
open RwLog.Optimized.DemandUnion (Graph GraphAt)
open RwLog.Optimized.DemandScc (Key)

theorem mem_select (root : Usize) (pairs facts : List Fact) (pair : Fact) :
    pair ∈ select root pairs facts ↔ ∃ id, (root, id) ∈ facts ∧ pairs[id.val]? = some pair := by
  unfold select
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨key, id⟩, hmem, hs⟩
    by_cases he : key = root
    · subst key
      exact ⟨id, hmem, by simpa using hs⟩
    · simp [he] at hs
  · rintro ⟨id, hmem, hget⟩
    exact ⟨(root, id), hmem, by simpa using hget⟩

def decodedPair (pairs : List GroundPair) (id : Usize) : GroundPair :=
  pairs[id.val]?.getD (.sym "", .sym "")

private theorem select_within {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {pairs : List Fact} {ground : List GroundPair}
    (hv : VerticesAt nm nodes handles terms) (hp : FactsAt terms pairs ground)
    {root : Usize} {facts : List Fact} {p : Fact} (he : p ∈ select root pairs facts) :
    Within handles.length p := by
  obtain ⟨id, _, hPair⟩ := (mem_select ..).mp he
  have hGround : ground[id.val]? = some (decodeFact (decode terms) p) := by
    rw [← facts_decode hp, List.getElem?_map, hPair, Option.map_some]
  have hAt := FactsAt.at_index hp id.val _ _ hPair hGround
  exact ⟨hv.length.symm ▸ (List.getElem?_eq_some_iff.mp hAt.1).1,
    hv.length.symm ▸ (List.getElem?_eq_some_iff.mp hAt.2).1⟩

private theorem select_decodes {terms : List GTerm} {pairs : List Fact} {ground : List GroundPair}
    (hp : FactsAt terms pairs ground) (root : Usize) (facts : List Fact)
    (hids : ∀ f ∈ facts, f.2.val < pairs.length) (pair : GroundPair) :
    pair ∈ (select root pairs facts).map (decodeFact (decode terms)) ↔
      ∃ id, (root, id) ∈ facts ∧ decodedPair ground id = pair := by
  constructor
  · intro hm
    obtain ⟨raw, hRaw, hr⟩ := List.mem_map.mp hm
    obtain ⟨id, hId, hPair⟩ := (mem_select ..).mp hRaw
    refine ⟨id, hId, ?_⟩
    rw [decodedPair, ← facts_decode hp, List.getElem?_map, hPair, Option.map_some, Option.getD_some]
    exact hr
  · rintro ⟨id, hId, hr⟩
    have hbound := hids (root, id) hId
    refine List.mem_map.mpr ⟨pairs[id.val], (mem_select ..).mpr
      ⟨id, hId, List.getElem?_eq_getElem hbound⟩, ?_⟩
    simpa only [decodedPair, ← facts_decode hp, List.getElem?_map,
      List.getElem?_eq_getElem hbound, Option.map_some, Option.getD_some] using hr

/-- The immutable source interpretation of the retained dense handles. -/
structure Description (names : List Name) where
  graph : Graph names.length
  definitions : Nat
  edges : List Fact
  seeds : List Fact
  keys : Usize → Key names.length
  terms : List GTerm
  pairs : List GroundPair

structure CapturedAt (nm : Option Nat → Sym) (P : Program) (names : List Name) (q : Rel)
    (description : Description names) (source : productive_source.Captured) : Prop where
  graph : GraphAt P names description.graph
  arena : Inv source.arena
  vertices : VerticesAt nm source.arena.nodes.val source.vertices.val description.terms
  pairs : FactsAt description.terms source.pairs.val description.pairs
  tags : ProductiveDemand.TableAt description.definitions source.pairs.val.length
    description.edges description.seeds source.table
  encoding : ProductiveDemand.Encodes description.graph description.definitions description.keys
    (decodedPair description.pairs) description.edges description.seeds
  root : source.root.val < description.definitions
  inside : description.keys source.root ∈ description.graph.active
  query : q = .call (names.get (description.keys source.root))

def Observes (nm : Option Nat → Sym) (P : Program) (names : List Name) (q : Rel)
    (description : Description names) (before : productive_source.Captured) (limit : Nat)
    (out : productive_source.Observation) : Prop :=
  out.edge_visits.val ≤ limit ∧
  (∃ progress : productive_demand.Progress,
    ProductiveDemand.ProgressAt description.definitions before.pairs.val.length
      description.edges description.seeds limit before.table progress ∧
    out.edge_visits = progress.edge_visits ∧ out.facts_processed = progress.facts_processed) ∧
  match out.report with
  | .Pending next => CapturedAt nm P names q description next ∧ next.arena = before.arena ∧
      next.keys = before.keys ∧ next.inspected = before.inspected ∧ out.edge_visits.val = limit
  | .Complete answers arena => Inv arena ∧ Extends before.arena arena ∧
      rustAnswerPairs nm arena P.sorts.interp answers = P.pairs q

/-- The native renderer reports the exact source relation when the tagged
table completes. A partial step retains its immutable source description. -/
theorem advance_spec {nm : Option Nat → Sym} {P : Program} {names : List Name} {q : Rel}
    {description : Description names} (source : productive_source.Captured) (limit : Usize)
    (h : CapturedAt nm P names q description source) (hr : Room source.arena 1) :
    source.advance limit ⦃ Observes nm P names q description source limit.val ⦄ := by
  unfold productive_source.Captured.advance
  step with ProductiveDemand.advance_spec description.definitions source.pairs.val.length
    description.edges description.seeds source.table limit h.tags as ⟨progress, hp⟩
  cases hdone : progress.complete with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hp.visitedBound, ⟨progress, hp, rfl, rfl⟩, ⟨h.graph, h.arena, h.vertices, h.pairs, hp.table, h.encoding,
      h.root, h.inside, h.query⟩, rfl, rfl, rfl, hp.paused hdone⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    step with ProductiveDemand.published_spec progress.table as ⟨facts, hfacts⟩
    have hids (f : Fact) (hf : f ∈ facts.val) : f.2.val < source.pairs.val.length := by
      rw [hfacts] at hf
      exact (hp.table.index.bounded f hf).2
    step with root_pairs_spec source.root facts source.pairs.deref (by simpa [Vec.deref] using hids)
      as ⟨selected, hselected⟩
    step with alloc_spec source.arena .Nil h.arena trivial hr as ⟨nil, arena, hi, _, _, more, hnodes, hnil⟩
    have hv : VerticesAt nm arena.nodes.val source.vertices.deref.val description.terms := by
      rw [hnodes]
      simpa [Vec.deref] using h.vertices.append_nodes more
    have hv' (f : Fact) (hf : f ∈ selected.deref.val) : Within source.vertices.deref.val.length f := by
      rw [show selected.deref.val = selected.val by simp [Vec.deref], hselected] at hf
      exact select_within hv (by simpa [Vec.deref] using h.pairs) hf
    step with make_answers_pairs arena source.vertices.deref selected.deref nil description.terms
      P.sorts.interp hv hnil hv' as ⟨answers, hanswers⟩
    refine ⟨hp.visitedBound, ⟨progress, hp, rfl, rfl⟩, hi, ⟨more, hnodes⟩, ?_⟩
    have hDone := hp.complete.mp hdone
    have hReport := hp.table.source_report h.graph hDone h.encoding h.root h.inside
    rw [h.query, ← hReport, hanswers]
    ext pair
    have hm := select_decodes h.pairs source.root facts.val hids pair
    simpa [ProductiveDemand.projected, hselected, hfacts, Vec.deref] using hm

end RwLogVerified.ProductiveSource
