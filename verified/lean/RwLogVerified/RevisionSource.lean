import RwLogVerified.ParallelSource
import RwLogVerified.RevisionClosureRefinement
import RwLogVerified.SearchInspect

/-!
# Checked finite source revisions

Each accepted right-linear query has one atomic left coordinate. Its
right coordinates are a unary reachability problem on an ordered atomic
carrier. A repair uses old numeric indices only after verifying that the
new arena has the same ordered symbols and left coordinate.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog RwLog.Optimized
open RwLogVerified.FiniteClosure (Fact Within Reach decodeFact)
open RwLogVerified.FinitePlan (VerticesAt GroundAt closeBudget decode decode_injective)
open RwLogVerified.ParallelSource (GroundGraphAt GraphAt)
open RwLogVerified.RevisionClosure (encodeSnapshot PreparedAt sourceIndex)

namespace RwLogVerified.RevisionSource

variable {nm : Option Nat → Sym} {names : Nat → Name}

def atomTerm (nm : Option Nat → Sym) (label : U32) : GTerm := .sym (nm (some label.val))

private theorem unary_reach (left : Usize) (seeds : List Usize) (edges : List Fact) (p : Fact) :
    Reach (seeds.map (fun v => (left, v))) edges p ↔ p.1 = left ∧
      SemiNaive.Reach (Optimized.RevisionClosure.Index.ofEdges edges.toFinset).outgoing seeds.toFinset p.2 := by
  let index := Optimized.RevisionClosure.Index.ofEdges edges.toFinset
  constructor
  · intro h
    induction h with
    | seed h =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, .seed (List.mem_toFinset.mpr hy)⟩
    | @step x y z _ hEdge ih =>
      exact ⟨ih.1, .step ih.2 ((index.outgoing_exact y z).mpr (List.mem_toFinset.mpr hEdge))⟩
  · rcases p with ⟨x, y⟩
    change x = left ∧ SemiNaive.Reach index.outgoing seeds.toFinset y → Reach _ edges (x, y)
    rintro ⟨rfl, h⟩
    induction h with
    | seed hy => exact .seed (List.mem_map_of_mem (List.mem_toFinset.mp hy))
    | @step y z _ hEdge ih =>
      exact .step ih (List.mem_toFinset.mp ((index.outgoing_exact y z).mp hEdge))

private def carrier (p q : Optimized.RevisionClosure.Snapshot Usize) : Finset Usize :=
  (p.seeds ∪ q.seeds) ∪ ((p.edges ∪ q.edges).image Prod.fst ∪ (p.edges ∪ q.edges).image Prod.snd)

private theorem carrier_left (p q : Optimized.RevisionClosure.Snapshot Usize) :
    Optimized.RevisionClosure.Fits (carrier p q) p := by
  refine ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h), ?_⟩
  intro e h
  have hh := Finset.mem_union_left q.edges h
  exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)),
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))⟩

private theorem carrier_right (p q : Optimized.RevisionClosure.Snapshot Usize) :
    Optimized.RevisionClosure.Fits (carrier p q) q := by
  have he : carrier q p = carrier p q := by simp only [carrier, Finset.union_comm q.seeds, Finset.union_comm q.edges]
  exact he ▸ carrier_left q p

private def concreteEdit (old current : Optimized.RevisionClosure.Snapshot Usize) :
    Optimized.RevisionClosure.Edit Usize :=
  ⟨current.seeds \ old.seeds, old.seeds \ current.seeds,
    current.edges \ old.edges, old.edges \ current.edges⟩

private theorem apply_concreteEdit (old current : Optimized.RevisionClosure.Snapshot Usize) :
    old.apply (concreteEdit old current) = current := by
  have update {α : Type} [DecidableEq α] (a b : Finset α) : a \ (a \ b) ∪ (b \ a) = b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  cases current
  simp only [Optimized.RevisionClosure.Snapshot.apply, concreteEdit, update]

abbrev SourceAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (source : revision_source.Source) :=
  ParallelSource.FallbackAt nm names P q ⟨source.unfolding, source.query⟩

abbrev KeepsSource (unfolding : eval.Unfolding) (query : eval.Expr) (source : revision_source.Source) :=
  ParallelSource.KeepsSource unfolding query ⟨source.unfolding, source.query⟩

structure InputAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (input : revision_source.Input) : Prop where
  source : SourceAt nm names P q input.source
  left : input.left.val < input.labels.val.length
  graph : ∃ decl seed edge seeds, q = .call decl ∧ P.body decl = .or seed (.seq (.call decl) edge) ∧
    GroundGraphAt nm input.source.unfolding.arena P seed edge ⟨input.vertices, seeds, input.edges⟩
      (input.labels.val.map (atomTerm nm)) ∧
    seeds.val = input.seeds.val.map (fun y => (input.left, y))

private def inputSnapshot (input : revision_source.Input) := encodeSnapshot input.seeds.deref input.edges.deref

private def packed (input : revision_source.Input) (state : revision_closure.Prepared) : revision_source.SourceRevision :=
  ⟨input.source, input.vertices, input.labels, input.left, state⟩

def ReadyAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (ready : revision_source.SourceRevision) : Prop :=
  ∃ input, InputAt nm names P q input ∧ ready = packed input ready.state ∧
    PreparedAt input.labels.val.length ready.state (inputSnapshot input)

def renderedPairs (nm : Option Nat → Sym) (labels : List U32) (left : Usize) (right : List Usize) : PRel :=
  {p | p ∈ right.map (fun y => decodeFact (decode (labels.map (atomTerm nm))) (left, y))}

private theorem decoded_exact (P : Program) (q : Rel) (input : revision_source.Input)
    (hInput : InputAt nm names P q input) (state : revision_closure.Prepared)
    (hState : PreparedAt input.labels.val.length state (inputSnapshot input)) :
    renderedPairs nm input.labels.val input.left state.known.facts.val = P.pairs q := by
  obtain ⟨decl, seed, edge, seeds, hq, hBody, hGraph, hFiber⟩ := hInput.graph
  let terms := input.labels.val.map (atomTerm nm)
  have hinj (x y : Usize) := decode_injective hGraph.vertices x y
  rw [hq, Closure.pairs_call_eq_reach hBody hGraph.seedFree hGraph.edgeFree, hGraph.seedPairs, hGraph.edgePairs]
  ext point
  have he := FiniteClosure.map_reach_iff (decode terms) hinj hGraph.seedsWithin hGraph.edgesWithin point
  simp only [Set.mem_ofPred_eq]
  rw [← he]
  simp only [renderedPairs, Set.mem_ofPred_eq, List.mem_map]
  have hKnown (p : Fact) : Reach seeds.val input.edges.val p ↔
      p.1 = input.left ∧ p.2 ∈ state.known.facts.val := by
    rw [hFiber, unary_reach, hState.facts]
    have hSeeds : (inputSnapshot input).seeds = input.seeds.val.toFinset :=
      congrArg List.toFinset (RevisionClosure.deref_values input.seeds)
    have hEdges : (inputSnapshot input).edges = input.edges.val.toFinset :=
      congrArg List.toFinset (RevisionClosure.deref_values input.edges)
    change _ ↔ p.1 = input.left ∧ SemiNaive.Reach
      (Optimized.RevisionClosure.Index.ofEdges (inputSnapshot input).edges).outgoing (inputSnapshot input).seeds p.2
    rw [hSeeds, hEdges]
  constructor
  · rintro ⟨y, hy, hPoint⟩
    exact ⟨(input.left, y), (hKnown _).mpr ⟨rfl, hy⟩, hPoint⟩
  · rintro ⟨⟨x, y⟩, hReach, hPoint⟩
    obtain ⟨rfl, hy⟩ := (hKnown _).mp hReach
    exact ⟨y, hy, hPoint⟩

private structure ArenaRead (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (initial current : eval.Unfolding) (budget : Nat) : Prop where
  unfolding : UnfoldingAt nm names P current
  nodes : current.arena.nodes.val = initial.arena.nodes.val
  definitions : current.definitions = initial.definitions
  memo : current.memo = initial.memo
  ticks : current.arena.ticks.val ≤ initial.arena.ticks.val + budget

private theorem ArenaRead.mono {P : Program} {initial current : eval.Unfolding} {a b : Nat}
    (h : ArenaRead nm names P initial current a) (hle : a ≤ b) : ArenaRead nm names P initial current b :=
  ⟨h.unfolding, h.nodes, h.definitions, h.memo, h.ticks.trans (Nat.add_le_add_left hle _)⟩

private def OnSuccess {α : Type} (p : α → Prop) : Option α → Prop
  | some a => p a
  | none => True

private theorem read_labels_spec (initial : eval.Unfolding) (vertices : Slice store.TermId)
    (P : Program) (terms : List GTerm) (hi : UnfoldingAt nm names P initial)
    (hv : VerticesAt nm initial.arena.nodes.val vertices.val terms)
    (hr : Room initial.arena vertices.val.length) :
    revision_source.read_labels initial vertices ⦃ result next =>
      ArenaRead nm names P initial next vertices.val.length ∧
      OnSuccess (fun labels => labels.val.map (atomTerm nm) = terms) result ⦄ := by
  unfold revision_source.read_labels revision_source.read_labels_loop
  apply loop.spec_decr_nat (fun (st : eval.Unfolding × Vec U32 × Usize) => vertices.val.length - st.2.2.val)
    (fun st => st.2.2.val ≤ vertices.val.length ∧ ArenaRead nm names P initial st.1 st.2.2.val ∧
      st.2.1.val.map (atomTerm nm) = terms.take st.2.2.val)
  · rintro ⟨session, labels, cursor⟩ ⟨hAt, hRead, hPrefix⟩
    unfold revision_source.read_labels_loop.body
    dsimp only at hAt hRead hPrefix ⊢
    split
    · rename_i hNative
      have hIdx : cursor.val < vertices.val.length := by scalar_tac
      have hTermIdx : cursor.val < terms.length := hv.length ▸ hIdx
      have hStep : Room session.arena 1 := by
        have ht := hRead.ticks
        unfold Room at hr ⊢
        omega
      step with Slice.index_usize_spec vertices cursor hIdx as ⟨handle, hHandle⟩
      step with unfolding_inspect_spec session handle hRead.unfolding hStep
        as ⟨node, next, hNode, hNext, hDefs, hMemo, hNodes, hTicks⟩
      have keep : ArenaRead nm names P initial next (cursor.val + 1) :=
        ⟨hNext, hNodes.trans hRead.nodes, hDefs.trans hRead.definitions, hMemo.trans hRead.memo,
          by have ht := hRead.ticks; omega⟩
      cases node with
      | none => exact (WP.spec_ok _).mpr ⟨keep.mono (by omega), trivial⟩
      | some node =>
        cases node
        all_goals try exact (WP.spec_ok _).mpr ⟨keep.mono (by omega), trivial⟩
        case Sym label =>
          have hCode : initial.arena.nodes.val[handle.val]? = some (.Sym label) := by
            rw [← hRead.nodes]
            exact hNode.symm
          have hGet : vertices.val[cursor.val]? = some handle := by
            rw [hHandle]
            exact List.getElem?_eq_getElem hIdx
          have hGround := hv.at_index cursor.val handle terms[cursor.val] hGet (List.getElem?_eq_getElem hTermIdx)
          have hTerm : terms[cursor.val] = atomTerm nm label := hGround.unique (.sym hCode)
          have hLen : labels.val.length = cursor.val := by
            have h := congrArg List.length hPrefix
            simpa only [List.length_map, List.length_take, Nat.min_eq_left hTermIdx.le] using h
          step with Vec.push_spec labels label (by scalar_tac) as ⟨extended, he⟩
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨nextIndex, hn⟩
          refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
          · simpa only [hn] using keep
          · rw [he, hn, List.take_succ_eq_append_getElem hTermIdx, List.map_append, List.map_singleton, hPrefix, hTerm]
    · rename_i hStop
      have hEnd : vertices.val.length ≤ cursor.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hRead.mono hAt,
        by simpa only [OnSuccess, List.take_of_length_le (hv.length.symm ▸ hEnd)] using hPrefix⟩
  · exact ⟨Nat.zero_le _, ⟨hi, rfl, rfl, rfl, by simp⟩, by simp [Vec.new]⟩

private theorem find_label_spec (labels : Slice U32) (label : U32) :
    revision_source.find_label labels label ⦃ result =>
      OnSuccess (fun i => labels.val[i.val]? = some label) result ⦄ := by
  unfold revision_source.find_label revision_source.find_label_loop
  apply loop.spec_decr_nat (fun (i : Usize) => labels.val.length - i.val)
    (fun i => i.val ≤ labels.val.length)
  · intro current hCurrent
    unfold revision_source.find_label_loop.body
    dsimp only
    split
    · rename_i hBound
      have hi : current.val < labels.val.length := by scalar_tac
      step with Slice.index_usize_spec labels current hi as ⟨found, hFound⟩
      split
      · rename_i hEq
        refine (WP.spec_ok _).mpr ?_
        change labels.val[current.val]? = some label
        rw [List.getElem?_eq_getElem hi, ← hFound, hEq]
      · step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
    · exact (WP.spec_ok _).mpr trivial
  · exact Nat.zero_le _

private theorem seed_targets_spec (seeds : Slice Fact) (left : Usize) :
    revision_source.seed_targets seeds left ⦃ result =>
      OnSuccess (fun out => seeds.val = out.val.map (fun y => (left, y))) result ⦄ := by
  unfold revision_source.seed_targets revision_source.seed_targets_loop
  apply loop.spec_decr_nat (fun (st : Vec Usize × Usize) => seeds.val.length - st.2.val)
    (fun st => st.2.val ≤ seeds.val.length ∧ st.1.val.map (fun y => (left, y)) = seeds.val.take st.2.val)
  · rintro ⟨out, cursor⟩ ⟨hBound, hPrefix⟩
    unfold revision_source.seed_targets_loop.body
    dsimp only at hBound hPrefix ⊢
    split
    · rename_i hNative
      have hi : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hi as ⟨row, hPair⟩
      obtain ⟨l, r⟩ := row
      change WP.spec (if (l != left) = true then ok (done none) else do
        let extended ← Vec.push out r
        let next ← cursor + 1#usize
        ok (cont (extended, next))) _
      split
      · exact (WP.spec_ok _).mpr trivial
      · rename_i hGood
        have hLeft : l = left := by scalar_tac
        have hLen : out.val.length = cursor.val := by
          have h := congrArg List.length hPrefix
          simpa only [List.length_map, List.length_take, Nat.min_eq_left hBound] using h
        step with Vec.push_spec out r (by scalar_tac) as ⟨next, he⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨nextIndex, hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [he, hn, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, hPrefix, ← hPair, hLeft]
    · rename_i hStop
      have hEnd : seeds.val.length ≤ cursor.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [OnSuccess, List.take_of_length_le hEnd] using hPrefix.symm)
  · exact ⟨Nat.zero_le _, by simp [Vec.new]⟩

private theorem layout_spec (previous current : Slice U32) :
    revision_source.same_layout previous current ⦃ accepted => accepted = true ↔ previous.val = current.val ⦄ := by
  unfold revision_source.same_layout
  dsimp only
  split
  · rename_i hDifferent
    rw [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    intro he
    have hLen := congrArg List.length he
    scalar_tac
  · rename_i hSame
    have hLen : previous.val.length = current.val.length := by scalar_tac
    unfold revision_source.same_layout_loop
    apply loop.spec_decr_nat (fun (i : Usize) => previous.val.length - i.val)
      (fun i => i.val ≤ previous.val.length ∧ previous.val.take i.val = current.val.take i.val)
    · rintro cursor ⟨hBound, hPrefix⟩
      unfold revision_source.same_layout_loop.body
      dsimp only
      split
      · rename_i hNative
        have hp : cursor.val < previous.val.length := by scalar_tac
        have hc : cursor.val < current.val.length := hLen ▸ hp
        step with Slice.index_usize_spec previous cursor hp as ⟨old, hOld⟩
        step with Slice.index_usize_spec current cursor hc as ⟨new, hNew⟩
        split
        · rename_i hDiff
          rw [WP.spec_ok]
          refine ⟨by simp, ?_⟩
          intro he
          have hElem := congrArg (fun l : List U32 => l[cursor.val]?) he
          rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hc, ← hOld, ← hNew] at hElem
          simp [Option.some.inj hElem] at hDiff
        · rename_i hNoDiff
          have hEq : old = new := by scalar_tac
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hn, List.take_succ_eq_append_getElem hp, List.take_succ_eq_append_getElem hc,
            hPrefix, ← hOld, ← hNew, hEq]
      · rename_i hStop
        have he : previous.val.length ≤ cursor.val := by scalar_tac
        refine (WP.spec_ok _).mpr ⟨fun _ => ?_, fun _ => rfl⟩
        simpa only [List.take_of_length_le he, List.take_of_length_le (hLen ▸ he)] using hPrefix
    · exact ⟨Nat.zero_le _, rfl⟩

private theorem report_pairs_spec (left : Usize) (right : Slice Usize) :
    revision_source.report_pairs left right ⦃ facts => facts.val = right.val.map (fun y => (left, y)) ⦄ := by
  unfold revision_source.report_pairs revision_source.report_pairs_loop
  apply loop.spec_decr_nat (fun (st : Vec Fact × Usize) => right.val.length - st.2.val)
    (fun st => st.2.val ≤ right.val.length ∧ st.1.val = (right.val.take st.2.val).map (fun y => (left, y)))
  · rintro ⟨facts, cursor⟩ ⟨hBound, hPrefix⟩
    unfold revision_source.report_pairs_loop.body
    dsimp only at hBound hPrefix ⊢
    split
    · rename_i hNative
      have hi : cursor.val < right.val.length := by scalar_tac
      have hLen : facts.val.length = cursor.val := by
        simp only [hPrefix, List.length_map, List.length_take, Nat.min_eq_left hBound]
      step with Slice.index_usize_spec right cursor hi as ⟨y, hY⟩
      step with Vec.push_spec facts (left, y) (by scalar_tac) as ⟨out, ho⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho, hn, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, hPrefix, hY]
    · rename_i hStop
      have hEnd : right.val.length ≤ cursor.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [List.take_of_length_le hEnd] using hPrefix)
  · exact ⟨Nat.zero_le _, by simp [Vec.new]⟩

private def ReadAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial : eval.Unfolding) (query : eval.Expr) (anchor : U32) : revision_source.Read → Prop
  | .Ready input => InputAt nm names P q input ∧ KeepsSource initial query input.source ∧
    input.labels.val[input.left.val]? = some anchor
  | .Declined source _ => SourceAt nm names P q source ∧ KeepsSource initial query source
  | .Invalid next => Validation.structural P q = false ∧ UnfoldingAt nm names P next ∧
    KeepsSource initial query ⟨next, query⟩

private theorem read_graph_spec (source : revision_source.Source) (P : Program) (q : Rel)
    (graph : parallel_source.Graph) (anchor : U32) (limits : revision_closure.Limits)
    (hs : SourceAt nm names P q source) (hg : GraphAt nm source.unfolding.arena P q graph)
    (hr : Room source.unfolding.arena limits.vertices.val) :
    revision_source.read_graph source graph anchor limits ⦃
      ReadAt nm names P q source.unfolding source.query anchor ⦄ := by
  obtain ⟨decl, seed, edge, hq, hBody, terms, hGraph⟩ := hg
  unfold revision_source.read_graph
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨hs, rfl, rfl, rfl⟩
  · rename_i hFits
    split
    · exact (WP.spec_ok _).mpr ⟨hs, rfl, rfl, rfl⟩
    · have hv : VerticesAt nm source.unfolding.arena.nodes.val graph.vertices.deref.val terms := by
        simpa only [Vec.deref, Slice.from_val] using hGraph.vertices
      have hBound : graph.vertices.deref.val.length ≤ limits.vertices.val := by
        rw [RevisionClosure.deref_values]
        scalar_tac
      step with read_labels_spec source.unfolding graph.vertices.deref P terms hs.unfolding hv
        (hr.mono hBound) as ⟨output, next, hRead, hLabels⟩
      let kept : revision_source.Source := { source with unfolding := next }
      have hKeep : KeepsSource source.unfolding source.query kept := ⟨hRead.definitions, hRead.memo, rfl⟩
      have hSource : SourceAt nm names P q kept :=
        ⟨hRead.unfolding, hs.query.extends (Extends.of_eq hRead.nodes), hs.checked⟩
      cases output with
      | none => exact (WP.spec_ok _).mpr ⟨hSource, hKeep⟩
      | some labels =>
        step with find_label_spec labels.deref anchor as ⟨found, hFound⟩
        cases found with
        | none => exact (WP.spec_ok _).mpr ⟨hSource, hKeep⟩
        | some left =>
          step with seed_targets_spec graph.seeds.deref left as ⟨seeds, hSeeds⟩
          cases seeds with
          | none => exact (WP.spec_ok _).mpr ⟨hSource, hKeep⟩
          | some targets =>
            have hAnchor : labels.val[left.val]? = some anchor := by simpa only [OnSuccess, Vec.deref, Slice.from_val] using hFound
            have hLeft := (List.getElem?_eq_some_iff.mp hAnchor).1
            have hGraph' : GroundGraphAt nm next.arena P seed edge graph (labels.val.map (atomTerm nm)) := by
              rw [show labels.val.map (atomTerm nm) = terms from hLabels]
              exact { hGraph with vertices := hRead.nodes.symm ▸ hGraph.vertices }
            refine (WP.spec_ok _).mpr ⟨⟨hSource, hLeft, decl, seed, edge, graph.seeds, hq, hBody, ?_, ?_⟩, hKeep, hAnchor⟩
            · cases graph
              exact hGraph'
            · simpa only [OnSuccess, Vec.deref, Slice.from_val] using hSeeds

private theorem recognize_unfolding_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (hi : UnfoldingAt nm names P initial)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (closeBudget initial.arena P q)) :
    initial.recognize_parallel query ⦃ result next =>
      ArenaRead nm names P initial next (closeBudget initial.arena P q) ∧
      OnSuccess (GraphAt nm next.arena P q) result ⦄ := by
  unfold eval.Unfolding.recognize_parallel
  step with ParallelSource.recognize_spec hnm initial.arena initial.definitions.deref P q query
    hi.arena hi.definitions hq hr as ⟨result, out, hInv, hNodes, hTicks, hGraph⟩
  have he := Extends.of_eq hNodes
  refine ⟨⟨⟨hInv, hi.definitions.extends he, hi.memo.extends he⟩, hNodes, rfl, rfl, hTicks⟩, ?_⟩
  cases result <;> exact hGraph

def readBudget (initial : eval.Unfolding) (P : Program) (q : Rel) (limits : revision_closure.Limits) : Nat :=
  SourceValidation.checkBudget P q + closeBudget initial.arena P q + limits.vertices.val

private theorem read_source_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (anchor : U32) (limits : revision_closure.Limits)
    (hi : UnfoldingAt nm names P initial)
    (hd : SourceValidation.DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (readBudget initial P q limits)) :
    revision_source.read_source initial query anchor limits ⦃ ReadAt nm names P q initial query anchor ⦄ := by
  unfold revision_source.read_source
  unfold readBudget at hr
  step with unfolding_validate_source_spec hnm initial P q query hi hd hq (hr.mono (by omega))
    as ⟨valid, accepted, hAccepted, hValid⟩
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    have hBad : Validation.structural P q = false := by
      cases he : Validation.structural P q <;> simp_all
    exact ⟨hBad, hAccepted.unfolding, hAccepted.definitions, hAccepted.memo, rfl⟩
  | true =>
    simp only [↓reduceIte]
    have hChecked := hValid.mp rfl
    have he : closeBudget accepted.arena P q = closeBudget initial.arena P q := by simp [closeBudget, hAccepted.nodes]
    have hr' : Room accepted.arena (closeBudget accepted.arena P q + limits.vertices.val) := by
      have ht := hAccepted.ticks
      rw [he]
      unfold Room at hr ⊢
      omega
    step with recognize_unfolding_spec hnm accepted P q query hAccepted.unfolding hAccepted.query
      (hr'.mono (Nat.le_add_right _ _)) as ⟨found, current, hRead, hGraph⟩
    let source : revision_source.Source := ⟨current, query⟩
    have hSource : SourceAt nm names P q source :=
      ⟨hRead.unfolding, hAccepted.query.extends (Extends.of_eq hRead.nodes), hChecked⟩
    have hKeep : KeepsSource initial query source :=
      ⟨hRead.definitions.trans hAccepted.definitions, hRead.memo.trans hAccepted.memo, rfl⟩
    cases found with
    | none => exact (WP.spec_ok _).mpr ⟨hSource, hKeep⟩
    | some graph =>
      have hr'' : Room current.arena limits.vertices.val := by
        have ht := hRead.ticks
        unfold Room at hr' ⊢
        omega
      refine WP.spec_mono (read_graph_spec source P q graph anchor limits hSource hGraph hr'') ?_
      intro result hh
      cases result with
      | Ready input =>
        obtain ⟨hi, hk, ha⟩ := hh
        exact ⟨hi, ⟨hk.definitions.trans hKeep.definitions, hk.memo.trans hKeep.memo, hk.query⟩, ha⟩
      | Declined fallback _ =>
        obtain ⟨hf, hk⟩ := hh
        exact ⟨hf, hk.definitions.trans hKeep.definitions, hk.memo.trans hKeep.memo, hk.query⟩
      | Invalid _ => exact (Bool.noConfusion (hh.1.symm.trans hChecked))

/-- A completed revision has the exact checked source and anchored carrier.
Declined valid source retains the ordinary search fallback. -/
def OutcomeAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial : eval.Unfolding) (query : eval.Expr) (anchor : U32) : revision_source.Outcome → Prop
  | .Complete ready _ => ReadyAt nm names P q ready ∧ KeepsSource initial query ready.source ∧
    ready.labels.val[ready.left.val]? = some anchor
  | .Declined source _ => SourceAt nm names P q source ∧ KeepsSource initial query source
  | .Invalid next => Validation.structural P q = false ∧ UnfoldingAt nm names P next ∧
    KeepsSource initial query ⟨next, query⟩

private theorem decline_spec {P : Program} {q : Rel} {initial : eval.Unfolding} {query : eval.Expr}
    {anchor : U32} (source : revision_source.Source) (error : revision_closure.Error)
    (hs : SourceAt nm names P q source) (hk : KeepsSource initial query source) :
    revision_source.decline source error ⦃ OutcomeAt nm names P q initial query anchor ⦄ := by
  cases error <;> exact (WP.spec_ok _).mpr ⟨hs, hk⟩

/-- Initial preparation closes only the supported atomic unary recursion. -/
theorem start_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (anchor : U32) (limits : revision_closure.Limits)
    (hi : UnfoldingAt nm names P initial)
    (hd : SourceValidation.DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (readBudget initial P q limits)) :
    revision_source.SourceRevision.start initial query anchor limits ⦃ OutcomeAt nm names P q initial query anchor ⦄ := by
  unfold revision_source.SourceRevision.start
  step with read_source_spec hnm initial P q query anchor limits hi hd hq hr as ⟨read, hRead⟩
  cases read with
  | Invalid next => exact (WP.spec_ok _).mpr hRead
  | Declined source reason => exact (WP.spec_ok _).mpr hRead
  | Ready input =>
    obtain ⟨hInput, hKeep, hAnchor⟩ := hRead
    step with RevisionClosure.prepare_spec input.labels.len input.seeds.deref input.edges.deref limits
      as ⟨prepared, hPrepared⟩
    cases prepared with
    | Err err => exact decline_spec input.source err hInput.source hKeep
    | Ok state =>
      have hState : PreparedAt input.labels.val.length state (inputSnapshot input) := by
        have hs := hPrepared.2.2
        change PreparedAt input.labels.len.val state (inputSnapshot input) at hs
        rw [Vec.len_val] at hs
        exact hs
      exact (WP.spec_ok _).mpr ⟨⟨input, hInput, rfl, hState⟩, hKeep, hAnchor⟩

/-- A repaired revision uses precisely the prior indexed atomic layout.
The returned backend report describes its affected-region repair. -/
def Compatible (previous : revision_source.SourceRevision) : revision_source.Outcome → Prop
  | .Complete next report => next.labels.val = previous.labels.val ∧ next.left = previous.left ∧ report.isSome
  | _ => True

theorem revise_spec (hnm : Function.Injective nm) (previous : revision_source.SourceRevision)
    {oldNames : Nat → Name} {oldProgram : Program} {oldQuery : Rel}
    (hPrevious : ReadyAt nm oldNames oldProgram oldQuery previous)
    (initial : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr) (anchor : U32)
    (limits : revision_closure.Limits) (hi : UnfoldingAt nm names P initial)
    (hd : SourceValidation.DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hr : Room initial.arena (readBudget initial P q limits)) :
    previous.revise initial query anchor limits ⦃ outcome =>
      OutcomeAt nm names P q initial query anchor outcome ∧ Compatible previous outcome ⦄ := by
  obtain ⟨oldInput, _, hPrevious, oldPrepared⟩ := hPrevious
  unfold revision_source.SourceRevision.revise
  step with read_source_spec hnm initial P q query anchor limits hi hd hq hr as ⟨read, hRead⟩
  cases read with
  | Invalid next => exact (WP.spec_ok _).mpr ⟨hRead, trivial⟩
  | Declined source reason => exact (WP.spec_ok _).mpr ⟨hRead, trivial⟩
  | Ready input =>
    obtain ⟨hInput, hKeep, hAnchor⟩ := hRead
    dsimp only
    split
    · exact (WP.spec_ok _).mpr ⟨⟨hInput.source, hKeep⟩, trivial⟩
    · rename_i hLeft
      have hLeftEq : input.left = previous.left := by
        by_contra hDifferent
        exact hLeft (by simp [ne_comm.mp hDifferent])
      step with layout_spec previous.labels.deref input.labels.deref as ⟨same, hSame⟩
      split
      · rename_i hYes
        have hLayout : input.labels.val = previous.labels.val := by
          simpa only [Vec.deref, Slice.from_val] using (hSame.mp hYes).symm
        have hOldLayout : previous.labels.val = oldInput.labels.val := congrArg (·.labels.val) hPrevious
        have hWidth : oldInput.labels.val.length = input.labels.val.length := by rw [hLayout, hOldLayout]
        let old := inputSnapshot oldInput
        let current := inputSnapshot input
        let scope := carrier old current
        let edit := concreteEdit old current
        have hEdit : encodeSnapshot input.seeds.deref input.edges.deref = old.apply edit :=
          (apply_concreteEdit old current).symm
        have hFit : Optimized.RevisionClosure.Fits scope (old.apply edit) := by
          rw [← hEdit]
          exact carrier_right old current
        step with RevisionClosure.repair_spec input.labels.val.length previous.state input.seeds.deref input.edges.deref
          limits scope old edit (hWidth ▸ oldPrepared) hEdit (carrier_left old current) hFit as ⟨out, hOut⟩
        cases out with
        | Err err => cases err <;> exact (WP.spec_ok _).mpr ⟨⟨hInput.source, hKeep⟩, trivial⟩
        | Ok update =>
          have hState := hOut.2.2.1
          rw [← hEdit] at hState
          exact (WP.spec_ok _).mpr ⟨⟨⟨input, hInput, rfl, hState⟩, hKeep, hAnchor⟩, hLayout, hLeftEq, rfl⟩
      · exact (WP.spec_ok _).mpr ⟨⟨hInput.source, hKeep⟩, trivial⟩

/-- A valid declined revision resumes the ordinary search on the same
query, definitions, and retained arena. -/
theorem resume_spec (hnames : Function.Injective names) (P : Program) (q : Rel)
    (source : revision_source.Source) (hSource : SourceAt nm names P q source) :
    source.resume ⦃ state => SearchAt nm names P q state ∧ state.unfolding = source.unfolding ∧
      state.query = source.query ∧ state.depth.val = 0 ⦄ := by
  exact search_new_spec hnames source.unfolding P q source.query hSource.unfolding hSource.query

private theorem known_spec (state : revision_closure.Prepared) :
    revision_closure.Prepared.impl.known state ⦃ right => right = state.known.facts.deref ⦄ := by
  exact (WP.spec_ok _).mpr rfl

/-- The native atomic report denotes all source pairs of this revision. -/
theorem report_spec (P : Program) (q : Rel) (ready : revision_source.SourceRevision)
    (hReady : ReadyAt nm names P q ready) :
    ready.report ⦃ report => renderedPairs nm report.labels.val report.left report.right.val = P.pairs q ⦄ := by
  obtain ⟨input, hInput, hPack, hState⟩ := hReady
  unfold revision_source.SourceRevision.report
  step with known_spec ready.state as ⟨right, hRight⟩
  rw [hRight]
  have hExact := decoded_exact P q input hInput ready.state hState
  rw [hPack]
  simpa only [packed, Vec.deref, Slice.from_val] using hExact

private theorem render_arena_spec (initial : store.Store) (P : Program)
    (facts : Slice Fact) (vertices : Slice store.TermId) (terms : List GTerm)
    (hi : Inv initial) (hv : VerticesAt nm initial.nodes.val vertices.val terms)
    (hw : ∀ p ∈ facts.val, Within vertices.val.length p) (hr : Room initial 1) :
    parallel_source.render initial facts vertices ⦃ answers next =>
      Inv next ∧ Extends initial next ∧ rustAnswerPairs nm next P.sorts.interp answers =
        {p | p ∈ facts.val.map (decodeFact (decode terms))} ⦄ := by
  unfold parallel_source.render
  step with alloc_spec initial .Nil hi trivial hr as ⟨nil, arena, hInv, _, _, more, hNodes, hNil⟩
  have hv' : VerticesAt nm arena.nodes.val vertices.val terms := by
    rw [hNodes]
    exact hv.append_nodes more
  step with FinitePlan.make_answers_pairs arena vertices facts nil terms P.sorts.interp hv' hNil hw as ⟨answers, hAnswers⟩
  exact ⟨hInv, ⟨more, hNodes⟩, hAnswers⟩

private theorem render_spec (initial : eval.Unfolding) (P : Program)
    (facts : Slice Fact) (vertices : Slice store.TermId) (terms : List GTerm)
    (hi : UnfoldingAt nm names P initial) (hv : VerticesAt nm initial.arena.nodes.val vertices.val terms)
    (hw : ∀ p ∈ facts.val, Within vertices.val.length p) (hr : Room initial.arena 1) :
    initial.render_parallel facts vertices ⦃ answers next =>
      UnfoldingAt nm names P next ∧ next.definitions = initial.definitions ∧ next.memo = initial.memo ∧
        Extends initial.arena next.arena ∧ rustAnswerPairs nm next.arena P.sorts.interp answers =
          {p | p ∈ facts.val.map (decodeFact (decode terms))} ⦄ := by
  unfold eval.Unfolding.render_parallel
  step with render_arena_spec initial.arena P facts vertices terms hi.arena hv hw hr
    as ⟨answers, arena, hI, he, hAnswers⟩
  exact ⟨⟨hI, hi.definitions.extends he, hi.memo.extends he⟩, he, hAnswers⟩

/-- Ordinary spans are rendered in the immutable source revision that
justified them, with the same meaning as that revision's whole query. -/
theorem finish_spec (P : Program) (q : Rel) (ready : revision_source.SourceRevision)
    (hReady : ReadyAt nm names P q ready) (hr : Room ready.source.unfolding.arena 1) :
    ready.finish ⦃ answers source => SourceAt nm names P q source ∧
      KeepsSource ready.source.unfolding ready.source.query source ∧
      rustAnswerPairs nm source.unfolding.arena P.sorts.interp answers = P.pairs q ⦄ := by
  obtain ⟨input, hInput, hPack, hState⟩ := hReady
  obtain ⟨decl, seed, edge, seeds, hq, hBody, hGraph, hFiber⟩ := hInput.graph
  have hv : VerticesAt nm ready.source.unfolding.arena.nodes.val ready.vertices.deref.val (input.labels.val.map (atomTerm nm)) := by
    rw [hPack]
    simpa only [packed, Vec.deref, Slice.from_val] using hGraph.vertices
  have hSource : SourceAt nm names P q ready.source := by rw [hPack]; exact hInput.source
  have hWidth : ready.vertices.deref.val.length = input.labels.val.length := by
    simpa only [List.length_map] using hv.length
  unfold revision_source.SourceRevision.finish
  step with known_spec ready.state as ⟨right, hRight⟩
  step with report_pairs_spec ready.left right as ⟨pairs, hPairs⟩
  have hWithin (p : Fact) (hp : p ∈ pairs.deref.val) : Within ready.vertices.deref.val.length p := by
    have hp' : p ∈ pairs.val := by simpa only [Vec.deref, Slice.from_val] using hp
    rw [hPairs] at hp'
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hp'
    refine ⟨?_, ?_⟩
    · rw [hWidth, hPack]
      exact hInput.left
    · rw [hWidth]
      exact hState.queue.within _ (by simpa only [hRight, Vec.deref, Slice.from_val] using hk)
  step with render_spec ready.source.unfolding P pairs.deref ready.vertices.deref (input.labels.val.map (atomTerm nm))
    hSource.unfolding hv hWithin hr as ⟨answers, next, hNext, hDefs, hMemo, hExt, hAnswers⟩
  refine ⟨⟨hNext, hSource.query.extends hExt, hSource.checked⟩, ⟨hDefs, hMemo, rfl⟩, ?_⟩
  have hExact := decoded_exact P q input hInput ready.state hState
  rw [hAnswers]
  have hLeft : ready.left = input.left := congrArg (·.left) hPack
  simpa only [renderedPairs, Vec.deref, Slice.from_val, hPairs, hRight, List.map_map, Function.comp_def, hLeft] using hExact

end RwLogVerified.RevisionSource
