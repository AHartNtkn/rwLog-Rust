import RwLogVerified.FinitePlan
import RwLogVerified.PrefixJoinNative

/-!
# Source reading for the finite indexed triangle

A supported triangle shares a checked ground carrier. The middle index
selects compatible positional witnesses before the closing relation tests
the two projected endpoints.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.PrefixTriangle

open RwLogVerified.FiniteClosure (Fact Within decodeFact TriangleProjected RowsAt rowAt)
open RwLogVerified.FinitePlan (VerticesAt FactsAt decode decode_injective facts_decode
  readFactsBudget readFactsSlots readFactsSlots_le_budget read_facts_spec
  make_answers_pairs triangleBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure GroundAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program)
    (a b c : Rel) (input : prefix_triangle.GroundInput) (terms : List GTerm) : Prop where
  vertices : VerticesAt nm arena.nodes.val input.vertices.val terms
  leftWithin : ∀ p ∈ input.left.val, Within input.vertices.val.length p
  middleWithin : ∀ p ∈ input.middle.val, Within input.vertices.val.length p
  closingWithin : ∀ p ∈ input.closing.val, Within input.vertices.val.length p
  left : P.pairs a = {p | p ∈ input.left.val.map (decodeFact (decode terms))}
  middle : P.pairs b = {p | p ∈ input.middle.val.map (decodeFact (decode terms))}
  closing : P.pairs c = {p | p ∈ input.closing.val.map (decodeFact (decode terms))}

def readBudget (nodes : Nat) (a b c : Rel) : Nat :=
  1 + readFactsBudget nodes a + readFactsBudget nodes b + readFactsBudget nodes c

private theorem facts_within {terms : List GTerm} {facts : List Fact}
    {pairs : List RwLog.Optimized.Closure.GroundPair} (h : FactsAt terms facts pairs) :
    ∀ p ∈ facts, Within terms.length p := by
  induction h with
  | nil => simp
  | @cons f p _ _ hf _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨(List.getElem?_eq_some_iff.mp hf.1).1, (List.getElem?_eq_some_iff.mp hf.2).1⟩
    · exact ih _ hq

private theorem read_side (s : store.Store) (vertices : Vec store.TermId)
    (expr : eval.Expr) {r : Rel} {terms : List GTerm}
    (hnm : Function.Injective nm) (hi : Inv s) (he : ExprAt nm names s expr r)
    (hm : FinitePlan.GroundMemo nm s) (hv : VerticesAt nm s.nodes.val vertices.val terms)
    (hr : Room s (readFactsBudget s.nodes.val.length r)) :
    finite_plan.read_facts s vertices (Vec.new Fact) expr ⦃ b out vs fs =>
      ∃ next pairs, FinitePlan.ReadFactsPost nm s out vertices.val vs.val [] fs.val terms next [] pairs r b ⦄ := by
  have hslots : (Vec.new Fact).val.length + readFactsSlots r ≤ Usize.max := by
    have hle := readFactsSlots_le_budget s.nodes.val.length r
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  exact read_facts_spec s vertices (Vec.new Fact) expr hnm hi he hm hv FactsAt.nil hr hslots

/-- The extracted source reader freezes one injective ground carrier and
records exactly the three relations in the recognized triangle. -/
theorem read_ground_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (a b c : Rel) (ea eb ec : eval.Expr) (hi : Inv arena)
    (ha : ExprAt nm names arena ea a) (hb : ExprAt nm names arena eb b)
    (hc : ExprAt nm names arena ec c)
    (hr : Room arena (readBudget arena.nodes.val.length a b c)) :
    prefix_triangle.read_ground arena ea eb ec ⦃ data out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + readBudget arena.nodes.val.length a b c ∧
        match data with
        | none => True
        | some input => ∃ terms, GroundAt nm out P a b c input terms ⦄ := by
  unfold prefix_triangle.read_ground
  unfold readBudget at hr ⊢
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hi1, hclear, _⟩
  have hroomA : Room a1 (readFactsBudget a1.nodes.val.length a) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  step with read_side a1 (Vec.new store.TermId) ea hnm hi1
    (ha.extends (Extends.of_eq hn1)) (FinitePlan.groundMemo_empty hclear) VerticesAt.empty hroomA
    as ⟨okA, a2, vA, ab, termsA, pairsA, hA⟩
  have hn2 := hA.nodes.trans hn1
  have ht2 := hA.cost
  rw [hn1] at ht2
  cases okA with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hA.inv, hn2, by omega, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hroomB : Room a2 (readFactsBudget a2.nodes.val.length b) := by
      rw [hn2]
      unfold Room at hr ⊢
      omega
    step with read_side a2 vA eb hnm hA.inv (hb.extends (Extends.of_eq hn2))
      hA.memo hA.vertices hroomB as ⟨okB, a3, vB, bc, termsB, pairsB, hB⟩
    have hn3 := hB.nodes.trans hn2
    have ht3 := hB.cost
    rw [hn2] at ht3
    cases okB with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hB.inv, hn3, by omega, trivial⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hroomC : Room a3 (readFactsBudget a3.nodes.val.length c) := by
        rw [hn3]
        unfold Room at hr ⊢
        omega
      step with read_side a3 vB ec hnm hB.inv (hc.extends (Extends.of_eq hn3))
        hB.memo hB.vertices hroomC as ⟨okC, a4, vertices, ac, terms, pairsC, hC⟩
      have hn4 := hC.nodes.trans hn3
      have ht4 := hC.cost
      rw [hn3] at ht4
      cases okC with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hC.inv, hn4, by omega, trivial⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
        obtain ⟨_, hdenA⟩ := hA.supported rfl
        obtain ⟨_, hdenB⟩ := hB.supported rfl
        obtain ⟨_, hdenC⟩ := hC.supported rfl
        obtain ⟨suffixB, hgrowB⟩ := hB.vertex_ext
        obtain ⟨suffixC, hgrowC⟩ := hC.vertex_ext
        have hfactsA : FactsAt terms ab.val pairsA := by
          rw [hgrowC, hgrowB]
          exact (hA.factsAt.grow suffixB).grow suffixC
        have hfactsB : FactsAt terms bc.val pairsB := by
          rw [hgrowC]
          exact hB.factsAt.grow suffixC
        have hfactsC : FactsAt terms ac.val pairsC := hC.factsAt
        refine ⟨hC.inv, hn4, by omega, terms, hC.vertices, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change ∀ p ∈ ab.val, Within vertices.val.length p
          rw [hC.vertices.length]
          exact facts_within hfactsA
        · change ∀ p ∈ bc.val, Within vertices.val.length p
          rw [hC.vertices.length]
          exact facts_within hfactsB
        · change ∀ p ∈ ac.val, Within vertices.val.length p
          rw [hC.vertices.length]
          exact facts_within hfactsC
        · change P.pairs a = {p | p ∈ ab.val.map (decodeFact (decode terms))}
          rw [facts_decode hfactsA, hdenA P]
        · change P.pairs b = {p | p ∈ bc.val.map (decodeFact (decode terms))}
          rw [facts_decode hfactsB, hdenB P]
        · change P.pairs c = {p | p ∈ ac.val.map (decodeFact (decode terms))}
          rw [facts_decode hfactsC, hdenC P]

def positionPairs (rows : List (Vec Usize)) (ab : List Fact) : List Fact :=
  ab.flatMap fun pair => (rowAt rows pair.2.val).map fun z => (pair.1, z)

theorem projected_membership (vertices : Nat) (bc ab ac : List Fact)
    (rows : List (Vec Usize)) (hrows : RowsAt vertices bc rows) (p : Fact) :
    p ∈ positionPairs rows ab ∧ p ∈ ac ↔ TriangleProjected ab bc ac p := by
  simp only [positionPairs, List.mem_flatMap, List.mem_map, TriangleProjected]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy, z, hz, rfl⟩, hac⟩
    exact ⟨y, hxy, (hrows.lookup y z).mp hz, hac⟩
  · rintro ⟨y, hxy, hyz, hac⟩
    exact ⟨⟨(p.1, y), hxy, p.2, (hrows.lookup y p.2).mpr hyz, rfl⟩, hac⟩

theorem decoded_projected {arena : store.Store} {P : Program} {a b c : Rel}
    {input : prefix_triangle.GroundInput} {terms : List GTerm}
    (hg : GroundAt nm arena P a b c input terms) (facts : List Fact)
    (hf : ∀ p, p ∈ facts ↔ TriangleProjected input.left.val input.middle.val input.closing.val p) :
    {p | p ∈ facts.map (decodeFact (decode terms))} = P.pairs (.and (.seq a b) c) := by
  have hinj := decode_injective hg.vertices
  change {p | p ∈ facts.map (decodeFact (decode terms))} = (P.pairs a).comp (P.pairs b) ∩ P.pairs c
  rw [hg.left, hg.middle, hg.closing]
  ext p
  simp only [Set.mem_ofPred_eq, List.mem_map, hf]
  simpa only [List.mem_map] using
    (FiniteClosure.map_triangle_iff _ hinj hg.leftWithin hg.middleWithin hg.closingWithin p)


open RwLogVerified.PrefixJoinNative (childrenAt rowFrom positions)
open RwLogVerified.FiniteClosure (rowAt_get)

def visitedPositions (nodes : List prefix_join.Node) (front : List Usize) : List Nat :=
  front.flatMap fun id => childrenAt nodes id.val

private theorem visited_append_nodes (nodes extra : List prefix_join.Node) (front : List Usize)
    (hfront : ∀ id ∈ front, id.val < nodes.length) :
    visitedPositions (nodes ++ extra) front = visitedPositions nodes front := by
  unfold visitedPositions childrenAt
  apply List.flatMap_congr
  intro id hid
  rw [List.getElem?_append_left (hfront id hid)]

private theorem positionPairs_append (rows : List (Vec Usize)) (left right : List Fact) :
    positionPairs rows (left ++ right) = positionPairs rows left ++ positionPairs rows right := by
  simp [positionPairs, List.flatMap_append]

private theorem positionPairs_singleton (rows : List (Vec Usize)) (left : Fact) :
    positionPairs rows [left] = (rowAt rows left.2.val).map fun target => (left.1, target) := by
  simp [positionPairs]

private structure LayoutAt (left : List Fact) (adjacency : List (Vec Usize)) (cap : Nat)
    (nodes : List prefix_join.Node) (front : List Usize) (next index : Nat) : Prop where
  input : index ≤ left.length
  cap : next ≤ cap
  headerLength : nodes.length = index + 1
  frontLength : front.length = index
  frontBound : ∀ id ∈ front, id.val < nodes.length
  total : next = left.length + 1 + (positionPairs adjacency (left.take index)).length
  positions : visitedPositions nodes front =
    List.range' (left.length + 1) (positionPairs adjacency (left.take index)).length

private theorem layout_push {left : List Fact} {adjacency : List (Vec Usize)} {cap : Nat}
    {nodes : List prefix_join.Node} {front : List Usize} {next index : Nat}
    (h : LayoutAt left adjacency cap nodes front next index)
    (hi : index < left.length) (parent : Usize) (hparent : parent.val = index + 1)
    (first stop : Usize) (hfirst : first.val = next)
    (hstop : stop.val = next + (rowAt adjacency left[index].2.val).length) (hcap : stop.val ≤ cap) :
    LayoutAt left adjacency cap (nodes ++ [⟨0#usize, first, stop, false⟩])
      (front ++ [parent]) stop.val (index + 1) := by
  have htake := List.take_succ_eq_append_getElem hi
  have hgrow : (positionPairs adjacency (left.take (index + 1))).length =
      (positionPairs adjacency (left.take index)).length + (rowAt adjacency left[index].2.val).length := by
    rw [htake, positionPairs_append, positionPairs_singleton, List.length_append, List.length_map]
  refine ⟨by omega, hcap, by simp [h.headerLength], by simp [h.frontLength], ?_, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · simp only [List.length_append, List.length_singleton]
      have := h.frontBound j hj
      omega
    · have he := List.mem_singleton.mp hj
      subst j
      simp [h.headerLength, hparent]
  · rw [hgrow, hstop, h.total]
    omega
  · have hb : parent.val = nodes.length := hparent.trans h.headerLength.symm
    have hnew : (nodes ++ [⟨0#usize, first, stop, false⟩])[parent.val]? =
        some (⟨0#usize, first, stop, false⟩ : prefix_join.Node) := by
      rw [hb, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hh : stop.val - first.val = (rowAt adjacency left[index].2.val).length := by omega
    simp only [visitedPositions, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hprev := visited_append_nodes nodes [⟨0#usize, first, stop, false⟩] front h.frontBound
    change visitedPositions (nodes ++ [⟨0#usize, first, stop, false⟩]) front ++
      childrenAt (nodes ++ [⟨0#usize, first, stop, false⟩]) parent.val =
      List.range' (left.length + 1) (positionPairs adjacency (left.take (index + 1))).length
    rw [hprev, h.positions, childrenAt, hnew, Option.map_some, Option.getD_some, hgrow]
    change List.range' (left.length + 1) _ ++ List.range' first.val (stop.val - first.val) = _
    rw [hh, hfirst, h.total, List.range'_append_1]

private theorem headers_loop_spec (left : Slice Fact) (adjacency : Slice (Vec Usize)) (cap : Usize)
    (nodes : Vec prefix_join.Node) (front : Vec Usize) (next cursor : Usize)
    (hkeys : ∀ pair ∈ left.val, pair.2.val < adjacency.val.length)
    (h : LayoutAt left.val adjacency.val cap.val nodes.val front.val next.val cursor.val) :
    prefix_triangle.headers_loop left adjacency cap nodes front next cursor ⦃ result =>
      let (nodes, front, next, cursor) := result
      LayoutAt left.val adjacency.val cap.val nodes.val front.val next.val cursor.val ⦄ := by
  unfold prefix_triangle.headers_loop
  let State := Vec prefix_join.Node × Vec Usize × Usize × Usize
  apply loop.spec_decr_nat (fun (s : State) => left.val.length - s.2.2.2.val)
    (fun (s : State) => LayoutAt left.val adjacency.val cap.val s.1.val s.2.1.val s.2.2.1.val s.2.2.2.val)
  · rintro ⟨nodes, front, next, cursor⟩ layout
    unfold prefix_triangle.headers_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < left.val.length := by scalar_tac
      step with Slice.index_usize_spec left cursor hi as ⟨source, key, hp⟩
      have hk : key.val < adjacency.val.length := hkeys (source, key) (hp ▸ List.getElem_mem hi)
      step with Slice.index_usize_spec adjacency key hk as ⟨row, hr⟩
      have hcap : next.val ≤ cap.val := layout.cap
      step with Usize.sub_spec (x := cap) (y := next) hcap as ⟨remaining, hrem, _⟩
      split
      · exact (WP.spec_ok _).mpr layout
      · rename_i hfit
        have hroom : next.val + row.len.val ≤ cap.val := by scalar_tac
        have hfr := layout.frontLength
        have hnr := layout.headerLength
        have hncap := layout.total
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨parent, hparent⟩
        step with Vec.push_spec front parent (by scalar_tac) as ⟨front', hf⟩
        step with Usize.add_spec (x := next) (y := row.len) (by scalar_tac) as ⟨stop, hs⟩
        let newRow : prefix_join.Node := ⟨0#usize, next, stop, false⟩
        have hnodes : nodes.val.length < Usize.max := by
          have hcapMax : cap.val ≤ Usize.max := by scalar_tac
          change nodes.val.length = cursor.val + 1 at hnr
          change next.val = left.val.length + 1 + _ at hncap
          omega
        step with Vec.push_spec nodes newRow hnodes as ⟨nodes', hns⟩
        have heParent : parent.val = cursor.val + 1 := by scalar_tac
        have hRowLen : row.len.val = (rowAt adjacency.val left.val[cursor.val].2.val).length := by
          rw [← hp]
          simp only [Vec.len_val, rowAt_get hk, ← hr]
        have hstop : stop.val = next.val + (rowAt adjacency.val left.val[cursor.val].2.val).length := by
          rw [← hRowLen]
          scalar_tac
        refine ⟨?_, by omega⟩
        rw [hns, hf, heParent]
        exact layout_push layout hi parent heParent next stop rfl hstop (by scalar_tac)
    · exact (WP.spec_ok _).mpr layout
  · exact h

theorem headers_spec (left : Slice Fact) (adjacency : Slice (Vec Usize)) (cap : Usize)
    (hkeys : ∀ pair ∈ left.val, pair.2.val < adjacency.val.length) :
    prefix_triangle.headers left adjacency cap ⦃ result =>
      match result with
      | none => True
      | some h => LayoutAt left.val adjacency.val cap.val h.nodes.val h.front.val h.indexed.val left.val.length ⦄ := by
  unfold prefix_triangle.headers
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i henough
    have hcap : left.val.length < cap.val := by scalar_tac
    step with Usize.add_spec (x := left.len) (y := 1#usize) (by scalar_tac) as ⟨base, hb⟩
    have hbase : base.val = left.val.length + 1 := by scalar_tac
    let root : prefix_join.Node := ⟨0#usize, 1#usize, base, false⟩
    step with Vec.push_spec (Vec.new prefix_join.Node) root
      (by change 0 < Usize.max; scalar_tac) as ⟨nodes, hn⟩
    have hstart : LayoutAt left.val adjacency.val cap.val nodes.val (Vec.new Usize).val base.val 0 := by
      refine ⟨by simp, by omega, by simp [hn], by simp, by simp, ?_, ?_⟩
      · simp [positionPairs, hbase]
      · simp [visitedPositions, positionPairs]
    change WP.spec (Aeneas.Std.bind (prefix_triangle.headers_loop left adjacency cap nodes (Vec.new Usize)
      base 0#usize) _) _
    apply WP.spec_bind (headers_loop_spec left adjacency cap nodes (Vec.new Usize) base 0#usize hkeys hstart)
    rintro ⟨out, front, next, cursor⟩ hresult
    change WP.spec (if cursor = left.len then
      ok (some (⟨out, front, next⟩ : prefix_triangle.Headers)) else ok none) _
    split
    · rename_i hend
      have he : cursor.val = left.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (he ▸ hresult)
    · exact (WP.spec_ok _).mpr trivial


open RwLogVerified.FiniteClosure (slot slot_bound bit MarksAt)

def leafFlags (size : Nat) (grid : List Bool) (candidate : List Fact) : List Bool :=
  candidate.map fun pair => bit grid (slot size pair)

private def LeafAppend (size : Nat) (grid : List Bool) (head : List prefix_join.Node)
    (initial emitted : List Fact) (nodes : List prefix_join.Node) (payload : List Fact) : Prop :=
  payload = initial ++ emitted ∧
    ∃ leaves, nodes = head ++ leaves ∧ leaves.map prefix_join.Node.accept = leafFlags size grid emitted

private theorem LeafAppend.empty (size : Nat) (grid : List Bool) (nodes : List prefix_join.Node)
    (payload : List Fact) : LeafAppend size grid nodes payload [] nodes payload :=
  ⟨by simp, [], by simp, rfl⟩

private theorem LeafAppend.length {size : Nat} {grid : List Bool} {head nodes : List prefix_join.Node}
    {initial emitted payload : List Fact} (h : LeafAppend size grid head initial emitted nodes payload) :
    nodes.length = head.length + emitted.length := by
  obtain ⟨_, leaves, he, hf⟩ := h
  rw [he, List.length_append]
  have hl := congrArg List.length hf
  simpa [leafFlags] using congrArg (head.length + ·) hl

private theorem LeafAppend.push {size : Nat} {grid : List Bool} {head nodes : List prefix_join.Node}
    {initial emitted payload : List Fact} (h : LeafAppend size grid head initial emitted nodes payload)
    (pair : Fact) (leaf : prefix_join.Node) (ha : leaf.accept = bit grid (slot size pair)) :
    LeafAppend size grid head initial (emitted ++ [pair]) (nodes ++ [leaf]) (payload ++ [pair]) := by
  obtain ⟨hp, leaves, hn, hf⟩ := h
  refine ⟨by rw [hp, List.append_assoc], leaves ++ [leaf], by rw [hn, List.append_assoc], ?_⟩
  simp [hf, ha, leafFlags, List.map_append]

private theorem LeafAppend.extend {size : Nat} {grid : List Bool} {head current nodes : List prefix_join.Node}
    {initial before after curr payload : List Fact}
    (a : LeafAppend size grid head initial before current curr)
    (b : LeafAppend size grid current curr after nodes payload) :
    LeafAppend size grid head initial (before ++ after) nodes payload := by
  obtain ⟨h1, xs, hx, hs⟩ := a
  obtain ⟨h2, ys, hy, ht⟩ := b
  exact ⟨by simp [h1, h2, List.append_assoc], xs ++ ys, by simp [hx, hy, List.append_assoc],
    by simp [hs, ht, leafFlags, List.map_append]⟩

private theorem add_leaf_loop_spec (nodes head : Vec prefix_join.Node) (payload initial : Vec Fact)
    (parent source : Usize) (targets : Slice Usize) (closing : Slice Bool)
    (size indexed cursor : Usize) (hsource : source.val < size.val)
    (hchoices : ∀ target ∈ targets.val, target.val < size.val)
    (hm : closing.val.length = size.val * size.val)
    (hroom : head.val.length + targets.val.length ≤ Usize.max)
    (hinit : initial.val.length ≤ head.val.length)
    (hi : cursor.val ≤ targets.val.length)
    (h : LeafAppend size.val closing.val head.val initial.val
      ((targets.val.take cursor.val).map fun target => (source, target)) nodes.val payload.val) :
    prefix_triangle.add_leaf_row_loop nodes payload parent source targets closing size indexed cursor ⦃ out =>
      LeafAppend size.val closing.val head.val initial.val
        (targets.val.map fun target => (source, target)) out.1.val out.2.val ⦄ := by
  unfold prefix_triangle.add_leaf_row_loop
  let State := Vec prefix_join.Node × Vec Fact × Usize
  apply loop.spec_decr_nat (fun (s : State) => targets.val.length - s.2.2.val)
    (fun (s : State) => s.2.2.val ≤ targets.val.length ∧ LeafAppend size.val closing.val head.val initial.val
      ((targets.val.take s.2.2.val).map fun target => (source, target)) s.1.val s.2.1.val)
  · rintro ⟨nodes, payload, cursor⟩ ⟨hc, hp⟩
    unfold prefix_triangle.add_leaf_row_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < targets.val.length := by scalar_tac
      step with Slice.index_usize_spec targets cursor hi as ⟨target, ht⟩
      have htarget := hchoices target (ht ▸ List.getElem_mem hi)
      have hr := slot_bound (show Within size.val (source, target) from ⟨hsource, htarget⟩)
      have hmax : closing.val.length ≤ Usize.max := by scalar_tac
      have haddr : source.val * size.val + target.val < closing.val.length := by
        have ha : slot size.val (source, target) = source.val * size.val + target.val := rfl
        omega
      step with Usize.mul_spec (x := source) (y := size) (by omega) as ⟨base, hb⟩
      have hbase : base.val = source.val * size.val := by scalar_tac
      step with Usize.add_spec (x := base) (y := target) (by omega) as ⟨address, ha⟩
      have haddress : address.val = slot size.val (source, target) := by
        change address.val = source.val * size.val + target.val
        scalar_tac
      have hread : address.val < closing.val.length := by scalar_tac
      step with Slice.index_usize_spec closing address hread as ⟨keep, hkeep⟩
      have hflag : keep = bit closing.val (slot size.val (source, target)) := by
        simp [bit, ← haddress, List.getElem?_eq_getElem hread, hkeep]
      have hnodes := hp.length
      have hpayload := congrArg List.length hp.1
      simp only [List.length_append, List.length_map, List.length_take, Nat.min_eq_left hc] at hnodes hpayload
      let leaf : prefix_join.Node := ⟨parent, indexed, indexed, keep⟩
      step with Vec.push_spec nodes leaf (by omega) as ⟨out, hout⟩
      step with Vec.push_spec payload (source, target) (by omega) as ⟨given, hg⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have he : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [he, List.take_succ_eq_append_getElem hi, ← ht, List.map_append, List.map_singleton, hout, hg]
      exact hp.push (source, target) leaf hflag
    · rename_i hge
      have he : cursor.val = targets.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he, List.take_length] using hp)
  · exact ⟨hi, h⟩

private theorem add_leaf_row_spec (nodes : Vec prefix_join.Node) (payload : Vec Fact)
    (parent source : Usize) (targets : Slice Usize) (closing : Slice Bool)
    (size indexed : Usize) (hsource : source.val < size.val)
    (hchoices : ∀ target ∈ targets.val, target.val < size.val)
    (hm : closing.val.length = size.val * size.val)
    (hroom : nodes.val.length + targets.val.length ≤ Usize.max)
    (hinit : payload.val.length ≤ nodes.val.length) :
    prefix_triangle.add_leaf_row nodes payload parent source targets closing size indexed ⦃ asNodes asPayload =>
      LeafAppend size.val closing.val nodes.val payload.val
        (targets.val.map fun target => (source, target)) asNodes.val asPayload.val ⦄ := by
  unfold prefix_triangle.add_leaf_row
  exact add_leaf_loop_spec nodes nodes payload payload parent source targets closing size indexed 0#usize
    hsource hchoices hm hroom hinit (by simp) (by simpa using LeafAppend.empty size.val closing.val nodes.val payload.val)

private theorem positionPairs_prefix_length (rows : List (Vec Usize)) (left : List Fact) (i : Nat) :
    (positionPairs rows (left.take i)).length ≤ (positionPairs rows left).length := by
  have he : positionPairs rows left =
      positionPairs rows (left.take i) ++ positionPairs rows (left.drop i) := by
    rw [← positionPairs_append, List.take_append_drop]
  rw [he, List.length_append]
  exact Nat.le_add_right _ _

private theorem fill_leaves_loop_spec (nodes initial : Vec prefix_join.Node) (left : Slice Fact)
    (adjacency : Slice (Vec Usize)) (closing : Slice Bool) (size indexed : Usize)
    (payload : Vec Fact) (cursor : Usize)
    (ha : ∀ p ∈ left.val, Within size.val p)
    (hrows : adjacency.val.length = size.val)
    (hchoices : ∀ (key target : Usize), target ∈ rowAt adjacency.val key.val → target.val < size.val)
    (hm : closing.val.length = size.val * size.val)
    (hroom : initial.val.length + (positionPairs adjacency.val left.val).length ≤ Usize.max)
    (hi : cursor.val ≤ left.val.length)
    (h : LeafAppend size.val closing.val initial.val [] (positionPairs adjacency.val (left.val.take cursor.val))
      nodes.val payload.val) :
    prefix_triangle.fill_leaves_loop nodes left adjacency closing size indexed payload cursor ⦃ pairs graph =>
      LeafAppend size.val closing.val initial.val [] (positionPairs adjacency.val left.val) graph.val pairs.val ⦄ := by
  unfold prefix_triangle.fill_leaves_loop
  let State := Vec prefix_join.Node × Vec Fact × Usize
  apply loop.spec_decr_nat (fun (s : State) => left.val.length - s.2.2.val)
    (fun (s : State) => s.2.2.val ≤ left.val.length ∧
      LeafAppend size.val closing.val initial.val [] (positionPairs adjacency.val (left.val.take s.2.2.val))
        s.1.val s.2.1.val)
  · rintro ⟨nodes, payload, cursor⟩ ⟨hc, hsofar⟩
    change LeafAppend size.val closing.val initial.val [] (positionPairs adjacency.val (left.val.take cursor.val))
      nodes.val payload.val at hsofar
    unfold prefix_triangle.fill_leaves_loop.body
    dsimp only
    split
    · rename_i hlt
      have hbound : cursor.val < left.val.length := by scalar_tac
      step with Slice.index_usize_spec left cursor hbound as ⟨pair, hp⟩
      rcases pair with ⟨source, key⟩
      have hv := ha (source, key) (hp ▸ List.getElem_mem hbound)
      have hk : key.val < adjacency.val.length := hrows.symm ▸ hv.2
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨parent, hparent⟩
      have hpv : parent.val = cursor.val + 1 := by scalar_tac
      step with Slice.index_usize_spec adjacency key hk as ⟨targets, ht⟩
      have hrow : targets.deref.val = rowAt adjacency.val key.val := by
        rw [rowAt_get hk, ← ht]
        simp [Vec.deref]
      have hgrow : positionPairs adjacency.val (left.val.take parent.val) =
          positionPairs adjacency.val (left.val.take cursor.val) ++
            targets.deref.val.map (fun z => (source, z)) := by
        rw [hpv, List.take_succ_eq_append_getElem hbound, ← hp, positionPairs_append, positionPairs_singleton, hrow]
      have hcap := positionPairs_prefix_length adjacency.val left.val parent.val
      have hlen := hsofar.length
      rw [hgrow, List.length_append, List.length_map] at hcap
      have hspace : nodes.val.length + targets.deref.val.length ≤ Usize.max := by omega
      have hpaylen := congrArg List.length hsofar.1
      simp only [List.nil_append] at hpaylen
      step with add_leaf_row_spec nodes payload parent source targets.deref closing size indexed
        hv.1 (by rw [hrow]; exact hchoices key) hm hspace (by omega)
        as ⟨nodes', payload', added⟩
      have hmerged := hsofar.extend added
      refine ⟨by omega, ?_, by omega⟩
      rwa [hgrow]
    · rename_i hge
      have he : cursor.val = left.val.length := by scalar_tac
      rw [WP.spec_ok]
      change LeafAppend size.val closing.val initial.val [] (positionPairs adjacency.val left.val) nodes.val payload.val
      simpa only [he, List.take_length] using hsofar
  · exact ⟨hi, h⟩

theorem fill_leaves_spec (nodes : Vec prefix_join.Node) (left : Slice Fact)
    (adjacency : Slice (Vec Usize)) (closing : Slice Bool) (size indexed : Usize)
    (ha : ∀ p ∈ left.val, Within size.val p) (hrows : adjacency.val.length = size.val)
    (hchoices : ∀ (key target : Usize), target ∈ rowAt adjacency.val key.val → target.val < size.val)
    (hm : closing.val.length = size.val * size.val)
    (hroom : nodes.val.length + (positionPairs adjacency.val left.val).length ≤ Usize.max) :
    prefix_triangle.fill_leaves nodes left adjacency closing size indexed ⦃ pairs graph =>
      LeafAppend size.val closing.val nodes.val [] (positionPairs adjacency.val left.val) graph.val pairs.val ⦄ := by
  unfold prefix_triangle.fill_leaves
  exact fill_leaves_loop_spec nodes nodes left adjacency closing size indexed (Vec.new Fact) 0#usize ha hrows hchoices
    hm hroom (by simp) (by simpa [positionPairs] using LeafAppend.empty size.val closing.val nodes.val [])


open RwLogVerified.PrefixJoinNative (FrameAt FinalAt acceptAt untested flattenPositions)

def keepFact (size : Nat) (grid : List Bool) (pair : Fact) : Bool :=
  bit grid (slot size pair)

def acceptedFacts (size : Nat) (grid : List Bool) (facts : List Fact) : List Fact :=
  facts.filter (keepFact size grid)

structure PayloadAt (size : Nat) (grid : List Bool) (offset : Nat)
    (payload : List Fact) (cursor : prefix_join.Final) : Prop where
  valid : FinalAt cursor
  positions : flattenPositions cursor.ranges.val = List.range' offset payload.length
  flags : ∀ i (hi : i < payload.length),
    acceptAt cursor.index.nodes.val (offset + i) = keepFact size grid payload[i]

private theorem flag_at_leaf {head nodes : List prefix_join.Node} {payload : List Fact}
    {size : Nat} {grid : List Bool}
    (hleaf : LeafAppend size grid head [] payload nodes payload)
    (i : Nat) (hi : i < payload.length) :
    acceptAt nodes (head.length + i) = keepFact size grid payload[i] := by
  obtain ⟨_, leaves, hn, hf⟩ := hleaf
  have hleaves : leaves.length = payload.length := by
    simpa [leafFlags] using congrArg List.length hf
  have hidx : i < leaves.length := by omega
  have hf' := congrArg (fun list : List Bool => list[i]?) hf
  simp only [leafFlags, List.getElem?_map, List.getElem?_eq_getElem hidx,
    List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hf'
  unfold acceptAt
  rw [hn, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
  exact hf'

private def CollectAt (size : Nat) (grid : List Bool) (offset : Nat) (payload : List Fact)
    (cursor : prefix_join.Final) (out : List Fact) : Prop :=
  PayloadAt size grid offset payload cursor ∧
    out = acceptedFacts size grid (payload.take cursor.tested.val) ∧
    out.length + cursor.failed.val = cursor.tested.val

private theorem collect_loop_spec (cursor : prefix_join.Final) (payload : Slice Fact)
    (offset : Usize) (projected : Vec Fact) (size : Nat) (grid : List Bool)
    (h : CollectAt size grid offset.val payload.val cursor projected.val) :
    prefix_triangle.collect_loop cursor payload offset projected ⦃ out =>
      let (final, facts) := out
      FinalAt final ∧ final.tested.val = payload.val.length ∧
        facts.val = acceptedFacts size grid payload.val ∧
        facts.val.length + final.failed.val = final.tested.val ⦄ := by
  unfold prefix_triangle.collect_loop
  let State := prefix_join.Final × Vec Fact
  apply loop.spec_decr_nat (fun (s : State) => payload.val.length - s.1.tested.val)
    (fun (s : State) => CollectAt size grid offset.val payload.val s.1 s.2.val)
  · rintro ⟨cursor, facts⟩ ⟨hcursor, hresults, hcount⟩
    change facts.val.length + cursor.failed.val = cursor.tested.val at hcount
    have hcanonical : untested cursor =
        (List.range' offset.val payload.val.length).drop cursor.tested.val := by
      rw [hcursor.valid.untested_eq, hcursor.positions]
    have hle : cursor.tested.val ≤ payload.val.length := by
      have hu := hcursor.valid.tested
      simpa [hcursor.positions] using hu
    unfold prefix_triangle.collect_loop.body
    step with PrefixJoinNative.test_next_spec cursor hcursor.valid as ⟨result, next, hs⟩
    cases result with
    | Complete =>
      obtain ⟨he, hnone, _⟩ := hs
      subst next
      have hlen := congrArg List.length (hcanonical.symm.trans hnone)
      simp only [List.length_drop, List.length_range', List.length_nil] at hlen
      have hall : cursor.tested.val = payload.val.length := by omega
      refine (WP.spec_ok _).mpr ⟨hcursor.valid, hall, ?_, hcount⟩
      simpa only [hall, List.take_length] using hresults
    | Candidate position accepted =>
      obtain ⟨hvalid, hindex, hranges, hdiff, hpos, haccept, htest, hfail⟩ := hs
      have he := hcanonical.symm.trans hdiff
      have hsz := congrArg List.length he
      simp only [List.length_drop, List.length_range', List.length_cons] at hsz
      have htestlt : cursor.tested.val < payload.val.length := by omega
      have hposition : position.val = offset.val + cursor.tested.val := by
        have hpos : payload.val.length - cursor.tested.val =
            (payload.val.length - (cursor.tested.val + 1)) + 1 := by omega
        rw [List.drop_range', Nat.mul_one, hpos, List.range'_succ, List.cons.injEq] at he
        exact he.1.symm
      have hflag : accepted = keepFact size grid payload.val[cursor.tested.val] := by
        rw [haccept, hposition]
        exact hcursor.flags _ htestlt
      have hkeep : PayloadAt size grid offset.val payload.val next := by
        refine ⟨hvalid, ?_, ?_⟩
        · rw [hranges, hcursor.positions]
        · intro i hi
          rw [hindex]
          exact hcursor.flags i hi
      have htake : payload.val.take next.tested.val =
          payload.val.take cursor.tested.val ++ [payload.val[cursor.tested.val]] := by
        rw [htest, List.take_succ_eq_append_getElem htestlt]
      have hdecr : payload.val.length - next.tested.val < payload.val.length - cursor.tested.val := by omega
      cases accepted with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf : keepFact size grid payload.val[cursor.tested.val] = false := hflag.symm
        refine (WP.spec_ok _).mpr ⟨⟨hkeep, ?_, ?_⟩, hdecr⟩
        · change facts.val = acceptedFacts size grid (payload.val.take next.tested.val)
          rw [htake]
          simpa only [acceptedFacts, List.filter_append, List.filter_cons, hf, Bool.false_eq_true,
            ↓reduceIte, List.filter_nil, List.append_nil] using hresults
        · change facts.val.length + next.failed.val = next.tested.val
          simp only [Bool.false_eq_true, ↓reduceIte] at hfail
          omega
      | true =>
        simp only [↓reduceIte]
        have hf : keepFact size grid payload.val[cursor.tested.val] = true := hflag.symm
        change WP.spec (Aeneas.Std.bind (position - offset) _) _
        apply WP.spec_bind (Usize.sub_spec (x := position) (y := offset) (by omega))
        rintro address ⟨ha, _⟩
        have haddr : address.val = cursor.tested.val := by
          change address.val = position.val - offset.val at ha
          omega
        have hread : address.val < payload.val.length := by omega
        change WP.spec (Aeneas.Std.bind (Slice.index_usize payload address) _) _
        apply WP.spec_bind (Slice.index_usize_spec payload address hread)
        intro pair hp
        have hpair : pair = payload.val[cursor.tested.val] := by
          simpa only [haddr] using hp
        have hroom : facts.val.length < Usize.max := by
          have hu := payload.length_ineq
          omega
        change WP.spec (Aeneas.Std.bind (Vec.push facts pair) _) _
        apply WP.spec_bind (Vec.push_spec facts pair hroom)
        intro out hout
        refine (WP.spec_ok _).mpr ⟨⟨hkeep, ?_, ?_⟩, hdecr⟩
        · change out.val = acceptedFacts size grid (payload.val.take next.tested.val)
          rw [hout, hresults, hpair, htake]
          simp only [acceptedFacts, List.filter_append, List.filter_cons, hf, ↓reduceIte, List.filter_nil]
        · change out.val.length + next.failed.val = next.tested.val
          have hl : out.val.length = facts.val.length + 1 := by simp [hout]
          simp only [↓reduceIte, Nat.add_zero] at hfail
          omega
  · exact h

theorem collect_spec (cursor : prefix_join.Final) (payload : Slice Fact) (offset : Usize)
    (size : Nat) (grid : List Bool) (hinit : PayloadAt size grid offset.val payload.val cursor)
    (hstart : cursor.tested.val = 0) :
    prefix_triangle.collect cursor payload offset ⦃ facts tests =>
      facts.val = acceptedFacts size grid payload.val ∧
        tests.tested.val = payload.val.length ∧ tests.failed.val + facts.val.length = payload.val.length ⦄ := by
  have hfailed : cursor.failed.val = 0 := by
    have h := hinit.valid.failed
    simpa [PrefixJoinNative.tried, PrefixJoinNative.failures, hstart] using h
  have h : CollectAt size grid offset.val payload.val cursor (Vec.new Fact).val :=
    ⟨hinit, by simp [acceptedFacts, hstart], by simp [hfailed, hstart]⟩
  unfold prefix_triangle.collect
  step with collect_loop_spec cursor payload offset (Vec.new Fact) size grid h
    as ⟨final, facts, hdone⟩
  obtain ⟨hv, htest, hfacts, hcount⟩ := hdone
  step with PrefixJoinNative.test_work_spec final hv as ⟨tests, hseen, hbad⟩
  have hseen' : tests.tested.val = payload.val.length := by
    rw [hseen, PrefixJoinNative.tried, List.length_take, Nat.min_eq_left hv.tested, htest]
  exact ⟨hfacts, hseen', by rw [hbad, ← hv.failed]; omega⟩


private theorem expand_heads (index : RwLog.Optimized.PrefixJoin.Index Nat) (front : List (List Nat)) :
    (RwLog.Optimized.PrefixJoin.expand index front).map (fun key => key.headD 0) = front.flatMap index.seek := by
  induction front with
  | nil => rfl
  | cons key rest ih =>
    simp only [RwLog.Optimized.PrefixJoin.expand, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    simp [RwLog.Optimized.PrefixJoin.grow, Function.comp_def]

private theorem frame_positions (frame : prefix_join.Frame) (h : FrameAt frame)
    (hfull : frame.next.val = frame.front.val.length) :
    flattenPositions frame.ranges.val = visitedPositions frame.index.nodes.val frame.front.val := by
  have hsize : frame.next.val = (PrefixJoinNative.modelFront frame).length := by
    simpa [PrefixJoinNative.modelFront] using hfull
  have hfinished := RwLog.Optimized.PrefixJoin.replay_finished
    (PrefixJoinNative.indexOf frame.index.nodes.val) (PrefixJoinNative.modelFront frame)
  have hmodel : (PrefixJoinNative.modelReplay frame).results =
      RwLog.Optimized.PrefixJoin.expand (PrefixJoinNative.indexOf frame.index.nodes.val)
        (PrefixJoinNative.modelFront frame) := by
    unfold PrefixJoinNative.modelReplay
    rw [hsize]
    exact hfinished.2.1
  have hpaths := (PrefixJoinNative.replay_exact frame h).2.1.symm.trans hmodel
  have hids := congrArg (List.map fun key : List Nat => key.headD 0) hpaths
  rw [List.map_map, expand_heads] at hids
  have he : (flattenPositions frame.ranges.val).map (fun x => x) =
      visitedPositions frame.index.nodes.val frame.front.val := by
    simpa only [Function.comp_def, PrefixJoinNative.path_head,
      PrefixJoinNative.modelFront, PrefixJoinNative.indexOf, List.flatMap_map, visitedPositions] using hids
  simpa only [show (fun x : Nat => x) = id from rfl, List.map_id] using he

private theorem returned_is_positions (frame : prefix_join.Frame) (h : FrameAt frame)
    (hfull : frame.next.val = frame.front.val.length) :
    frame.returned.val = (flattenPositions frame.ranges.val).length := by
  rw [h.returned, hfull, List.take_length, frame_positions frame h hfull]
  simp only [PrefixJoinNative.returnedCount, visitedPositions, List.length_flatMap]
  rfl

private theorem numeric_candidates_valid {vertices : Nat} {ab bc : List Fact} {rows : List (Vec Usize)}
    (hrows : RowsAt vertices bc rows) (hab : ∀ p ∈ ab, Within vertices p)
    (hbc : ∀ p ∈ bc, Within vertices p) :
    ∀ pair ∈ positionPairs rows ab, Within vertices pair := by
  intro pair h
  simp only [positionPairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨x, y⟩, hleft, z, hright, rfl⟩ := h
  exact ⟨(hab _ hleft).1, (hbc _ ((hrows.lookup y z).mp hright)).2⟩

private theorem accepted_projection {vertices : Nat} {ab bc ac : List Fact}
    {rows : List (Vec Usize)} {grid : List Bool}
    (hrows : RowsAt vertices bc rows) (hab : ∀ p ∈ ab, Within vertices p)
    (hbc : ∀ p ∈ bc, Within vertices p) (hac : ∀ p ∈ ac, Within vertices p)
    (hmarks : MarksAt vertices ac grid) (pair : Fact) :
    pair ∈ acceptedFacts vertices grid (positionPairs rows ab) ↔ TriangleProjected ab bc ac pair := by
  rw [acceptedFacts, List.mem_filter]
  constructor
  · rintro ⟨hp, hb⟩
    have hw := numeric_candidates_valid hrows hab hbc pair hp
    exact (projected_membership vertices bc ab ac rows hrows pair).mp
      ⟨hp, (hmarks.lookup pair hw).mp hb⟩
  · intro h
    obtain ⟨hp, ha⟩ := (projected_membership vertices bc ab ac rows hrows pair).mpr h
    exact ⟨hp, (hmarks.lookup pair (hac pair ha)).mpr ha⟩

def ExactTriangle (nm : Option Nat → Sym) (arena out : store.Store)
    (P : Program) (q : Rel) (result : prefix_triangle.Outcome) : Prop :=
  Inv out ∧ Extends arena out ∧
    match result with
    | .Complete answers _ _ _ _ => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
    | .Unsupported | .CapacityLimit => out.nodes.val = arena.nodes.val

def ChargesAt (input : prefix_triangle.GroundInput) (result : prefix_triangle.Outcome) : Prop :=
  match result with
  | .Complete _ indexed filter_checks seeks tests =>
    indexed.val = 1 + input.left.val.length + filter_checks.val ∧
      seeks.seeks.val = input.left.val.length ∧ seeks.returned.val = filter_checks.val ∧
      seeks.empty_seeks.val ≤ seeks.seeks.val ∧ tests.tested.val = filter_checks.val ∧
      tests.failed.val ≤ tests.tested.val
  | .Unsupported | .CapacityLimit => True

open RwLogVerified.FiniteClosure (fits_capacity_spec adjacency_spec empty_membership_spec
  mark_closing_facts_spec)
open RwLogVerified.PrefixJoinNative (IndexAt index_check_spec frame_start_spec advance_spec
  work_spec seal_spec)

theorem solve_spec (arena : store.Store) (P : Program) (a b c : Rel)
    (input : prefix_triangle.GroundInput) (terms : List GTerm) (pairCap recordCap : Usize)
    (hi : Inv arena) (hg : GroundAt nm arena P a b c input terms) (hr : Room arena 1) :
    prefix_triangle.solve arena input pairCap recordCap ⦃ result out =>
      ExactTriangle nm arena out P (.and (.seq a b) c) result ∧ ChargesAt input result ⦄ := by
  unfold prefix_triangle.solve
  dsimp only
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  have hdeclineCap :
      ExactTriangle nm arena arena P (.and (.seq a b) c) .CapacityLimit ∧ ChargesAt input .CapacityLimit :=
    ⟨⟨hi, Extends.refl _, rfl⟩, trivial⟩
  have hunsupported :
      ExactTriangle nm arena arena P (.and (.seq a b) c) .Unsupported ∧ ChargesAt input .Unsupported :=
    ⟨⟨hi, Extends.refl _, rfl⟩, trivial⟩
  split
  · exact (WP.spec_ok _).mpr hdeclineCap
  · split
    · exact (WP.spec_ok _).mpr hdeclineCap
    · rename_i hrecord
      have hrecordLimit : recordCap.val ≤ RwLogVerified.ProducerStreams.maxSlots := by scalar_tac
      let size := input.vertices.len
      have hsize : size.val = input.vertices.val.length := by scalar_tac
      step with fits_capacity_spec size pairCap as ⟨fits, hfits⟩
      split
      · rename_i hfit
        have hbound := hfits.mp hfit
        have hab : ∀ p ∈ input.left.val, Within size.val p := by simpa only [hsize] using hg.leftWithin
        have hbc : ∀ p ∈ input.middle.val, Within size.val p := by simpa only [hsize] using hg.middleWithin
        have hac : ∀ p ∈ input.closing.val, Within size.val p := by simpa only [hsize] using hg.closingWithin
        step with adjacency_spec size input.middle.deref (by simpa [Vec.deref] using hbc)
          as ⟨rows, hrows⟩
        have hrows' : RowsAt size.val input.middle.val rows.deref.val := by
          simpa only [size, Vec.deref, Slice.from_val] using hrows
        have hkeys (p : Fact) (hp : p ∈ input.left.deref.val) : p.2.val < rows.deref.val.length := by
          rw [hrows'.size]
          exact (hab p (by simpa [Vec.deref] using hp)).2
        step with headers_spec input.left.deref rows.deref recordCap hkeys as ⟨header, hh⟩
        cases header with
        | none => exact (WP.spec_ok _).mpr hdeclineCap
        | some header =>
          have hheader : LayoutAt input.left.val rows.deref.val recordCap.val header.nodes.val header.front.val
              header.indexed.val input.left.val.length := by simpa [Vec.deref] using hh
          step with Usize.mul_spec (x := size) (y := size) (by scalar_tac) as ⟨slots, hslots⟩
          have hs : slots.val = size.val * size.val := by scalar_tac
          step with empty_membership_spec slots as ⟨empty, hempty⟩
          simp only [Vec.deref_mut, lift, bind_ok]
          step with mark_closing_facts_spec size input.closing.deref (by simpa [Vec.deref] using hac) empty.slice
            (by change empty.val = _; rw [hempty, hs]) as ⟨bits, hbits⟩
          let grid : Slice Bool := ({ slice := bits } : Vec Bool).deref
          have hgrid : MarksAt size.val input.closing.val grid.val := by
            simpa only [size, grid, Vec.deref, Slice.from_val, Vec.val] using hbits
          have hroomFill : header.nodes.val.length + (positionPairs rows.deref.val input.left.deref.val).length
              ≤ Usize.max := by
            have hf := hheader.total
            have hl := hheader.headerLength
            have hbounded := hheader.cap
            have hmax : recordCap.val ≤ Usize.max := by scalar_tac
            rw [List.take_length] at hf
            rw [show input.left.deref.val = input.left.val by simp [Vec.deref]]
            omega
          have hchoices (key target : Usize) (hm : target ∈ rowAt rows.deref.val key.val) :
              target.val < size.val := (hbc _ ((hrows'.lookup key target).mp hm)).2
          step with fill_leaves_spec header.nodes input.left.deref rows.deref grid size header.indexed
            (by simpa [Vec.deref] using hab) hrows'.size hchoices hgrid.size hroomFill
            as ⟨payload, nodes, hleaves⟩
          have hleaf : LeafAppend size.val grid.val header.nodes.val []
              (positionPairs rows.deref.val input.left.val) nodes.val payload.val := by
            simpa only [size, grid, Vec.deref, Slice.from_val] using hleaves
          have hp : payload.val = positionPairs rows.deref.val input.left.val := by
            simpa using hleaf.1
          have hleaf' : LeafAppend size.val grid.val header.nodes.val [] payload.val nodes.val payload.val := by
            simpa only [hp] using hleaf
          obtain ⟨leafRows, hnodes, _⟩ := hleaf'.2
          step with index_check_spec nodes as ⟨checked, hchecked⟩
          cases checked with
          | Invalid | CapacityLimit => exact (WP.spec_ok _).mpr hunsupported
          | Ready index =>
            obtain ⟨hindex, hindexAt, _⟩ := hchecked
            step with frame_start_spec index header.front (by rwa [hindex]) as ⟨start, hz⟩
            cases start with
            | InvalidFront _ | CapacityLimit _ => exact (WP.spec_ok _).mpr hunsupported
            | Ready frame =>
              obtain ⟨hframe, hframeIndex, hframeFront, hframeZero⟩ := hz
              step with advance_spec frame header.front.len hframe
                as ⟨f, hf, hfi, hff, hnext⟩
              have hfull : f.next.val = f.front.val.length := by
                simpa [hff, hframeFront, hframeZero, Vec.len_val] using hnext
              have hpos : flattenPositions f.ranges.val = List.range' header.nodes.val.length payload.val.length := by
                rw [frame_positions f hf hfull, hfi, hframeIndex, hindex, hff, hframeFront, hnodes,
                  visited_append_nodes _ _ _ hheader.frontBound, hheader.positions, hheader.headerLength, hp, List.take_length]
              step with work_spec f hf as ⟨seeks, hseek, hempty, hreturned⟩
              step with seal_spec f hf as ⟨sealed, hseal⟩
              cases sealed with
              | Pending next =>
                exact False.elim (Nat.lt_irrefl _ (hfull ▸ hseal.2))
              | Ready cursor =>
                obtain ⟨_, hv, hci, hcr, hzero, _⟩ := hseal
                have hposC : flattenPositions cursor.ranges.val =
                    List.range' header.nodes.len.val payload.deref.val.length := by
                  simpa only [hcr, Vec.deref, Slice.from_val, Vec.len_val] using hpos
                have hpay : PayloadAt size.val grid.val header.nodes.len.val payload.deref.val cursor := by
                  refine ⟨hv, hposC, ?_⟩
                  intro i hli
                  have hl : i < payload.val.length := by simpa only [Vec.deref, Slice.from_val] using hli
                  rw [hci, hfi, hframeIndex, hindex]
                  simpa only [Vec.deref, Slice.from_val, Vec.len_val] using flag_at_leaf hleaf' i hl
                step with collect_spec cursor payload.deref header.nodes.len size.val grid.val hpay hzero
                  as ⟨facts, tests, hfs, htests, hfail⟩
                have hfacts : facts.val = acceptedFacts size.val grid.val payload.val := by
                  simpa only [size, grid, Vec.deref, Slice.from_val] using hfs
                have hproj (p : Fact) : p ∈ facts.val ↔
                    TriangleProjected input.left.val input.middle.val input.closing.val p := by
                  rw [hfacts, hp]
                  exact accepted_projection hrows' hab hbc hac hgrid p
                step with alloc_spec arena .Nil hi trivial hr as ⟨nil, out, hout, _, _, more, hn, hnil⟩
                have hver : VerticesAt nm out.nodes.val input.vertices.deref.val terms := by
                  rw [hn]
                  simpa [Vec.deref] using hg.vertices.append_nodes more
                have hw (p : Fact) (h : p ∈ facts.deref.val) : Within input.vertices.deref.val.length p := by
                  have h' : p ∈ facts.val := by simpa [Vec.deref] using h
                  simpa [Vec.deref] using FiniteClosure.triangle_within hg.closingWithin ((hproj p).mp h')
                step with make_answers_pairs out input.vertices.deref facts.deref nil terms P.sorts.interp
                  hver hnil hw as ⟨answers, hanswers⟩
                refine ⟨⟨hout, ⟨more, hn⟩, ?_⟩, ?_⟩
                · exact hanswers.trans (by simpa [Vec.deref] using decoded_projected hg facts.val hproj)
                · change header.indexed.val = 1 + input.left.val.length + payload.len.val ∧
                    seeks.seeks.val = input.left.val.length ∧ seeks.returned.val = payload.len.val ∧
                    seeks.empty_seeks.val ≤ seeks.seeks.val ∧ tests.tested.val = payload.len.val ∧
                    tests.failed.val ≤ tests.tested.val
                  have hl := hheader.total
                  have hseekExact : seeks.seeks.val = input.left.val.length := by
                    rw [hseek, hfull, hff, hframeFront, hheader.frontLength]
                  have hrExact : seeks.returned.val = payload.len.val := by
                    rw [hreturned, ← hf.returned, returned_is_positions f hf hfull, hpos,
                      List.length_range', Vec.len_val]
                  have heBound : seeks.empty_seeks.val ≤ seeks.seeks.val := by
                    rw [hempty, hseek, PrefixJoinNative.emptyCount]
                    exact (List.length_filter_le _ _).trans (by simp [List.length_take])
                  have htested : tests.tested.val = payload.len.val := by
                    simpa only [Vec.deref, Slice.from_val, Vec.len_val] using htests
                  have hfirst : header.indexed.val = 1 + input.left.val.length + payload.len.val := by
                    change header.indexed.val = 1 + input.left.val.length + payload.val.length
                    rw [hp]
                    rw [List.take_length] at hl
                    omega
                  exact ⟨hfirst, hseekExact, hrExact, heBound, htested, by omega⟩
      · exact (WP.spec_ok _).mpr hdeclineCap

/-- Completion of the extracted source entry denotes the original checked
ground conjunctive query. A declined attempt preserves its source arena. -/
theorem try_join_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (pairCap recordCap : Usize)
    (hi : Inv arena) (hq : ExprAt nm names arena source q)
    (hr : Room arena (triangleBudget arena q)) :
    prefix_triangle.try_join arena source pairCap recordCap ⦃ result out =>
      ExactTriangle nm arena out P q result ⦄ := by
  have unsupported (r : Rel) :
      (ok (.Unsupported, arena) : Result (prefix_triangle.Outcome × store.Store)) ⦃ result out =>
        ExactTriangle nm arena out P r result ⦄ :=
    (WP.spec_ok _).mpr ⟨hi, Extends.refl _, rfl⟩
  unfold prefix_triangle.try_join
  cases hq <;> try exact unsupported _
  case and hleft hright =>
    cases hleft <;> try exact unsupported _
    case seq ha hb =>
      rename_i srcC c srcA srcB a b
      simp only [triangleBudget] at hr
      have hroomRead : Room arena (readBudget arena.nodes.val.length a b c) :=
        hr.mono (by unfold readBudget; omega)
      step with read_ground_spec hnm arena P _ _ _ _ _ _ hi ha hb hright hroomRead
        as ⟨input, interim, hInv, hn, ht, hinput⟩
      cases input with
      | none =>
        exact (WP.spec_ok _).mpr ⟨hInv, Extends.of_eq hn, hn⟩
      | some input =>
        obtain ⟨terms, hg⟩ := hinput
        have hr' : Room interim 1 := by unfold readBudget at ht; unfold Room at hr ⊢; omega
        step with solve_spec interim P _ _ _ input terms pairCap recordCap hInv hg hr'
          as ⟨result, out, hcorrect, _⟩
        exact ⟨hcorrect.1, (Extends.of_eq hn).trans hcorrect.2.1, by
          cases result <;> simp only [ExactTriangle] at hcorrect ⊢
          · exact hcorrect.2.2
          · exact hcorrect.2.2.trans hn
          · exact hcorrect.2.2.trans hn⟩

end RwLogVerified.PrefixTriangle
