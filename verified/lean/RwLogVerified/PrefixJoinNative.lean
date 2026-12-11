import RwLog.Optimized.PrefixJoin
import RwLogVerified.ProducerStreamsInit

/-!
# Native indexed positional prefix joins

The checked table stores a parent and a contiguous child row for every
position. A frame keeps only row addresses and a cursor. Prefix meaning is
recovered by following earlier parent links in the immutable index.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.PrefixJoinNative

abbrev Node := prefix_join.Node
abbrev Row := prefix_join.Range
abbrev Frame := prefix_join.Frame
abbrev Final := prefix_join.Final
open RwLog.Optimized

def parentAt (nodes : List Node) (i : Nat) : Option Nat :=
  nodes[i]?.map fun row => row.parent.val

def rowFrom (node : Node) : Row := ⟨node.first_child, node.end_child⟩

def positions (row : Row) : List Nat :=
  List.range' row.first.val (row.«end».val - row.first.val)

def childrenAt (nodes : List Node) (i : Nat) : List Nat :=
  ((nodes[i]?).map fun node => positions (rowFrom node)).getD []

def boundary (nodes : List Node) : Nat → Nat
  | 0 => 1
  | i + 1 => (nodes[i]?.map fun row => row.end_child.val).getD 0

structure RowAt (nodes : List Node) (i : Nat) (node : Node) : Prop where
  partition : node.first_child.val = boundary nodes i
  forward : i < node.first_child.val
  order : node.first_child.val ≤ node.end_child.val
  live : node.end_child.val ≤ nodes.length
  parents : ∀ child, node.first_child.val ≤ child → child < node.end_child.val →
    parentAt nodes child = some i

structure IndexAt (nodes : List Node) : Prop where
  root : parentAt nodes 0 = some 0
  rows : ∀ i node, nodes[i]? = some node → RowAt nodes i node
  covers : boundary nodes nodes.length = nodes.length

def path (nodes : List Node) (position : Nat) : List Nat :=
  if position = 0 then [] else
    match parentAt nodes position with
    | some parent =>
      if parent < position then position :: path nodes parent else [position]
    | none => [position]
termination_by position

@[simp] theorem path_head (nodes : List Node) (position : Nat) :
    (path nodes position).headD 0 = position := by
  rw [path]
  by_cases h : position = 0
  · simp [h]
  · rw [ite_eq_right h]
    cases parentAt nodes position with
    | none => rfl
    | some i => by_cases hi : i < position <;> simp [hi]

theorem path_child {nodes : List Node} {parent child : Nat} (hparent : parentAt nodes child = some parent)
    (hlt : parent < child) : path nodes child = child :: path nodes parent := by
  rw [path, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt)), hparent]
  simp [hlt]

def indexOf (nodes : List Node) : PrefixJoin.Index Nat where
  seek key := childrenAt nodes (key.headD 0)
  unique key := by
    unfold childrenAt
    cases nodes[key.headD 0]? <;> simp [positions, List.nodup_range']

theorem row_grows {nodes : List Node} {i : Nat} {node : Node}
    (hrow : nodes[i]? = some node) (hshape : RowAt nodes i node) :
    (positions (rowFrom node)).map (path nodes) = PrefixJoin.grow (indexOf nodes) (path nodes i) := by
  simp only [PrefixJoin.grow, indexOf, path_head, childrenAt, hrow, Option.map_some, Option.getD_some]
  apply List.map_congr_left
  intro child hc
  simp only [positions, rowFrom, List.mem_range'_1] at hc
  have hstart := hshape.order
  have hparent := hshape.parents child hc.1 (by omega)
  exact path_child hparent (by have := hshape.forward; omega)

private theorem parent_ok_iff {nodes : List Node} {i parent : Nat} (hi : i < nodes.length) :
    parentAt nodes i = some parent ↔ nodes[i].parent.val = parent := by
  simp [parentAt, List.getElem?_eq_getElem hi]


private theorem parents_loop_spec (nodes : Slice Node) (parent start last cursor : Usize)
    (horder : start.val ≤ cursor.val) (hcursor : cursor.val ≤ last.val)
    (hsize : last.val ≤ nodes.val.length)
    (hprior : ∀ child, start.val ≤ child → child < cursor.val →
      parentAt nodes.val child = some parent.val) :
    prefix_join.parents_match_loop nodes parent last cursor ⦃ good =>
      good = true ↔ ∀ child, start.val ≤ child → child < last.val →
        parentAt nodes.val child = some parent.val ⦄ := by
  unfold prefix_join.parents_match_loop
  apply loop.spec_decr_nat (fun (i : Usize) => last.val - i.val)
    (fun i => start.val ≤ i.val ∧ i.val ≤ last.val ∧
      ∀ child, start.val ≤ child → child < i.val → parentAt nodes.val child = some parent.val)
  · intro i ⟨hiStart, hiLast, hdone⟩
    unfold prefix_join.parents_match_loop.body
    split
    · rename_i hlt
      have hib : i.val < last.val := by scalar_tac
      have hin : i.val < nodes.val.length := by omega
      step with Slice.index_usize_spec nodes i hin as ⟨node, hnode⟩
      split
      · rename_i hne
        refine (WP.spec_ok _).mpr ⟨by simp, fun hall => ?_⟩
        have hpa := (parent_ok_iff hin).mp (hall i.val hiStart hib)
        rw [← hnode] at hpa
        scalar_tac
      · rename_i hsame
        have hpa : parentAt nodes.val i.val = some parent.val := by
          apply (parent_ok_iff hin).mpr
          rw [← hnode]
          scalar_tac
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, he⟩
        have hn : next.val = i.val + 1 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro j hjStart hjBound
        by_cases hlt : j < i.val
        · exact hdone j hjStart hlt
        · have hj : j = i.val := by omega
          exact hj.symm ▸ hpa
    · rename_i hge
      have he : i.val = last.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨fun _ => he ▸ hdone, fun _ => rfl⟩
  · exact ⟨horder, hcursor, hprior⟩

private theorem parents_match_spec (nodes : Slice Node) (parent start last : Usize)
    (horder : start.val ≤ last.val) (hsize : last.val ≤ nodes.val.length) :
    prefix_join.parents_match nodes parent start last ⦃ good =>
      good = true ↔ ∀ child, start.val ≤ child → child < last.val →
        parentAt nodes.val child = some parent.val ⦄ := by
  unfold prefix_join.parents_match
  exact parents_loop_spec nodes parent start last start le_rfl horder hsize (by omega)

private theorem boundary_succ_at {nodes : List Node} {i : Nat} {node : Node}
    (hnode : nodes[i]? = some node) :
    boundary nodes (i + 1) = node.end_child.val := by simp [boundary, hnode]

private theorem prefix_row_jump {nodes : List Node} {i : Nat} {node : Node}
    (hnode : nodes[i]? = some node)
    (hrows : ∀ j < i, ∀ other, nodes[j]? = some other → RowAt nodes j other)
    (hrow : RowAt nodes i node) :
    ∀ j < i + 1, ∀ other, nodes[j]? = some other → RowAt nodes j other := by
  intro j hj other ho
  by_cases he : j < i
  · exact hrows _ he _ ho
  · have heq : j = i := by omega
    subst j
    rw [hnode, Option.some.injEq] at ho
    exact ho ▸ hrow

private theorem front_loop_spec (front : Slice Usize) (width index : Usize)
    (hi : index.val ≤ front.val.length)
    (hp : ∀ id ∈ front.val.take index.val, id.val < width.val) :
    prefix_join.valid_front_loop front width index ⦃ b =>
      b = true ↔ ∀ id ∈ front.val, id.val < width.val ⦄ := by
  unfold prefix_join.valid_front_loop
  apply loop.spec_decr_nat (fun (i : Usize) => front.val.length - i.val)
    (fun i => i.val ≤ front.val.length ∧
      ∀ id ∈ front.val.take i.val, id.val < width.val)
  · intro i ⟨hib, hdone⟩
    unfold prefix_join.valid_front_loop.body
    dsimp only
    split
    · rename_i hlt
      have hin : i.val < front.val.length := by scalar_tac
      step with Slice.index_usize_spec front i hin as ⟨id, he⟩
      split
      · rename_i hbad
        refine (WP.spec_ok _).mpr ⟨by simp, fun hall => ?_⟩
        have h := hall id (he ▸ List.getElem_mem hin)
        scalar_tac
      · rename_i hgood
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have heq : next.val = i.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro id' hmem
        rw [heq, List.take_succ_eq_append_getElem hin, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact hdone _ hmem
        · rw [hmem, ← he]
          scalar_tac
    · rename_i hge
      have he : i.val = front.val.length := by scalar_tac
      simpa [WP.spec_ok, he] using hdone
  · exact ⟨hi, hp⟩

private theorem valid_front_spec (front : Slice Usize) (width : Usize) :
    prefix_join.valid_front front width ⦃ b =>
      b = true ↔ ∀ id ∈ front.val, id.val < width.val ⦄ := by
  unfold prefix_join.valid_front
  exact front_loop_spec front width 0#usize (by simp) (by simp)


private def RowTable (nodes : List Node) : Prop :=
  (∀ i node, nodes[i]? = some node → RowAt nodes i node) ∧
    boundary nodes nodes.length = nodes.length

private theorem table_loop_spec (nodes : Slice Node) (cursor next : Usize)
    (hi : cursor.val ≤ nodes.val.length) (hnext : next.val = boundary nodes.val cursor.val)
    (hrows : ∀ i < cursor.val, ∀ node, nodes.val[i]? = some node → RowAt nodes.val i node) :
    prefix_join.valid_nodes_loop nodes next cursor ⦃ yes =>
      yes = true ↔ RowTable nodes.val ⦄ := by
  unfold prefix_join.valid_nodes_loop
  apply loop.spec_decr_nat (fun (s : Usize × Usize) => nodes.val.length - s.2.val)
    (fun s => s.2.val ≤ nodes.val.length ∧ s.1.val = boundary nodes.val s.2.val ∧
      ∀ i < s.2.val, ∀ node, nodes.val[i]? = some node → RowAt nodes.val i node)
  · rintro ⟨first, parent⟩ ⟨hp, hb, hd⟩
    unfold prefix_join.valid_nodes_loop.body
    dsimp only
    split
    · rename_i hlt
      have hin : parent.val < nodes.val.length := by scalar_tac
      step with Slice.index_usize_spec nodes parent hin as ⟨node, he⟩
      have hnode : nodes.val[parent.val]? = some node :=
        (List.getElem?_eq_getElem hin).trans (congrArg some he.symm)
      have bad (h : ¬ RowAt nodes.val parent.val node) :
          (false = true ↔ RowTable nodes.val) := ⟨by simp, fun yes => (h (yes.1 _ _ hnode)).elim⟩
      split
      · rename_i hne
        refine (WP.spec_ok _).mpr (bad fun row => ?_)
        have h := row.partition.trans hb.symm
        scalar_tac
      · rename_i hfirst
        have heq : node.first_child.val = first.val := by scalar_tac
        split
        · rename_i hback
          refine (WP.spec_ok _).mpr (bad fun row => ?_)
          have h := row.forward
          scalar_tac
        · rename_i hforward
          have hf : parent.val < node.first_child.val := by scalar_tac
          split
          · rename_i hlt
            refine (WP.spec_ok _).mpr (bad fun row => ?_)
            have h := row.order
            scalar_tac
          · rename_i hge
            have ho : first.val ≤ node.end_child.val := by scalar_tac
            split
            · rename_i hbad
              refine (WP.spec_ok _).mpr (bad fun row => ?_)
              have h := row.live
              scalar_tac
            · rename_i hgood
              have he : node.end_child.val ≤ nodes.val.length := by scalar_tac
              step with parents_match_spec nodes parent first node.end_child ho he as ⟨yes, hy⟩
              split
              · rename_i htrue
                have hrow : RowAt nodes.val parent.val node :=
                  ⟨heq.trans hb, hf, heq ▸ ho, he, by simpa only [heq] using hy.mp htrue⟩
                step with Usize.add_spec (x := parent) (y := 1#usize) (by scalar_tac)
                  as ⟨succ, hs⟩
                have hsucc : succ.val = parent.val + 1 := by scalar_tac
                refine ⟨by omega, ?_, ?_, by omega⟩
                · rw [hsucc, boundary_succ_at hnode]
                · rw [hsucc]
                  exact prefix_row_jump hnode hd hrow
              · rename_i hfalse
                refine (WP.spec_ok _).mpr (bad fun row => hfalse (hy.mpr ?_))
                simpa only [heq] using row.parents
    · rename_i hge
      have hfull : parent.val = nodes.val.length := by scalar_tac
      rw [WP.spec_ok]
      change (decide (first = nodes.len) = true) ↔ RowTable nodes.val
      rw [decide_eq_true_eq]
      have hall (i : Nat) (row : Node) (hget : nodes.val[i]? = some row) :
          RowAt nodes.val i row :=
        hd i (hfull.symm ▸ (List.getElem?_eq_some_iff.mp hget).1) row hget
      constructor
      · intro he
        have hev : first.val = nodes.val.length := by
          simpa only [Slice.len_val] using congrArg (fun x : Usize => x.val) he
        exact ⟨hall, (congrArg (boundary nodes.val) hfull.symm).trans (hb.symm.trans hev)⟩
      · intro he
        apply UScalar.eq_of_val_eq
        rw [hb, hfull, he.2, Slice.len_val]
  · exact ⟨hi, hnext, hrows⟩

private theorem valid_nodes_spec (nodes : Slice Node) :
    prefix_join.valid_nodes nodes ⦃ b => b = true ↔ IndexAt nodes.val ⦄ := by
  unfold prefix_join.valid_nodes
  step with core.slice.Slice.is_empty_spec nodes as ⟨empty, he⟩
  cases empty with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    have hn : nodes.val = [] := by simpa using he.symm
    refine ⟨by simp, fun h => ?_⟩
    have hroot := h.root
    simp [hn, parentAt] at hroot
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : 0 < nodes.val.length := by cases hh : nodes.val <;> simp_all
    step with Slice.index_usize_spec nodes 0#usize (by simpa using hn) as ⟨node, hnode⟩
    have hp : parentAt nodes.val 0 = some node.parent.val := by
      simp [parentAt, List.getElem?_eq_getElem hn, ← hnode]
    split
    · rename_i hne
      refine (WP.spec_ok _).mpr ⟨by simp, fun hs => ?_⟩
      have hzero := hs.root
      rw [hp, Option.some.injEq] at hzero
      scalar_tac
    · rename_i hgood
      have hroot : parentAt nodes.val 0 = some 0 := by
        rw [hp, Option.some.injEq]
        scalar_tac
      refine WP.spec_mono (table_loop_spec nodes 0#usize 1#usize (by simp) (by simp [boundary])
        (by simp)) ?_
      intro result he
      exact he.trans ⟨fun ⟨a, b⟩ => ⟨hroot, a, b⟩, fun h => ⟨h.rows, h.covers⟩⟩

def CheckAt (input : Vec Node) : prefix_join.Check → Prop
  | .Ready index =>
    index.nodes = input ∧ IndexAt input.val ∧ input.val.length ≤ RwLogVerified.ProducerStreams.maxSlots
  | .Invalid =>
    ¬ IndexAt input.val ∧ input.val.length ≤ RwLogVerified.ProducerStreams.maxSlots
  | .CapacityLimit => RwLogVerified.ProducerStreams.maxSlots < input.val.length

theorem index_check_spec (input : Vec Node) :
    prefix_join.Index.check input ⦃ result => CheckAt input result ⦄ := by
  unfold prefix_join.Index.check
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr (by change RwLogVerified.ProducerStreams.maxSlots < input.val.length; scalar_tac)
  · have hc : input.val.length ≤ RwLogVerified.ProducerStreams.maxSlots := by scalar_tac
    step with valid_nodes_spec input.deref as ⟨valid, hv⟩
    have hi : valid = true ↔ IndexAt input.val := by simpa only [Vec.deref, Slice.from_val] using hv
    cases valid with
    | true => exact (WP.spec_ok _).mpr ⟨rfl, hi.mp rfl, hc⟩
    | false => exact (WP.spec_ok _).mpr ⟨(fun h => by cases hi.mpr h), hc⟩


private def keepRow (nodes : List Node) (key : Usize) : Option Row :=
  nodes[key.val]?.bind fun row =>
    if row.first_child.val < row.end_child.val then some (rowFrom row) else none

def rowWidth (nodes : List Node) (key : Usize) : Nat :=
  (childrenAt nodes key.val).length

def retainedRows (nodes : List Node) (front : List Usize) : List Row :=
  front.filterMap (keepRow nodes)

def returnedCount (nodes : List Node) (front : List Usize) : Nat :=
  (front.map (rowWidth nodes)).sum

def emptyCount (nodes : List Node) (front : List Usize) : Nat :=
  (front.filter fun key => rowWidth nodes key = 0).length

theorem rowWidth_at {nodes : List Node} {key : Usize} {node : Node}
    (h : nodes[key.val]? = some node) :
    rowWidth nodes key = node.end_child.val - node.first_child.val := by
  simp [rowWidth, childrenAt, h, positions, rowFrom]

private theorem returnedCount_bound (nodes : List Node) (front : List Usize) :
    returnedCount nodes front ≤ front.length * Usize.max := by
  have h (key : Usize) : rowWidth nodes key ≤ Usize.max := by
    cases he : nodes[key.val]? with
    | none => simp [rowWidth, childrenAt, he]
    | some row =>
      rw [rowWidth_at he]
      have hb : row.end_child.val ≤ Usize.max := by scalar_tac
      omega
  induction front with
  | nil => simp [returnedCount]
  | cons key rest ih =>
    have hk := h key
    simp only [returnedCount, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

private theorem usize_le_u64 : Usize.max ≤ U64.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h, U64.max_eq]

private theorem usize_le_u128 : Usize.max ≤ U128.max := by
  have h : U64.max ≤ U128.max := by norm_num [U64.max_eq, U128.max_eq]
  exact usize_le_u64.trans h

private theorem returned_room (visits cost credit : Nat) (hv : visits < Usize.max)
    (hc : cost ≤ visits * Usize.max) (hb : credit ≤ Usize.max) :
    cost + credit ≤ U128.max := by
  calc
    cost + credit ≤ (visits + 1) * Usize.max := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ U64.max * U64.max := Nat.mul_le_mul ((Nat.succ_le_of_lt hv).trans usize_le_u64) usize_le_u64
    _ ≤ U128.max := by norm_num [U64.max_eq, U128.max_eq]

structure FrameAt (state : Frame) : Prop where
  checked : IndexAt state.index.nodes.val
  capacity : state.front.val.length ≤ RwLogVerified.ProducerStreams.maxSlots
  fronts : ∀ id ∈ state.front.val, id.val < state.index.nodes.val.length
  cursor : state.next.val ≤ state.front.val.length
  rows : state.ranges.val = retainedRows state.index.nodes.val (state.front.val.take state.next.val)
  returned : state.returned.val = returnedCount state.index.nodes.val (state.front.val.take state.next.val)
  empty : state.empty_seeks.val = emptyCount state.index.nodes.val (state.front.val.take state.next.val)

def StartAt (index : prefix_join.Index) (front : Vec Usize) : prefix_join.Start → Prop
  | .Ready state => FrameAt state ∧ state.index = index ∧ state.front = front ∧ state.next.val = 0
  | .InvalidFront retained =>
    retained = index ∧ ¬ (∀ p ∈ front.val, p.val < index.nodes.val.length)
  | .CapacityLimit retained =>
    retained = index ∧ RwLogVerified.ProducerStreams.maxSlots < front.val.length

theorem frame_start_spec (index : prefix_join.Index) (front : Vec Usize)
    (hi : IndexAt index.nodes.val) :
    prefix_join.Frame.start index front ⦃ result => StartAt index front result ⦄ := by
  unfold prefix_join.Frame.start
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
    scalar_tac
  · have hc : front.val.length ≤ RwLogVerified.ProducerStreams.maxSlots := by scalar_tac
    step with valid_front_spec front.deref index.nodes.len as ⟨good, hg⟩
    have hfront : good = true ↔ ∀ p ∈ front.val, p.val < index.nodes.val.length := by
      simpa only [Vec.deref, Slice.from_val, Vec.len_val] using hg
    cases good with
    | false => exact (WP.spec_ok _).mpr ⟨rfl, fun h => by cases hfront.mpr h⟩
    | true =>
      exact (WP.spec_ok _).mpr ⟨⟨hi, hc, hfront.mp rfl, by simp, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem ranges_length_le (frame : Frame) (h : FrameAt frame) :
    frame.ranges.val.length ≤ frame.next.val := by
  rw [h.rows, retainedRows]
  exact (List.length_filterMap_le _ _).trans (by simp [List.length_take])

private theorem empty_length_le (frame : Frame) (h : FrameAt frame) :
    frame.empty_seeks.val ≤ frame.next.val := by
  rw [h.empty, emptyCount]
  exact (List.length_filter_le _ _).trans (by simp [List.length_take])

private theorem prefix_seek (state : Frame) (hs : FrameAt state)
    (hnext : state.next.val < state.front.val.length) :
    state.seek ⦃ after =>
      FrameAt after ∧ after.index = state.index ∧ after.front = state.front ∧
        after.next.val = state.next.val + 1 ⦄ := by
  unfold prefix_join.Frame.seek
  step with Vec.index_usize_spec state.front state.next hnext as ⟨id, hid⟩
  have hi := hs.fronts id (hid ▸ List.getElem_mem hnext)
  step with Vec.index_usize_spec state.index.nodes id hi as ⟨node, hn⟩
  have hnode : state.index.nodes.val[id.val]? = some node :=
    (List.getElem?_eq_getElem hi).trans (congrArg some hn.symm)
  have hrow := hs.checked.rows _ _ hnode
  step with Usize.sub_spec (x := node.end_child) (y := node.first_child) hrow.order
    as ⟨width, hw, _⟩
  have hwid : width.val = rowWidth state.index.nodes.val id := by
    rw [rowWidth_at hnode]
    exact hw
  have hroom : state.next.val < Usize.max := by scalar_tac
  have hreturned : state.returned.val ≤ state.next.val * Usize.max := by
    rw [hs.returned]
    have hh := returnedCount_bound state.index.nodes.val (state.front.val.take state.next.val)
    simpa [List.length_take, Nat.min_eq_left hs.cursor] using hh
  have hrowResult :
      (if width = 0#usize then
          (do
            let empty ← state.empty_seeks + 1#usize
            ok (state.ranges, empty, state.returned))
        else
          (do
            let ranges ← state.ranges.push (rowFrom node)
            let added ← lift (UScalar.cast .U128 width)
            let returned ← state.returned + added
            ok (ranges, state.empty_seeks, returned)))
        ⦃ result =>
          let (rows, empty, returned) := result
          rows.val = state.ranges.val ++ retainedRows state.index.nodes.val [id] ∧
            empty.val = state.empty_seeks.val + emptyCount state.index.nodes.val [id] ∧
            returned.val = state.returned.val + returnedCount state.index.nodes.val [id] ⦄ := by
    split
    · rename_i hz
      have hzero : rowWidth state.index.nodes.val id = 0 := by scalar_tac
      have hnot : ¬ node.first_child.val < node.end_child.val := by
        rw [rowWidth_at hnode] at hzero
        omega
      have hel := empty_length_le state hs
      step with Usize.add_spec (x := state.empty_seeks) (y := 1#usize) (by scalar_tac) as ⟨empty, hempty⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [retainedRows, keepRow, hnode, hnot]
      · simp [emptyCount, hzero]
        scalar_tac
      · simp [returnedCount, hzero]
    · rename_i hnz
      have hpos : 0 < rowWidth state.index.nodes.val id := by scalar_tac
      have hlt : node.first_child.val < node.end_child.val := by
        rw [rowWidth_at hnode] at hpos
        omega
      have hl := ranges_length_le state hs
      step with Vec.push_spec state.ranges (rowFrom node) (by scalar_tac) as ⟨ranges, hr⟩
      have hwmax : width.val ≤ Usize.max := by scalar_tac
      step with UScalar.cast_inBounds_spec .U128 width (by
        simpa only [UScalar.max_UScalarTy_U128_eq] using hwmax.trans usize_le_u128) as ⟨added, hadd⟩
      step with U128.add_spec (x := state.returned) (y := added) (by
        rw [hadd]
        exact returned_room _ _ _ hroom hreturned hwmax) as ⟨returned, hret⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [hr, retainedRows, keepRow, hnode, hlt]
      · simp [emptyCount, Nat.ne_of_gt hpos]
      · simp [returnedCount, ← hwid]
        scalar_tac
  change WP.spec (Aeneas.Std.bind _ _) _
  apply WP.spec_bind hrowResult
  rintro ⟨rows, empty, returned⟩ ⟨hranges, hempty, hret⟩
  step with Usize.add_spec (x := state.next) (y := 1#usize) (by scalar_tac) as ⟨next, hnew⟩
  have heq : next.val = state.next.val + 1 := by scalar_tac
  have hprefix : state.front.val.take next.val = state.front.val.take state.next.val ++ [id] := by
    rw [heq, List.take_succ_eq_append_getElem hnext, hid]
  have hcursor : next.val ≤ state.front.val.length := by omega
  refine ⟨⟨hs.checked, hs.capacity, hs.fronts, hcursor, ?_, ?_, ?_⟩, heq⟩
  · change rows.val = retainedRows state.index.nodes.val (state.front.val.take next.val)
    rw [hranges, hs.rows, hprefix]
    simp only [retainedRows, List.filterMap_append]
  · change returned.val = returnedCount state.index.nodes.val (state.front.val.take next.val)
    rw [hret, hs.returned, hprefix]
    simp [returnedCount]
  · change empty.val = emptyCount state.index.nodes.val (state.front.val.take next.val)
    rw [hempty, hs.empty, hprefix]
    simp [emptyCount]


private theorem advance_loop_spec (initial current : Frame) (fuel used : Usize)
    (hc : FrameAt current) (hi : current.index = initial.index) (hf : current.front = initial.front)
    (hu : used.val ≤ fuel.val) (hcursor : current.next.val = initial.next.val + used.val) :
    prefix_join.Frame.advance_loop current fuel used ⦃ out =>
      FrameAt out ∧ out.index = initial.index ∧ out.front = initial.front ∧
        out.next.val = min (initial.next.val + fuel.val) initial.front.val.length ⦄ := by
  unfold prefix_join.Frame.advance_loop
  apply loop.spec_decr_nat (fun (state : Frame × Usize) => fuel.val - state.2.val)
    (fun state => FrameAt state.1 ∧ state.1.index = initial.index ∧ state.1.front = initial.front ∧
      state.2.val ≤ fuel.val ∧ state.1.next.val = initial.next.val + state.2.val)
  · intro ⟨state, count⟩ ⟨hstate, hindex, hfront, hcount, hnext⟩
    change state.next.val = initial.next.val + count.val at hnext
    change count.val ≤ fuel.val at hcount
    unfold prefix_join.Frame.advance_loop.body
    dsimp only
    split
    · rename_i hlt
      have hbudget : count.val < fuel.val := by scalar_tac
      split
      · rename_i hready
        have hr : state.next.val < state.front.val.length := by scalar_tac
        step with prefix_seek state hstate hr as ⟨after, ha, hi, hf, hpos⟩
        step with Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨worked, hworked⟩
        have hworked : worked.val = count.val + 1 := by scalar_tac
        exact ⟨ha, hi.trans hindex, hf.trans hfront, by omega, by omega, by omega⟩
      · rename_i hend
        have hcur := hstate.cursor
        have hsize := congrArg (fun front : Vec Usize => front.val.length) hfront
        have hfull : state.next.val = initial.front.val.length := by scalar_tac
        refine (WP.spec_ok _).mpr ⟨hstate, hindex, hfront, ?_⟩
        rw [hfull, Nat.min_eq_right (by omega)]
    · rename_i hge
      have hused : count.val = fuel.val := by scalar_tac
      have hcur := hstate.cursor
      have hsize := congrArg (fun front : Vec Usize => front.val.length) hfront
      refine (WP.spec_ok _).mpr ⟨hstate, hindex, hfront, ?_⟩
      rw [hused] at hnext
      change state.next.val ≤ state.front.val.length at hcur
      rw [hfront, hnext] at hcur
      rw [Nat.min_eq_left hcur]
      exact hnext
  · exact ⟨hc, hi, hf, hu, hcursor⟩

theorem advance_spec (state : Frame) (fuel : Usize) (hs : FrameAt state) :
    state.advance fuel ⦃ out =>
      FrameAt out ∧ out.index = state.index ∧ out.front = state.front ∧
        out.next.val = min (state.next.val + fuel.val) state.front.val.length ⦄ := by
  unfold prefix_join.Frame.advance
  exact advance_loop_spec state state fuel 0#usize hs rfl rfl (by simp) (by simp)

/-- A later service call appends native row ranges to the retained prefix. -/
theorem advance_preserves_ranges (state : Frame) (fuel : Usize) (hs : FrameAt state) :
    state.advance fuel ⦃ next =>
      next.index = state.index ∧ next.front = state.front ∧ state.ranges.val <+: next.ranges.val ⦄ := by
  refine WP.spec_mono (advance_spec state fuel hs) ?_
  intro next ⟨hn, hi, hf, hp⟩
  refine ⟨hi, hf, ?_⟩
  have hle : state.next.val ≤ next.next.val := by
    rw [hp]
    exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, hs.cursor⟩
  rw [hs.rows, hn.rows, hi, hf]
  let done := state.front.val.take next.next.val
  have hfront : done.take state.next.val = state.front.val.take state.next.val := by
    simp [done, List.take_take, Nat.min_eq_left hle]
  refine ⟨retainedRows state.index.nodes.val (done.drop state.next.val), ?_⟩
  change retainedRows state.index.nodes.val _ ++ _ = retainedRows state.index.nodes.val done
  rw [← hfront]
  simp only [retainedRows, ← List.filterMap_append, List.take_append_drop]

theorem work_spec (state : Frame) (hs : FrameAt state) :
    state.work ⦃ work =>
      work.seeks.val = state.next.val ∧
        work.empty_seeks.val = emptyCount state.index.nodes.val (state.front.val.take state.next.val) ∧
        work.returned.val = returnedCount state.index.nodes.val (state.front.val.take state.next.val) ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, hs.empty, hs.returned⟩

def flattenPositions (rows : List Row) : List Nat :=
  rows.flatMap positions

private theorem flatten_retained_rows (nodes : List Node) (front : List Usize) :
    flattenPositions (retainedRows nodes front) = front.flatMap (fun id => childrenAt nodes id.val) := by
  induction front with
  | nil => rfl
  | cons id rest ih =>
    cases he : nodes[id.val]? with
    | none => simpa [flattenPositions, retainedRows, keepRow, childrenAt, he] using ih
    | some node =>
      by_cases h : node.first_child.val < node.end_child.val
      · simpa [flattenPositions, retainedRows, keepRow, childrenAt, he, h] using
          congrArg (positions (rowFrom node) ++ ·) ih
      · have hz : node.end_child.val - node.first_child.val = 0 := by omega
        simpa [flattenPositions, retainedRows, keepRow, childrenAt, he, h, positions, rowFrom, hz] using ih

private theorem mapped_children (nodes : List Node) (front : List Usize) (hi : IndexAt nodes)
    (hlive : ∀ key ∈ front, key.val < nodes.length) :
    (front.flatMap fun id => childrenAt nodes id.val).map (path nodes) =
      PrefixJoin.expand (indexOf nodes) (front.map fun id => path nodes id.val) := by
  induction front with
  | nil => rfl
  | cons key tail ih =>
    have hk := hlive key List.mem_cons_self
    have hnode := List.getElem?_eq_getElem (l := nodes) hk
    have hrow := row_grows hnode (hi.rows _ _ hnode)
    have htail := ih (fun key' hm => hlive key' (List.mem_cons_of_mem _ hm))
    simp only [List.flatMap_cons, List.map_append, List.map_cons, PrefixJoin.expand] at htail ⊢
    rw [childrenAt, hnode, Option.map_some, Option.getD_some, hrow, htail]

private theorem kids_length (nodes : List Node) (front : List Usize) :
    (front.flatMap fun id => childrenAt nodes id.val).length = returnedCount nodes front := by
  simp [List.length_flatMap, returnedCount]; rfl

private theorem empty_paths (nodes : List Node) (front : List Usize) :
    ((front.map fun id => path nodes id.val).filter fun key => ((indexOf nodes).seek key).isEmpty).length =
      emptyCount nodes front := by
  rw [List.filter_map, List.length_map]
  simp only [emptyCount, indexOf, rowWidth, path_head, Function.comp_def]
  congr 1
  apply List.filter_congr
  intro id _
  have he (rows : List Nat) : rows.isEmpty = decide (rows.length = 0) := by cases rows <;> rfl
  exact he (childrenAt nodes id.val)

def modelFront (state : Frame) : List (PrefixJoin.Prefix Nat) :=
  state.front.val.map fun id => path state.index.nodes.val id.val

def modelReplay (state : Frame) : PrefixJoin.Frame Nat :=
  PrefixJoin.replay (indexOf state.index.nodes.val) state.next.val (PrefixJoin.start (modelFront state))

/-- Retained range addresses denote exactly the ordered output of the Lean
replay, including all empty seeks in its separate work counters. -/
theorem replay_exact (state : Frame) (hs : FrameAt state) :
    (modelReplay state).remaining =
        (state.front.val.drop state.next.val).map (fun id => path state.index.nodes.val id.val) ∧
      (modelReplay state).results = (flattenPositions state.ranges.val).map (path state.index.nodes.val) ∧
      (modelReplay state).seeks = state.next.val ∧
      (modelReplay state).returned = state.returned.val ∧
      (modelReplay state).emptySeeks = state.empty_seeks.val := by
  let nodes := state.index.nodes.val
  let front := state.front.val.take state.next.val
  have h := PrefixJoin.replay_exact (indexOf nodes) state.next.val (PrefixJoin.start (modelFront state))
  simp only [PrefixJoin.start, Nat.zero_add, List.append_nil] at h
  have hfront : (modelFront state).take state.next.val = front.map (fun id => path nodes id.val) := by
    simp only [modelFront, front, nodes, ← List.map_take]
  have hmap := mapped_children nodes front hs.checked (fun id hm => hs.fronts _ (List.mem_of_mem_take hm))
  have hrows : (flattenPositions state.ranges.val).map (path nodes) =
      PrefixJoin.expand (indexOf nodes) (front.map (fun id => path nodes id.val)) := by
    rw [hs.rows]
    exact (congrArg (List.map (path nodes)) (flatten_retained_rows nodes front)).trans hmap
  have hremaining : (modelReplay state).remaining = (modelFront state).drop state.next.val := h.1
  have hchunks : (modelReplay state).chunks =
      (((modelFront state).take state.next.val).map (PrefixJoin.grow (indexOf nodes))).reverse := h.2.1
  have hseeks : (modelReplay state).seeks = ((modelFront state).take state.next.val).length := h.2.2.1
  have hreturned : (modelReplay state).returned =
      (PrefixJoin.expand (indexOf nodes) ((modelFront state).take state.next.val)).length := h.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [modelFront, ← List.map_drop] using hremaining
  · unfold PrefixJoin.Frame.results
    rw [hchunks, hfront, List.reverse_reverse, hrows]
    rw [PrefixJoin.expand, List.flatMap_def]
  · rw [hseeks, List.length_take, modelFront, List.length_map, Nat.min_eq_left hs.cursor]
  · rw [hreturned, hfront, ← hmap, List.length_map, kids_length, hs.returned]
  · have he := h.2.2.2.2
    change (modelReplay state).emptySeeks =
      (((modelFront state).take state.next.val).filter fun key => ((indexOf nodes).seek key).isEmpty).length at he
    rw [hfront, empty_paths, ← hs.empty] at he
    exact he


/-- A fully serviced positional level returns the next level of the
verified prefix model in order, with the corresponding candidate bound. -/
theorem exact_level (state : Frame) (depth width : Nat) (hs : FrameAt state)
    (hfront : modelFront state = PrefixJoin.level (indexOf state.index.nodes.val) depth)
    (hcomplete : state.next.val = state.front.val.length)
    (hwidth : ∀ key, ((indexOf state.index.nodes.val).seek key).length ≤ width) :
    (flattenPositions state.ranges.val).map (path state.index.nodes.val) =
        PrefixJoin.level (indexOf state.index.nodes.val) (depth + 1) ∧
      state.returned.val ≤ width ^ (depth + 1) := by
  let index := indexOf state.index.nodes.val
  have hsize : state.next.val = (modelFront state).length := by simpa [modelFront] using hcomplete
  have hfinished := PrefixJoin.replay_finished index (modelFront state)
  have hrows : (modelReplay state).results = PrefixJoin.expand index (modelFront state) := by
    unfold modelReplay
    rw [hsize]
    exact hfinished.2.1
  have hrs := (replay_exact state hs).2.1.symm.trans hrows
  have hc : state.returned.val = (PrefixJoin.expand index (modelFront state)).length := by
    have h := (replay_exact state hs).2.2.2.1.symm
    unfold modelReplay at h
    rw [hsize] at h
    exact h.trans hfinished.2.2.2.1
  change modelFront state = PrefixJoin.level index depth at hfront
  rw [hfront] at hrs hc
  refine ⟨hrs, ?_⟩
  rw [hc]
  exact PrefixJoin.level_bound index (depth + 1) width hwidth

private theorem retained_nonempty {state : Frame} (hs : FrameAt state) {r : Row}
    (hm : r ∈ state.ranges.val) :
    r.first.val < r.«end».val ∧ r.«end».val ≤ state.index.nodes.val.length := by
  rw [hs.rows, retainedRows, List.mem_filterMap] at hm
  obtain ⟨id, _, he⟩ := hm
  unfold keepRow at he
  cases hnode : state.index.nodes.val[id.val]? with
  | none => simp [hnode] at he
  | some node =>
    by_cases hlt : node.first_child.val < node.end_child.val
    · simp only [hnode, Option.bind_some, ite_eq_left hlt, Option.some.injEq] at he
      subst r
      exact ⟨hlt, (hs.checked.rows _ _ hnode).live⟩
    · simp [hnode, hlt] at he

def acceptAt (nodes : List Node) (id : Nat) : Bool :=
  ((nodes[id]?).map fun entry => entry.accept).getD false

def remainingRows (ranges : List Row) (cursor position : Nat) : List Nat :=
  match ranges.drop cursor with
  | [] => []
  | row :: rest => List.range' position (row.«end».val - position) ++ flattenPositions rest

def untested (final : Final) : List Nat :=
  remainingRows final.ranges.val final.range.val final.position.val

def tried (final : Final) : List Nat :=
  (flattenPositions final.ranges.val).take final.tested.val

def failures (nodes : List Node) (positions : List Nat) : Nat :=
  (positions.filter fun id => !(acceptAt nodes id)).length

structure FinalAt (state : Final) : Prop where
  checked : IndexAt state.index.nodes.val
  nonempty : ∀ row ∈ state.ranges.val, row.first.val < row.«end».val ∧
      row.«end».val ≤ state.index.nodes.val.length
  cursor : state.range.val ≤ state.ranges.val.length
  live : ∀ row, state.ranges.val[state.range.val]? = some row →
    row.first.val ≤ state.position.val ∧ state.position.val < row.«end».val
  bounded : (flattenPositions state.ranges.val).length ≤ U128.max
  tested : state.tested.val ≤ (flattenPositions state.ranges.val).length
  untested_eq : untested state = (flattenPositions state.ranges.val).drop state.tested.val
  failed : state.failed.val = failures state.index.nodes.val (tried state)

private theorem remaining_begin (ranges : List Row) (cursor position : Nat)
    (hstart : ∀ row, ranges[cursor]? = some row → position = row.first.val) :
    remainingRows ranges cursor position = flattenPositions (ranges.drop cursor) := by
  unfold remainingRows
  by_cases hcur : cursor < ranges.length
  · have hget := List.getElem?_eq_getElem (l := ranges) hcur
    rw [List.drop_eq_getElem_cons hcur, hstart _ hget]
    rfl
  · simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt hcur), flattenPositions]

private theorem remaining_head (ranges : List Row) (cursor position : Nat) (row : Row)
    (hget : ranges[cursor]? = some row) (hpos : position < row.«end».val) :
    remainingRows ranges cursor position =
      position :: (List.range' (position + 1) (row.«end».val - (position + 1)) ++
        flattenPositions (ranges.drop (cursor + 1))) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  unfold remainingRows
  rw [List.drop_eq_getElem_cons hi, he]
  change List.range' position (row.«end».val - position) ++ _ = _
  have hsize : row.«end».val - position = row.«end».val - (position + 1) + 1 := by omega
  rw [hsize, List.range'_succ]
  rfl

private theorem final_bound (state : Frame) (hs : FrameAt state) :
    (flattenPositions state.ranges.val).length = state.returned.val := by
  rw [hs.rows, flatten_retained_rows, kids_length, hs.returned]

private theorem initial_final_at (state : Frame) (position : Usize) (hs : FrameAt state)
    (hstart : ∀ row, state.ranges.val[0]? = some row → position.val = row.first.val) :
    FinalAt ⟨state.index, state.ranges, 0#usize, position, 0#u128, 0#u128⟩ := by
  refine ⟨hs.checked, fun _ => retained_nonempty hs, by simp, ?_, ?_, by simp, ?_, by simp [tried, failures]⟩
  · intro row hget
    have hu := retained_nonempty hs (List.mem_of_getElem? hget)
    simpa only [hstart _ hget] using And.intro (Nat.le_refl row.first.val) hu.1
  · rw [final_bound state hs]
    scalar_tac
  · change remainingRows state.ranges.val 0 position.val = _
    simpa using remaining_begin state.ranges.val 0 position.val hstart

def SealAt (state : Frame) : prefix_join.Seal → Prop
  | .Pending next => next = state ∧ state.next.val < state.front.val.length
  | .Ready final =>
    state.next.val = state.front.val.length ∧ FinalAt final ∧ final.index = state.index ∧
      final.ranges = state.ranges ∧ final.tested.val = 0 ∧ final.failed.val = 0

private theorem vec_empty_spec {α : Type} (v : Vec α) :
    v.is_empty ⦃ result => result = (v.val.length = 0) ⦄ := by
  simp [alloc.vec.Vec.is_empty, Vec.length]

theorem seal_spec (state : Frame) (hs : FrameAt state) :
    state.seal ⦃ result => SealAt state result ⦄ := by
  unfold prefix_join.Frame.seal
  dsimp only
  split
  · refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
    scalar_tac
  · rename_i hdone
    have hc := hs.cursor
    have hfull : state.next.val = state.front.val.length := by scalar_tac
    step with vec_empty_spec state.ranges as ⟨empty, he⟩
    cases empty with
    | true =>
      have hempty : state.ranges.val = [] := List.length_eq_zero_iff.mp (by simpa using he.symm)
      have hstart (row : Row) (hg : state.ranges.val[0]? = some row) : (0#usize).val = row.first.val := by
        simp [hempty] at hg
      exact (WP.spec_ok _).mpr ⟨hfull, initial_final_at state _ hs hstart, rfl, rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < state.ranges.val.length := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at he
      step with Vec.index_usize_spec state.ranges 0#usize (by simpa using hn) as ⟨row, hg⟩
      have hstart (other : Row) (ho : state.ranges.val[0]? = some other) : row.first.val = other.first.val := by
        rw [List.getElem?_eq_getElem hn, ← hg, Option.some.injEq] at ho
        rw [ho]
      exact ⟨hfull, initial_final_at state row.first hs hstart, rfl, rfl, rfl, rfl⟩


private theorem drop_has_head {α : Type} {items : List α} {k : Nat} {a : α} {tail : List α}
    (h : items.drop k = a :: tail) :
    k < items.length ∧ items.take (k + 1) = items.take k ++ [a] ∧ items.drop (k + 1) = tail := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hlen
  have hk : k < items.length := by omega
  have hitems := List.drop_eq_getElem_cons hk
  rw [h] at hitems
  obtain ⟨ha, ht⟩ := List.cons.inj hitems
  refine ⟨hk, ?_, ht.symm⟩
  rw [List.take_succ_eq_append_getElem hk, ← ha]

private theorem open_one (before after : Final) (hs : FinalAt before) {id : Usize}
    (hindex : after.index = before.index) (hranges : after.ranges = before.ranges)
    (hcursor : after.range.val ≤ before.ranges.val.length)
    (hlive : ∀ row, before.ranges.val[after.range.val]? = some row →
      row.first.val ≤ after.position.val ∧ after.position.val < row.«end».val)
    (hremaining : untested before = id.val :: untested after)
    (htested : after.tested.val = before.tested.val + 1)
    (hfailed : after.failed.val = before.failed.val + (if acceptAt before.index.nodes.val id.val then 0 else 1)) :
    FinalAt after := by
  have h := hs.untested_eq.symm.trans hremaining
  obtain ⟨hlt, htake, hdrop⟩ := drop_has_head h
  refine ⟨hindex.symm ▸ hs.checked, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hranges, hindex]
    exact hs.nonempty
  · rwa [hranges]
  · rwa [hranges]
  · rw [hranges]
    exact hs.bounded
  · rw [hranges, htested]
    omega
  · rw [hranges, htested, hdrop]
  · rw [hfailed, hs.failed]
    unfold tried
    rw [hranges, hindex, htested, htake]
    cases ha : acceptAt before.index.nodes.val id.val <;> simp [failures, ha]

def TestAt (before : Final) (test : prefix_join.Test) (after : Final) : Prop :=
  match test with
  | .Complete => after = before ∧ untested before = [] ∧
      before.tested.val = (flattenPositions before.ranges.val).length
  | .Candidate id accepted =>
    FinalAt after ∧ after.index = before.index ∧ after.ranges = before.ranges ∧
      untested before = id.val :: untested after ∧ id = before.position ∧
      accepted = acceptAt before.index.nodes.val id.val ∧
      after.tested.val = before.tested.val + 1 ∧
      after.failed.val = before.failed.val + (if accepted then 0 else 1)

private theorem failed_le_tested (state : Final) (hs : FinalAt state) :
    state.failed.val ≤ state.tested.val := by
  rw [hs.failed, failures]
  exact (List.length_filter_le _ _).trans (by simp [tried, List.length_take])

private theorem add_failure_spec (state : Final) (accepted : Bool)
    (hf : state.failed.val < U128.max) :
    (if accepted then ok state.failed else state.failed + 1#u128) ⦃ failed =>
      failed.val = state.failed.val + (if accepted then 0 else 1) ⦄ := by
  cases accepted with
  | true => simp [WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with U128.add_spec (x := state.failed) (y := 1#u128) (by scalar_tac)
      as ⟨failed, hnew⟩
    scalar_tac

/-- Each final step tests the first still-retained position. Successes and
failures advance the same cursor and spend exactly one test. -/
theorem test_next_spec (state : Final) (hs : FinalAt state) :
    state.test_next ⦃ test after => TestAt state test after ⦄ := by
  unfold prefix_join.Final.test_next
  dsimp only
  split
  · rename_i hdone
    have hge : state.ranges.val.length ≤ state.range.val := by scalar_tac
    have hempty : untested state = [] := by simp [untested, remainingRows, List.drop_eq_nil_of_le hge]
    have hlength := congrArg List.length (hs.untested_eq.symm.trans hempty)
    have htested := hs.tested
    simp only [List.length_drop, List.length_nil] at hlength
    exact (WP.spec_ok _).mpr ⟨rfl, hempty, by omega⟩
  · rename_i hlt
    have hi : state.range.val < state.ranges.val.length := by scalar_tac
    let row := state.ranges.val[state.range.val]
    have hrow : state.ranges.val[state.range.val]? = some row := List.getElem?_eq_getElem hi
    have hl := hs.live row hrow
    have hb := hs.nonempty row (List.getElem_mem hi)
    have hn : state.position.val < state.index.nodes.val.length := hl.2.trans_le hb.2
    step with Vec.index_usize_spec state.index.nodes state.position hn as ⟨node, hnode⟩
    have haccept : node.accept = acceptAt state.index.nodes.val state.position.val := by
      simp [acceptAt, List.getElem?_eq_getElem hn, ← hnode]
    let rest := List.range' (state.position.val + 1) (row.«end».val - (state.position.val + 1)) ++
      flattenPositions (state.ranges.val.drop (state.range.val + 1))
    have hremain : untested state = state.position.val :: rest :=
      remaining_head state.ranges.val state.range.val state.position.val row hrow hl.2
    have hsome := congrArg List.length (hs.untested_eq.symm.trans hremain)
    simp only [List.length_drop, List.length_cons] at hsome
    have hstrict : state.tested.val < U128.max := by
      have hlen := hs.bounded
      omega
    have hfailure : state.failed.val < U128.max := (failed_le_tested state hs).trans_lt hstrict
    step with U128.add_spec (x := state.tested) (y := 1#u128) (by scalar_tac) as ⟨tested, htt⟩
    step with add_failure_spec state node.accept hfailure as ⟨failed, hff⟩
    step with Usize.add_spec (x := state.position) (y := 1#usize) (by scalar_tac)
      as ⟨position, hpos⟩
    step with Vec.index_usize_spec state.ranges state.range hi as ⟨found, hfound⟩
    have heFound : found = row := hfound
    have hePos : position.val = state.position.val + 1 := by scalar_tac
    have htest : tested.val = state.tested.val + 1 := by scalar_tac
    have build (cursor p : Usize) (hcur : cursor.val ≤ state.ranges.val.length)
        (hlive : ∀ current, state.ranges.val[cursor.val]? = some current →
          current.first.val ≤ p.val ∧ p.val < current.«end».val)
        (hrest : remainingRows state.ranges.val cursor.val p.val = rest) :
        TestAt state (.Candidate state.position node.accept)
          { state with range := cursor, position := p, tested, failed } := by
      let next := { state with range := cursor, position := p, tested, failed }
      have hnext : untested next = rest := hrest
      have htail : untested state = state.position.val :: untested next := hnext.symm ▸ hremain
      have hfail : failed.val = state.failed.val + (if acceptAt state.index.nodes.val state.position.val then 0 else 1) := by
        rwa [← haccept]
      refine ⟨open_one state next hs rfl rfl hcur hlive htail htest hfail,
        rfl, rfl, htail, rfl, haccept, htest, hff⟩
    split
    · rename_i hcross
      have hexact : position.val = row.«end».val := by
        have hold := hl.2
        rw [heFound] at hcross
        scalar_tac
      have hrest : rest = flattenPositions (state.ranges.val.drop (state.range.val + 1)) := by
        change List.range' (state.position.val + 1) (row.«end».val - (state.position.val + 1)) ++ _ = _
        rw [← hePos, hexact, Nat.sub_self, List.range'_zero, List.nil_append]
      step with Usize.add_spec (x := state.range) (y := 1#usize) (by scalar_tac) as ⟨nextRange, hnext⟩
      have hn : nextRange.val = state.range.val + 1 := by scalar_tac
      have hwithin : nextRange.val ≤ state.ranges.val.length := by omega
      split
      · rename_i hmore
        have hvalid : nextRange.val < state.ranges.val.length := by scalar_tac
        step with Vec.index_usize_spec state.ranges nextRange hvalid as ⟨nextRow, hnextRow⟩
        have hget : state.ranges.val[nextRange.val]? = some nextRow :=
          (List.getElem?_eq_getElem hvalid).trans (congrArg some hnextRow.symm)
        have hspos (r : Row) (hr : state.ranges.val[nextRange.val]? = some r) :
            nextRow.first.val = r.first.val := by rw [hget, Option.some.injEq] at hr; rw [hr]
        refine build nextRange nextRow.first hwithin (fun r hr => ?_) ?_
        · exact ⟨(hspos r hr).symm.le, (hspos r hr).symm ▸ (hs.nonempty _ (List.mem_of_getElem? hr)).1⟩
        · rw [remaining_begin _ _ _ hspos, hn, hrest]
      · rename_i hend
        have hfull : nextRange.val = state.ranges.val.length := by scalar_tac
        have hnone : state.ranges.val[nextRange.val]? = none := List.getElem?_eq_none (by omega)
        refine (WP.spec_ok _).mpr (build nextRange 0#usize hwithin (fun row he => ?_) ?_)
        · rw [hnone] at he
          contradiction
        · rw [hrest, ← hn, hfull]
          simp [remainingRows, flattenPositions]
    · rename_i hin
      have hlive : position.val < row.«end».val := by rw [heFound] at hin; scalar_tac
      refine (WP.spec_ok _).mpr (build state.range position hs.cursor (fun r hr => ?_) ?_)
      · rw [hrow, Option.some.injEq] at hr
        subst r
        exact ⟨(hl.1.trans (by omega)), hlive⟩
      · have hg := (List.getElem?_eq_some_iff.mp hrow).2
        unfold remainingRows
        rw [List.drop_eq_getElem_cons hi, hg, hePos]

theorem test_work_spec (state : Final) (hs : FinalAt state) :
    state.work ⦃ work =>
      work.tested.val = (tried state).length ∧
        work.failed.val = failures state.index.nodes.val (tried state) ⦄ := by
  refine (WP.spec_ok _).mpr ⟨?_, hs.failed⟩
  simp [tried, List.length_take, Nat.min_eq_left hs.tested]

/-- A completed final cursor represents exactly the Lean final filter over
the retained indexed prefix candidates. Failed tests remain in the work. -/
theorem final_report_exact (frame : Frame) (hs : FrameAt frame) (final : Final)
    (hf : FinalAt final) (hindex : final.index = frame.index) (hranges : final.ranges = frame.ranges)
    (hcomplete : untested final = []) :
    let accept := fun key : PrefixJoin.Prefix Nat => acceptAt frame.index.nodes.val (key.headD 0)
    ((tried final).filter fun id => acceptAt final.index.nodes.val id).map (path frame.index.nodes.val) =
        (PrefixJoin.finish (modelReplay frame) accept).1 ∧
      final.tested.val = (PrefixJoin.finish (modelReplay frame) accept).2 ∧
      final.failed.val = failures final.index.nodes.val (flattenPositions final.ranges.val) := by
  have hd := hf.untested_eq.symm.trans hcomplete
  have hl := congrArg List.length hd
  simp only [List.length_drop, List.length_nil] at hl
  have hb := hf.tested
  have hfull : final.tested.val = (flattenPositions final.ranges.val).length := by omega
  have htried : tried final = flattenPositions final.ranges.val := by simp [tried, hfull]
  have hrows := (replay_exact frame hs).2.1
  refine ⟨?_, ?_, hf.failed.trans (by rw [htried])⟩
  · unfold PrefixJoin.finish
    rw [hrows, htried, hindex, hranges, List.filter_map]
    simp only [Function.comp_def, path_head]
  · unfold PrefixJoin.finish
    rw [hrows, List.length_map, ← hranges]
    exact hfull

end RwLogVerified.PrefixJoinNative
