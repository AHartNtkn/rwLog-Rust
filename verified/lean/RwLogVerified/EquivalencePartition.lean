import RwlogCore.Funs
import RwLog.Optimized.EquivalencePartition

/-!
# Native finite equivalence partitions

The Rust vector refines the canonical Lean representative vector. The
compiler checks the raw endpoints before accessing any slot and reserves
credit before each edge visit and each relabeling scan.
-/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_core
open RwLog.Optimized.EquivalencePartition

namespace RwLogVerified.EquivalencePartition

variable {n : Nat}

abbrev RawEdge := Usize × Usize

structure RepsAt (values : List Usize) (model : Partition n) : Prop where
  size : values.length = n
  get : ∀ (i : Fin n) (value : Usize), values[i.val]? = some value → value.val = (model.get i).val

private theorem raw_lookup_spec (raw : Vec Usize) (model : Partition n) (hRaw : RepsAt raw.val model)
    (index : Usize) (hi : index.val < n) :
    raw.index_usize index ⦃ found => found.val = (model.get ⟨index.val, hi⟩).val ⦄ := by
  have hBound : index.val < raw.val.length := hRaw.size.symm ▸ hi
  refine WP.spec_mono (Vec.index_usize_spec raw index hBound) ?_
  intro found he
  apply hRaw.get _
  rw [he]
  exact List.getElem?_eq_getElem hBound

private theorem singletons_spec (vertices : Usize) :
    equivalence_partition.singletons vertices ⦃ out => RepsAt out.val (singleton vertices.val) ⦄ := by
  unfold equivalence_partition.singletons equivalence_partition.singletons_loop
  apply loop.spec_decr_nat (fun (state : Vec Usize × Usize) => vertices.val - state.2.val)
    (fun state => state.2.val ≤ vertices.val ∧ state.1.val.map (·.val) = List.range state.2.val)
  · rintro ⟨reps, i⟩ ⟨hBound, hPrefix⟩
    unfold equivalence_partition.singletons_loop.body
    dsimp only at hBound hPrefix ⊢
    have hLen : reps.val.length = i.val := by simpa using congrArg List.length hPrefix
    split
    · step with Vec.push_spec reps i (by scalar_tac) as ⟨updated, hUpdated⟩
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hUpdated, hNext, List.map_append, hPrefix, List.range_succ, List.map_singleton]
    · rename_i hEnd
      rw [WP.spec_ok]
      have he : i.val = vertices.val := by scalar_tac
      rw [he] at hPrefix
      refine ⟨by omega, ?_⟩
      intro x value hHit
      have hm := congrArg (fun values : List Nat => values[x.val]?) hPrefix
      have hi : x.val < (List.range vertices.val).length := by simp
      rw [List.getElem?_map, hHit, List.getElem?_eq_getElem hi, List.getElem_range] at hm
      change value.val = ((RwLog.Optimized.EquivalencePartition.singleton vertices.val)[x]).val
      rw [singleton_get]
      exact Option.some.inj hm
  · exact ⟨Nat.zero_le _, by simp [Vec.new]⟩

private def replace (fromKey toKey key : Usize) : Usize := if key = fromKey then toKey else key

private theorem replace_spec (fromKey toKey key : Usize) :
    (if key = fromKey then ok toKey else ok key) ⦃ out => out = replace fromKey toKey key ⦄ := by
  split <;> simp [replace, *]

private theorem relabel_list_spec (previous : Slice Usize) (fromKey toKey : Usize) :
    equivalence_partition.relabel previous fromKey toKey ⦃ out => out.val = previous.val.map (replace fromKey toKey) ⦄ := by
  unfold equivalence_partition.relabel equivalence_partition.relabel_loop
  apply loop.spec_decr_nat (fun (state : Vec Usize × Usize) => previous.val.length - state.2.val)
    (fun state => state.2.val ≤ previous.val.length ∧
      state.1.val = (previous.val.take state.2.val).map (replace fromKey toKey))
  · rintro ⟨reps, i⟩ ⟨hBound, hPrefix⟩
    unfold equivalence_partition.relabel_loop.body
    dsimp only at hBound hPrefix ⊢
    split
    · rename_i hi
      have hIndex : i.val < previous.val.length := by scalar_tac
      have hLen : reps.val.length = i.val := by simp [hPrefix, List.length_take, Nat.min_eq_left hBound]
      step with Slice.index_usize_spec previous i hIndex as ⟨key, hKey⟩
      step with replace_spec fromKey toKey key as ⟨value, hValue⟩
      step with Vec.push_spec reps value (by scalar_tac) as ⟨updated, hUpdated⟩
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hUpdated, hNext, List.take_succ_eq_append_getElem hIndex, List.map_append,
        List.map_singleton, hPrefix, hValue, hKey]
    · rename_i hEnd
      have he : previous.val.length ≤ i.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [List.take_of_length_le he] using hPrefix)
  · exact ⟨Nat.zero_le _, by simp [Vec.new]⟩

private theorem relabel_spec (previous : Slice Usize) (model : Partition n)
    (hRaw : RepsAt previous.val model) (fromKey toKey : Usize) (old replacement : Fin n)
    (hFrom : fromKey.val = old.val) (hTo : toKey.val = replacement.val) :
    equivalence_partition.relabel previous fromKey toKey ⦃ out => RepsAt out.val (redirect model old replacement) ⦄ := by
  refine WP.spec_mono (relabel_list_spec previous fromKey toKey) ?_
  intro out hOut
  refine ⟨by simp only [hOut, List.length_map, hRaw.size], ?_⟩
  intro i value hHit
  rw [hOut, List.getElem?_map] at hHit
  obtain ⟨key, hKey, hValue⟩ := Option.map_eq_some_iff.mp hHit
  have hm := hRaw.get i key hKey
  change value.val = ((redirect model old replacement)[i]).val
  rw [← hValue, redirect_get]
  change (replace fromKey toKey key).val = (if model.get i = old then replacement else model.get i).val
  by_cases he : key = fromKey
  · have hs : model.get i = old := Fin.ext (hm.symm.trans (congrArg UScalar.val he |>.trans hFrom))
    rw [ite_eq_left hs]
    simp [replace, he, hTo]
  · have hs : model.get i ≠ old := by
      intro hs
      apply he
      exact UScalar.eq_of_val_eq (hm.trans ((congrArg Fin.val hs).trans hFrom.symm))
    rw [ite_eq_right hs]
    simp [replace, he, hm]

private theorem merge_native_spec (raw : Vec Usize) (model : Partition n) (hRaw : RepsAt raw.val model)
    (edge : Edge n) (a b : Usize) (ha : a.val = (model.get edge.1).val) (hb : b.val = (model.get edge.2).val)
    (hd : a ≠ b) :
    (if a < b then equivalence_partition.relabel raw.deref b a
     else equivalence_partition.relabel raw.deref a b) ⦃ out => RepsAt out.val (merge model edge) ⦄ := by
  have hd' : model[edge.1] ≠ model[edge.2] := by
    intro he
    exact hd (UScalar.eq_of_val_eq (ha.trans ((congrArg Fin.val he).trans hb.symm)))
  have hSlice : RepsAt raw.deref.val model := by simpa only [Vec.deref, Slice.from_val] using hRaw
  split
  · rename_i hlt
    have hlt' : model[edge.1] < model[edge.2] := by
      change (model.get edge.1).val < (model.get edge.2).val
      scalar_tac
    simpa only [merge, hd', ite_false, hlt', ite_true] using
      relabel_spec raw.deref model hSlice b a model[edge.2] model[edge.1] hb ha
  · rename_i hGe
    have hGe' : ¬model[edge.1] < model[edge.2] := by
      change ¬(model.get edge.1).val < (model.get edge.2).val
      scalar_tac
    simpa only [merge, hd', ite_false, hGe'] using
      relabel_spec raw.deref model hSlice a b model[edge.1] model[edge.2] ha hb

private def decodeEdge (vertices : Nat) (edge : RawEdge) : Option (Edge vertices) :=
  if h : edge.1.val < vertices ∧ edge.2.val < vertices then
    some (⟨edge.1.val, h.1⟩, ⟨edge.2.val, h.2⟩)
  else none

def decodeEdges (vertices : Nat) (edges : List RawEdge) : Option (List (Edge vertices)) :=
  edges.mapM (decodeEdge vertices)

private theorem decode_length (vertices : Nat) {edges : List RawEdge} {typed : List (Edge vertices)}
    (h : decodeEdges vertices edges = some typed) : typed.length = edges.length := by
  induction edges generalizing typed with
  | nil => simpa [decodeEdges] using congrArg (Option.map List.length) h.symm
  | cons edge tail ih =>
    cases hd : decodeEdge vertices edge with
    | none => simp [decodeEdges, List.mapM_cons, hd] at h
    | some decoded =>
      cases ht : decodeEdges vertices tail with
      | none => simp [decodeEdges, List.mapM_cons, hd, decodeEdges] at h ht
                simp [ht] at h
      | some rest =>
        have he : typed = decoded :: rest := by
          unfold decodeEdges at h ht
          simpa [List.mapM_cons, hd, ht] using h.symm
        simp [he, ih ht]

private theorem decode_append_edge (vertices : Nat) {edges : List RawEdge} {typed : List (Edge vertices)}
    {native : RawEdge} {edge : Edge vertices} (hPrefix : decodeEdges vertices edges = some typed)
    (hEdge : decodeEdge vertices native = some edge) :
    decodeEdges vertices (edges ++ [native]) = some (typed ++ [edge]) := by
  unfold decodeEdges at hPrefix ⊢
  simp [List.mapM_append, List.mapM_cons, hPrefix, hEdge]

private def StatusAt (vertices : Nat) (edges : List RawEdge) (fuel charged : Usize) : equivalence_partition.Status → Prop
  | .Complete out => ∃ typed, decodeEdges vertices edges = some typed ∧
    RepsAt out.representatives.val (compile typed) ∧ charged.val = (compileCounted typed).work
  | .InvalidVertex i => ∃ edge, edges[i.val]? = some edge ∧ decodeEdge vertices edge = none
  | .WorkLimit => fuel.val < vertices + edges.length * (vertices + 1)
  | .VertexLimit => False

private def PrefixAt (vertices : Nat) (edges : List RawEdge) (reps : Vec Usize) (work index : Usize) : Prop :=
  ∃ typed, decodeEdges vertices (edges.take index.val) = some typed ∧
    RepsAt reps.val (compile typed) ∧ work.val = (compileCounted typed).work

private theorem apply_edges_spec (initial : Vec Usize) (vertices : Usize) (edges : Slice RawEdge)
    (fuel : Usize) (hInit : RepsAt initial.val (singleton vertices.val)) (hCredit : vertices.val ≤ fuel.val) :
    equivalence_partition.apply_edges_loop initial edges fuel vertices vertices 0#usize ⦃ status charged =>
      charged.val ≤ fuel.val ∧ StatusAt vertices.val edges.val fuel charged status ⦄ := by
  unfold equivalence_partition.apply_edges_loop
  apply loop.spec_decr_nat (fun (st : Vec Usize × Usize × Usize) => edges.val.length - st.2.2.val)
    (fun st => st.2.2.val ≤ edges.val.length ∧ st.2.1.val ≤ fuel.val ∧
      PrefixAt vertices.val edges.val st.1 st.2.1 st.2.2)
  · rintro ⟨reps, work, index⟩ ⟨hBound, hBudget, typed, hDecoded, hReps, hWork⟩
    unfold equivalence_partition.apply_edges_loop.body
    dsimp only at hBudget hBound hDecoded hReps hWork ⊢
    split
    · rename_i hNative
      have hi : index.val < edges.val.length := by scalar_tac
      have hLen : typed.length = index.val := by
        simpa only [List.length_take, Nat.min_eq_left hBound] using decode_length vertices.val hDecoded
      have hUsed := compile_work typed
      rw [← hWork, hLen] at hUsed
      have hWorst : work.val + 1 + vertices.val ≤ vertices.val + edges.val.length * (vertices.val + 1) := by
        have hNext := Nat.add_le_add_left (Nat.mul_le_mul_right (vertices.val + 1)
          (by omega : index.val + 1 ≤ edges.val.length)) vertices.val
        rw [Nat.add_mul, Nat.one_mul] at hNext
        omega
      split
      · rename_i hFull
        exact (WP.spec_ok _).mpr ⟨hBudget, by change fuel.val < _; scalar_tac⟩
      · rename_i hCredit
        step with Usize.add_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨used, hUsed'⟩
        have hUsedLe : used.val ≤ fuel.val := by scalar_tac
        step with Slice.index_usize_spec edges index hi as ⟨raw, hRaw⟩
        obtain ⟨left, right⟩ := raw
        change WP.spec (if left ≥ vertices then
          ok (done (equivalence_partition.Status.InvalidVertex index, used)) else _) _
        have hGet : edges.val[index.val]? = some (left, right) := by
          rw [hRaw]
          exact List.getElem?_eq_getElem hi
        split
        · rename_i hLeft
          have he : ¬left.val < vertices.val := by scalar_tac
          exact (WP.spec_ok _).mpr ⟨hUsedLe, (left, right), hGet, by simp [decodeEdge, he]⟩
        · rename_i hLeft
          have hl : left.val < vertices.val := by scalar_tac
          split
          · rename_i hRight
            have he : ¬right.val < vertices.val := by scalar_tac
            exact (WP.spec_ok _).mpr ⟨hUsedLe, (left, right), hGet, by simp [decodeEdge, he]⟩
          · rename_i hRight
            have hr : right.val < vertices.val := by scalar_tac
            let edge : Edge vertices.val := (⟨left.val, hl⟩, ⟨right.val, hr⟩)
            have hEdge : decodeEdge vertices.val (left, right) = some edge := by simp [decodeEdge, hl, hr, edge]
            have hMore : decodeEdges vertices.val (edges.val.take (index.val + 1)) = some (typed ++ [edge]) := by
              rw [List.take_succ_eq_append_getElem hi, ← hRaw]
              exact decode_append_edge vertices.val hDecoded hEdge
            step with raw_lookup_spec reps (compile typed) hReps left hl as ⟨a, ha⟩
            step with raw_lookup_spec reps (compile typed) hReps right hr as ⟨b, hb⟩
            split
            · rename_i hDifferent
              have hDifferent' : a ≠ b := by intro e; simp [e] at hDifferent
              have hSeparate : ¬Same (compile typed) edge.1 edge.2 := by
                intro hSame
                exact hDifferent' (UScalar.eq_of_val_eq (ha.trans ((congrArg Fin.val hSame).trans hb.symm)))
              step with Usize.sub_spec (x := fuel) (y := used) hUsedLe as ⟨available, hAvailable, _⟩
              split
              · rename_i hNoCredit
                exact (WP.spec_ok _).mpr ⟨hUsedLe, by change fuel.val < _; scalar_tac⟩
              · rename_i hSpace
                step with Usize.add_spec (x := used) (y := vertices) (by scalar_tac) as ⟨charged, hCharged⟩
                step with merge_native_spec reps (compile typed) hReps edge a b ha hb hDifferent' as ⟨merged, hMerged⟩
                step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
                refine ⟨by scalar_tac, by scalar_tac, ⟨typed ++ [edge], ?_, ?_, ?_⟩, by scalar_tac⟩
                · simpa only [hNext] using hMore
                · simpa only [compile, compileCounted_append_edge, visit] using hMerged
                · rw [compileCounted_append_edge]
                  simp only [visit, compile] at hSeparate ⊢
                  rw [ite_eq_right hSeparate]
                  omega
            · rename_i hNoDiff
              have hab : a = b := by
                by_contra hDifferent
                exact hNoDiff (by simp [hDifferent])
              have hTogether : Same (compile typed) edge.1 edge.2 :=
                Fin.ext (ha.symm.trans ((congrArg UScalar.val hab).trans hb))
              have hu : merge (compile typed) edge = compile typed := by
                unfold merge
                dsimp only
                rw [ite_eq_left hTogether]
              step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
              refine ⟨by scalar_tac, hUsedLe, ⟨typed ++ [edge], ?_, ?_, ?_⟩, by scalar_tac⟩
              · simpa only [hNext] using hMore
              · rw [show compile (typed ++ [edge]) = merge (compile typed) edge from by
                  simp only [compile, compileCounted_append_edge, visit], hu]
                exact hReps
              · rw [compileCounted_append_edge]
                simp only [visit, compile] at hTogether ⊢
                rw [ite_eq_left hTogether]
                omega
    · rename_i hEnd
      have he : edges.val.length ≤ index.val := by scalar_tac
      have hAll : decodeEdges vertices.val edges.val = some typed := by
        simpa only [List.take_of_length_le he] using hDecoded
      exact (WP.spec_ok _).mpr ⟨hBudget, typed, hAll, hReps, hWork⟩
  · exact ⟨Nat.zero_le _, hCredit, [], rfl, hInit, rfl⟩

def maxVertices : Nat := core.num.Isize.MAX.val.toNat / 16

private theorem max_vertices_spec : equivalence_partition.MAX_VERTICES ⦃ out => out.val = maxVertices ⦄ := by
  unfold equivalence_partition.MAX_VERTICES
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signed, hCast⟩
  step with Usize.div_spec signed (y := 16#usize) (by simp) as ⟨result, hQuot⟩
  have hc : signed.val = core.num.Isize.MAX.val.toNat := by scalar_tac
  simp [maxVertices, hQuot, hc]

structure CompileAt (vertices : Usize) (edges : Slice RawEdge) (limits : equivalence_partition.Limits)
    (report : equivalence_partition.Report) : Prop where
  budget : report.charged.val ≤ limits.work.val
  status : match report.status with
    | .VertexLimit => limits.vertices.val < vertices.val ∨ maxVertices < vertices.val
    | status => StatusAt vertices.val edges.val limits.work report.charged status

/-- Successful native partitions have the exact Lean representatives and
charge the counted work. Limit and malformed input outcomes are distinct. -/
theorem compile_spec (vertices : Usize) (edges : Slice RawEdge) (limits : equivalence_partition.Limits) :
    equivalence_partition.compile vertices edges limits ⦃ CompileAt vertices edges limits ⦄ := by
  unfold equivalence_partition.compile
  split
  · exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, Or.inl (by scalar_tac)⟩
  · step with max_vertices_spec as ⟨cap, hCap⟩
    split
    · exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, Or.inr (by scalar_tac)⟩
    · split
      · exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, by
          change limits.work.val < vertices.val + edges.val.length * (vertices.val + 1)
          scalar_tac⟩
      · rename_i hCredit
        step with singletons_spec vertices as ⟨raw, hRaw⟩
        unfold equivalence_partition.apply_edges
        have hWidth : raw.len = vertices := by have := hRaw.size; scalar_tac
        simp only [hWidth]
        step with apply_edges_spec raw vertices edges limits.work hRaw (by scalar_tac) as ⟨status, charged, hWork, hStatus⟩
        cases status
        case VertexLimit => exact hStatus.elim
        all_goals exact ⟨hWork, hStatus⟩

private def MembershipAt (model : Partition n) (left right : Usize) : Option Bool → Prop
  | none => ¬(left.val < n ∧ right.val < n)
  | some answer => ∃ hl : left.val < n, ∃ hr : right.val < n,
    answer = sameClass model ⟨left.val, hl⟩ ⟨right.val, hr⟩

/-- Native membership compares just the two requested representatives. -/
theorem same_class_spec (raw : equivalence_partition.Partition) (model : Partition n)
    (h : RepsAt raw.representatives.val model) (left right : Usize) :
    raw.same_class left right ⦃ MembershipAt model left right ⦄ := by
  unfold equivalence_partition.Partition.same_class
  dsimp only
  have hSize := h.size
  split
  · exact (WP.spec_ok _).mpr (by intro hBounds; obtain ⟨_, _⟩ := hBounds; scalar_tac)
  · have hl : left.val < n := by scalar_tac
    split
    · exact (WP.spec_ok _).mpr (by intro hBounds; obtain ⟨_, _⟩ := hBounds; scalar_tac)
    · have hr : right.val < n := by scalar_tac
      step with raw_lookup_spec raw.representatives model h left hl as ⟨a, ha⟩
      step with raw_lookup_spec raw.representatives model h right hr as ⟨b, hb⟩
      refine ⟨hl, hr, ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, sameClass_exact]
      constructor
      · intro he
        exact Fin.ext (ha.symm.trans ((congrArg UScalar.val he).trans hb))
      · intro he
        exact UScalar.eq_of_val_eq (ha.trans ((congrArg Fin.val he).trans hb.symm))

private def matchesKey (representatives : List Usize) (key : Usize) (index : Nat) : Bool :=
  decide (representatives[index]? = some key)

private theorem choose_index_spec (acc : Vec Usize) (index value key : Usize)
    (hRoom : acc.val.length < Usize.max) :
    (if value = key then Vec.push acc index else ok acc) ⦃ out =>
      out.val.map (·.val) = acc.val.map (·.val) ++ (if value = key then [index.val] else []) ⦄ := by
  split
  · step with Vec.push_spec acc index hRoom as ⟨updated, hUpdated⟩
    simp [hUpdated]
  · simp

private theorem member_indices_spec (representatives : Slice Usize) (key : Usize) :
    equivalence_partition.member_indices representatives key ⦃ out => out.val.map (·.val) =
      (List.range representatives.val.length).filter (matchesKey representatives.val key) ⦄ := by
  unfold equivalence_partition.member_indices equivalence_partition.member_indices_loop
  apply loop.spec_decr_nat (fun (st : Vec Usize × Usize) => representatives.val.length - st.2.val)
    (fun st => st.2.val ≤ representatives.val.length ∧
      st.1.val.map (·.val) = (List.range st.2.val).filter (matchesKey representatives.val key))
  · rintro ⟨acc, i⟩ ⟨hBound, hPrefix⟩
    unfold equivalence_partition.member_indices_loop.body
    dsimp only at hBound hPrefix ⊢
    split
    · rename_i hi
      have hIndex : i.val < representatives.val.length := by scalar_tac
      have hAcc : acc.val.length ≤ i.val := by
        have h := List.length_filter_le (matchesKey representatives.val key) (List.range i.val)
        rw [List.length_range, ← hPrefix, List.length_map] at h
        exact h
      step with Slice.index_usize_spec representatives i hIndex as ⟨value, hValue⟩
      step with choose_index_spec acc i value key (by scalar_tac) as ⟨out, hOut⟩
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hOut, hPrefix, hNext, List.range_succ, List.filter_append]
      by_cases he : value = key <;>
        simp [matchesKey, List.getElem?_eq_getElem hIndex, ← hValue, he]
    · rename_i hEnd
      have he : i.val = representatives.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he] using hPrefix)
  · exact ⟨Nat.zero_le _, by simp [Vec.new]⟩

structure MemberListAt (out : Vec Usize) (model : Partition n) (root : Fin n) : Prop where
  valid : ∀ index ∈ out.val, index.val < n
  unique : (out.val.map (·.val)).Nodup
  exact_mem : ∀ i : Fin n, i.val ∈ out.val.map (·.val) ↔ Same model root i

private def MembersAt (model : Partition n) (root budget : Usize) : equivalence_partition.Members → Prop
  | .InvalidVertex => n ≤ root.val
  | .WorkLimit => root.val < n ∧ budget.val < n
  | .Complete out => ∃ h : root.val < n, n ≤ budget.val ∧ MemberListAt out model ⟨root.val, h⟩

/-- Successful enumeration visits every carrier slot once and returns
precisely the members of the requested class. -/
theorem members_spec (raw : equivalence_partition.Partition) (model : Partition n)
    (h : RepsAt raw.representatives.val model) (root budget : Usize) :
    raw.members root budget ⦃ MembersAt model root budget ⦄ := by
  unfold equivalence_partition.Partition.members
  dsimp only
  have hLen := h.size
  split
  · exact (WP.spec_ok _).mpr (by change n ≤ root.val; scalar_tac)
  · have hRoot : root.val < n := by scalar_tac
    split
    · exact (WP.spec_ok _).mpr ⟨hRoot, by scalar_tac⟩
    · have hBudget : n ≤ budget.val := by scalar_tac
      step with raw_lookup_spec raw.representatives model h root hRoot as ⟨key, hKey⟩
      step with member_indices_spec raw.representatives.deref key as ⟨out, hOut⟩
      have hOut' : out.val.map (·.val) = (List.range n).filter (matchesKey raw.representatives.val key) := by
        simpa only [Vec.deref, Slice.from_val, hLen] using hOut
      refine ⟨hRoot, hBudget, ⟨?_, ?_, ?_⟩⟩
      · intro index hIndex
        have hout := List.mem_map_of_mem (f := fun i : Usize => i.val) hIndex
        rw [hOut'] at hout
        exact List.mem_range.mp (List.mem_filter.mp hout).1
      · rw [hOut']
        exact (show (List.range n).Nodup from List.nodup_range).filter _
      · intro i
        rw [hOut', List.mem_filter]
        simp only [List.mem_range.mpr i.isLt, true_and, matchesKey, decide_eq_true_eq]
        constructor
        · intro hMatch
          exact Fin.ext (hKey.symm.trans (h.get i key hMatch))
        · intro hEq
          have hi : i.val < raw.representatives.val.length := hLen.symm ▸ i.isLt
          have hg := List.getElem?_eq_getElem hi
          rw [hg]
          exact congrArg some (UScalar.eq_of_val_eq ((h.get i _ hg).trans ((congrArg Fin.val hEq.symm).trans hKey.symm)))

/-- Observation of a compiled native partition decides exactly the least
source equivalence closure on valid query vertices. -/
theorem compiled_same_exact (raw : equivalence_partition.Partition) (edges : List (Edge n))
    (h : RepsAt raw.representatives.val (compile edges)) (left right : Usize)
    (hl : left.val < n) (hr : right.val < n) :
    raw.same_class left right ⦃ reply => reply = some true ↔ Equivalent edges ⟨left.val, hl⟩ ⟨right.val, hr⟩ ⦄ := by
  refine WP.spec_mono (same_class_spec raw (compile edges) h left right) ?_
  intro reply hReply
  cases reply with
  | none => exact (hReply ⟨hl, hr⟩).elim
  | some answer =>
    obtain ⟨_, _, hAnswer⟩ := hReply
    simpa only [Option.some.injEq, hAnswer] using compile_membership edges ⟨left.val, hl⟩ ⟨right.val, hr⟩

theorem MemberListAt.compiled_exact {out : Vec Usize} {edges : List (Edge n)} {root : Fin n}
    (h : MemberListAt out (compile edges) root) (i : Fin n) :
    i.val ∈ out.val.map (·.val) ↔ Equivalent edges root i :=
  (h.exact_mem i).trans (same_exact edges root i)

end RwLogVerified.EquivalencePartition
