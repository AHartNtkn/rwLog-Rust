import RwLogVerified.SynthesisStep.Products

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisStep

open RwLog.Optimized.Synthesis (Bucket Table)
open RwLog.Optimized.SynthesisIndex (Index index)
open RwLogVerified.SynthesisBuckets (RawBucket Node TableAt BucketAt groupModel)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

theorem copy_nodes_spec (initial : Vec Node) (input : Slice Node)
    (hroom : initial.val.length + input.val.length ≤ Usize.max) :
    synthesis_step.copy_nodes initial input ⦃ result => result.val = initial.val ++ input.val ⦄ := by
  unfold synthesis_step.copy_nodes synthesis_step.copy_nodes_loop
  apply loop.spec_decr_nat (fun (s : Vec Node × Usize) => input.val.length - s.2.val)
    (fun s => s.2.val ≤ input.val.length ∧ s.1.val = initial.val ++ input.val.take s.2.val)
  · rintro ⟨output, position⟩ ⟨hbound, hprefix⟩
    unfold synthesis_step.copy_nodes_loop.body
    dsimp only at hbound hprefix ⊢
    split
    · rename_i hlt
      have hi : position.val < input.val.length := by scalar_tac
      step with Slice.index_usize_spec input position hi as ⟨node, hnode⟩
      have hpush : output.val.length < Usize.max := by
        rw [hprefix, List.length_append, List.length_take, Nat.min_eq_left hbound]
        omega
      step with Vec.push_spec output node hpush as ⟨grown, hgrown⟩
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = position.val + 1 := by scalar_tac
      have hb : next.val ≤ input.val.length := by omega
      have hd : input.val.length - next.val < input.val.length - position.val := by omega
      refine ⟨hb, ?_, hd⟩
      rw [hgrown, hprefix, hn, List.take_succ_eq_append_getElem hi, List.append_assoc, hnode]
    · rename_i hge
      have hend : position.val = input.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [hend] using hprefix
  · exact ⟨by simp, by simp⟩

private theorem usize_bound (n : Usize) : n.val ≤ Usize.max := by
  have hbit := n.hBounds
  rw [← UScalar.max_USize_eq, ← UScalar.rMax_eq_max, UScalar.rMax_eq_pow_numBits]
  omega

def StepCheck {slots : Nat} (base : List Node) (width : Usize) (limits : synthesis_step.Limits)
    (wanted : Table slots) : core.result.Result synthesis_step.Step Error → Prop
  | .Ok next => base <+: next.nodes.val ∧ next.nodes.val.length ≤ limits.grouping.nodes.val ∧
      next.values.val.length ≤ limits.values.val ∧ next.buckets.val.length ≤ limits.grouping.buckets.val ∧
      TableAt next.nodes.val next.values.val width.val next.buckets.val (groupModel wanted) ∧
      ∃ model : List (Index slots),
        SynthesisIndex.RowsAt limits.count.val next.index.rows.val model ∧
        next.index.rows.val.map synthesis_index.Row.node = next.nodes.val
  | .Err e => ProductFailure e ∨
      (∃ err, e = .Group err ∧ SynthesisBuckets.Capacity err) ∨
      ∃ err, e = .Provenance err

/-- The public bounded constructor publishes exact grouped product
provenance and the verified ordinal index for its candidate snapshot. -/
theorem add_spec (base : Slice Node) (left right : Slice RawBucket) (values : Slice U128)
    (width slots : Usize) (limits : synthesis_step.Limits) (lmodel rmodel : Table slots.val)
    (hl : TableAt base.val values.val width.val left.val lmodel)
    (hr : TableAt base.val values.val width.val right.val rmodel) :
    synthesis_step.add base left right values width slots limits ⦃ out =>
      StepCheck base.val width limits (constructorRows lmodel rmodel) out ⦄ := by
  unfold synthesis_step.add
  step with products_spec base.val base.len left right values width limits lmodel rmodel rfl hl hr
    as ⟨products, hproduced⟩
  cases products with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
    exact Or.inl hproduced
  | Ok prod =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnodes := hproduced.nodes
    have hlimit := usize_bound limits.grouping.nodes
    step with copy_nodes_spec (Vec.new Node) base (by simp) as ⟨copied, hcopied⟩
    have he : copied.val = base.val := by simpa using hcopied
    have hcopy : copied.val.length + prod.nodes.deref.val.length ≤ Usize.max := by
      rw [he]
      simpa only [Vec.deref, Vec.val, Slice.from_val] using hnodes.trans hlimit
    step with copy_nodes_spec copied prod.nodes.deref hcopy as ⟨candidate, hcandidate⟩
    have hd : candidate.val = base.val ++ prod.nodes.val := by
      rw [hcandidate, he]
      simp only [Vec.deref, Vec.val, Slice.from_val]
    have hginput : TableAt candidate.deref.val prod.values.deref.val width.val prod.buckets.deref.val
        (constructorRows lmodel rmodel) := by
      have ht : candidate.deref.val = candidate.val := by simp [Vec.deref, Vec.val]
      rw [ht, hd]
      simpa only [Vec.deref, Vec.val, Slice.from_val] using hproduced.buckets
    step with SynthesisBuckets.group_spec candidate.deref prod.buckets.deref prod.values.deref
      width limits.grouping (constructorRows lmodel rmodel) hginput as ⟨grouped, hg⟩
    cases grouped with
    | Err err =>
      rw [WP.spec_ok]
      exact Or.inr (Or.inl ⟨err, rfl, hg⟩)
    | Ok g =>
      have hsize : candidate.val.length + g.appended.deref.val.length ≤ limits.grouping.nodes.val := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hg.2.2.2.1
      step with copy_nodes_spec candidate g.appended.deref (hsize.trans hlimit) as ⟨nodes, hnewNodes⟩
      have hfull : nodes.val = base.val ++ (prod.nodes.val ++ g.appended.val) := by
        rw [hnewNodes, hd, List.append_assoc]
        simp only [Vec.deref, Vec.val, Slice.from_val]
      have htable : TableAt nodes.val prod.values.val width.val g.buckets.val
          (groupModel (constructorRows lmodel rmodel)) := by
        rw [hnewNodes]
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hg.2.1
      step with SynthesisIndex.compile_spec nodes.deref slots limits.grouping.nodes limits.count
        as ⟨built, hbuild⟩
      cases built with
      | Err err =>
        rw [WP.spec_ok]
        exact Or.inr (Or.inr ⟨err, rfl⟩)
      | Ok index =>
        rw [WP.spec_ok]
        obtain ⟨model, _, hm, hindex⟩ := hbuild
        have hsize' : nodes.val.length ≤ limits.grouping.nodes.val := by
          rw [hnewNodes, List.length_append]
          exact hsize
        refine ⟨⟨prod.nodes.val ++ g.appended.val, hfull.symm⟩, hsize', hproduced.values,
          hg.2.2.1, htable, model, hm, ?_⟩
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hindex

/-- Read a result bucket directly from the constructor's checked ordinal index.
The read retains the requested position in that bucket's complete provenance. -/
theorem read_step_bucket_spec {slots : Nat} {base : List Node} {width : Usize}
    {limits : synthesis_step.Limits} {wanted : Table slots} {next : synthesis_step.Step}
    (h : StepCheck base width limits wanted (.Ok next)) (i : Nat)
    (hi : i < next.buckets.val.length) (ordinal : U128) (readLimits : synthesis_index.ReadLimits) :
    ∃ bucket : Bucket slots, bucket ∈ groupModel wanted ∧
      BucketAt next.nodes.val next.values.val width.val next.buckets.val[i] bucket ∧
      (synthesis_index.Index.read next.index next.buckets.val[i].root ordinal readLimits ⦃ out =>
        SynthesisIndex.ReadCheck (some (index bucket.programs)) ordinal readLimits out ⦄) := by
  obtain ⟨_, _, _, _, htable, model, hrows, hnodes⟩ := h
  have hj : i < (groupModel wanted).length := htable.length_eq ▸ hi
  let bucket := (groupModel wanted)[i]
  have hb : BucketAt next.nodes.val next.values.val width.val next.buckets.val[i] bucket := by
    simpa only [List.get_eq_getElem] using htable.get hi hj
  refine ⟨bucket, List.getElem_mem hj, hb, ?_⟩
  exact SynthesisIndex.read_provenance_spec next.index next.buckets.val[i].root model
    bucket.programs ordinal readLimits hrows (hb.programs.provenance_at hnodes)

end RwLogVerified.SynthesisStep
