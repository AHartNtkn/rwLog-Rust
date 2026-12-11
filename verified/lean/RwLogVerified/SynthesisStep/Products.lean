import RwLogVerified.SynthesisStep.Values

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisStep

open RwLog.Optimized.Synthesis (Bucket Table)
open RwLogVerified.SynthesisBuckets (RawBucket Node Span signature TableAt BucketAt PackedAt)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

def ProductFailure (e : Error) : Prop :=
  e = .PairLimit ∨ e = .NodeLimit ∨ e = .ValueLimit ∨ e = .ValueOverflow

structure ProductsAt {slots : Nat} (base : List Node) (width : Usize)
    (limits : synthesis_step.Limits) (out : synthesis_step.Products) (model : Table slots) : Prop where
  nodes : base.length + out.nodes.val.length ≤ limits.grouping.nodes.val
  pairs : out.buckets.val.length ≤ limits.pairs.val
  values : out.values.val.length ≤ limits.values.val
  one_node_per_pair : out.nodes.val.length = model.length
  buckets : TableAt (base ++ out.nodes.val) out.values.val width.val out.buckets.val model

structure Bounds (limits : synthesis_step.Limits) : Prop where
  nodes : limits.grouping.nodes.val ≤ maxCells
  pairs : limits.pairs.val ≤ maxCells
  values : limits.values.val ≤ maxCells

def PairCheck {slots : Nat} (base : List Node) (width : Usize) (limits : synthesis_step.Limits)
    (model : Table slots) (result : core.result.Result Unit Error) (output : synthesis_step.Products) : Prop :=
  match result with
  | .Ok _ => ProductsAt base width limits output model
  | .Err e => ProductFailure e

theorem add_pair_spec {slots : Nat} (base : List Node) (baseSize : Usize) (output : synthesis_step.Products)
    (left right : RawBucket) (input : Slice U128) (width : Usize) (limits : synthesis_step.Limits)
    (prior : Table slots) (lmodel rmodel : Bucket slots) (hbase : baseSize.val = base.length)
    (hb : Bounds limits) (h : ProductsAt base width limits output prior)
    (hl : BucketAt base input.val width.val left lmodel) (hr : BucketAt base input.val width.val right rmodel) :
    synthesis_step.add_pair output baseSize left right input width limits ⦃ status updated =>
      PairCheck base width limits (prior ++ [pairBucket lmodel rmodel]) status updated ⦄ := by
  have hleft := hl.programs.in_range
  have hright := hr.programs.in_range
  have hnode := h.nodes
  have hpair := h.pairs
  have hnmax := hb.nodes.trans_lt max_cells_lt
  have hpmax := hb.pairs.trans_lt max_cells_lt
  unfold synthesis_step.add_pair
  split
  · exact False.elim (by scalar_tac)
  · split
    · exact False.elim (by scalar_tac)
    · dsimp only
      split
      · rw [WP.spec_ok]
        exact Or.inl rfl
      · rename_i hnotpair
        have hpushRow : output.buckets.val.length < Usize.max := by omega
        step with Usize.add_spec (x := baseSize) (y := output.nodes.len) (by scalar_tac) as ⟨root, hroot⟩
        have hrootVal : root.val = base.length + output.nodes.val.length := by scalar_tac
        split
        · rw [WP.spec_ok]
          exact Or.inr (Or.inl rfl)
        · rename_i hnotnode
          have hpushNode : output.nodes.val.length < Usize.max := by omega
          step with sum_values_spec input left.start right.start width output.values limits.values
            hl.span hr.span h.values hb.values as ⟨status, updatedValues, hvals⟩
          cases status with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
            exact Or.inr (Or.inr hvals.2)
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            let raw : RawBucket := ⟨output.values.len, root⟩
            let prod : Node := .Product left.root right.root
            step with Vec.push_spec output.nodes prod hpushNode as ⟨addedNodes, hnodes⟩
            step with Vec.push_spec output.buckets raw hpushRow as ⟨updatedBuckets, hbuckets⟩
            obtain ⟨cells, hcells, hvector⟩ := hvals.2
            have hcLen : cells.length = width.val := by
              have hc := congrArg List.length hvector
              simpa only [List.length_map, sumVector_length _ _ _ _ hl.span hr.span] using hc
            have hnewRoot : (base ++ addedNodes.val)[root.val]? = some prod := by
              rw [hnodes, ← List.append_assoc, hrootVal, ← List.length_append,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            have hnewGrammar : PackedAt slots (base ++ addedNodes.val) root.val (.add lmodel.programs rmodel.programs) :=
              .product hnewRoot (hl.programs.extend addedNodes.val) (hr.programs.extend addedNodes.val)
            have hkey : (pairBucket lmodel rmodel).results =
                signature updatedValues.val raw.start.val width.val := by
              have hs : raw.start.val = output.values.val.length := rfl
              rw [hs, hcells, signature, List.drop_append_length, ← hcLen, List.take_length, hvector]
              show List.zipWith Nat.add lmodel.results rmodel.results = sumVector _ _ _ _
              rw [hl.key, hr.key]
              rfl
            have hspan : Span updatedValues.val raw.start.val width.val := by
              unfold Span
              have hstart : raw.start.val = output.values.val.length := rfl
              rw [hcells, List.length_append, hstart, hcLen]
            have hp : BucketAt (base ++ addedNodes.val) updatedValues.val width.val raw (pairBucket lmodel rmodel) :=
              ⟨hspan, hkey, hnewGrammar⟩
            refine ⟨?_, ?_, hvals.1, ?_, ?_⟩
            · change base.length + addedNodes.val.length ≤ limits.grouping.nodes.val
              rw [hnodes]
              simp only [List.length_append, List.length_singleton]
              scalar_tac
            · change updatedBuckets.val.length ≤ limits.pairs.val
              rw [hbuckets]
              simp only [List.length_append, List.length_singleton]
              scalar_tac
            · change addedNodes.val.length = (prior ++ [pairBucket lmodel rmodel]).length
              simp [hnodes, h.one_node_per_pair]
            · change TableAt (base ++ addedNodes.val) updatedValues.val width.val updatedBuckets.val
                (prior ++ [pairBucket lmodel rmodel])
              rw [hbuckets]
              refine List.rel_append ?_ (.cons hp .nil)
              rw [hnodes, ← List.append_assoc, hcells]
              exact table_extend h.buckets

theorem add_right_spec {slots : Nat} (base : List Node) (baseSize : Usize) (output : synthesis_step.Products)
    (left : RawBucket) (right : Slice RawBucket) (input : Slice U128) (width : Usize)
    (limits : synthesis_step.Limits) (prior : Table slots) (lmodel : Bucket slots) (rmodel : Table slots)
    (hbase : baseSize.val = base.length) (hb : Bounds limits) (h : ProductsAt base width limits output prior)
    (hl : BucketAt base input.val width.val left lmodel)
    (hr : TableAt base input.val width.val right.val rmodel) :
    synthesis_step.add_right output baseSize left right input width limits ⦃ status updated =>
      PairCheck base width limits (prior ++ rmodel.map (pairBucket lmodel)) status updated ⦄ := by
  have hlen := hr.length_eq
  unfold synthesis_step.add_right synthesis_step.add_right_loop
  apply loop.spec_decr_nat (fun (s : synthesis_step.Products × Usize) => right.val.length - s.2.val)
    (fun s => s.2.val ≤ right.val.length ∧ ProductsAt base width limits s.1
      (prior ++ (rmodel.take s.2.val).map (pairBucket lmodel)))
  · rintro ⟨buffer, cursor⟩ ⟨hbnd, hbuf⟩
    unfold synthesis_step.add_right_loop.body
    dsimp only at hbnd hbuf ⊢
    split
    · rename_i hlt
      have hin : cursor.val < right.val.length := by scalar_tac
      have hm : cursor.val < rmodel.length := by omega
      step with Slice.index_usize_spec right cursor hin as ⟨row, hrow⟩
      let r := rmodel[cursor.val]
      have hcurrent : BucketAt base input.val width.val row r := by
        simpa only [← hrow, List.get_eq_getElem] using hr.get hin hm
      step with add_pair_spec base baseSize buffer left row input width limits _ lmodel r hbase hb hbuf hl hcurrent
        as ⟨status, next, hn⟩
      cases status with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        exact hn
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
        have hnew : later.val = cursor.val + 1 := by scalar_tac
        have hnext : later.val ≤ right.val.length := by omega
        have hdecr : right.val.length - later.val < right.val.length - cursor.val := by omega
        refine ⟨hnext, ?_, hdecr⟩
        rw [hnew, List.take_succ_eq_append_getElem hm, List.map_append, ← List.append_assoc]
        exact hn
    · rename_i hdone
      have hc : cursor.val = rmodel.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [PairCheck, hc] using hbuf
  · exact ⟨by simp, by simpa using h⟩

def ProductsCheck {slots : Nat} (base : List Node) (width : Usize) (limits : synthesis_step.Limits)
    (model : Table slots) : core.result.Result synthesis_step.Products Error → Prop
  | .Ok products => ProductsAt base width limits products model
  | .Err e => ProductFailure e

private theorem products_loop_spec {slots : Nat} (base : List Node) (baseSize : Usize)
    (left right : Slice RawBucket) (input : Slice U128) (width : Usize) (limits : synthesis_step.Limits)
    (lmodel rmodel : Table slots) (hbase : baseSize.val = base.length)
    (hb : Bounds limits) (hcap : base.length ≤ limits.grouping.nodes.val)
    (hl : TableAt base input.val width.val left.val lmodel)
    (hr : TableAt base input.val width.val right.val rmodel) :
    synthesis_step.products_loop baseSize left right input width limits.pairs limits.values
      limits.grouping.buckets limits.grouping.nodes limits.grouping.work limits.count
      ⟨Vec.new Node, Vec.new RawBucket, Vec.new U128⟩ 0#usize ⦃ out =>
      ProductsCheck base width limits (constructorRows lmodel rmodel) out ⦄ := by
  have hlen := hl.length_eq
  unfold synthesis_step.products_loop
  apply loop.spec_decr_nat (fun (s : synthesis_step.Products × Usize) => left.val.length - s.2.val)
    (fun s => s.2.val ≤ left.val.length ∧ ProductsAt base width limits s.1
      (constructorRows (lmodel.take s.2.val) rmodel))
  · rintro ⟨buffer, cursor⟩ ⟨hbnd, hbuf⟩
    unfold synthesis_step.products_loop.body
    dsimp only at hbnd hbuf ⊢
    split
    · rename_i hlt
      have hin : cursor.val < left.val.length := by scalar_tac
      have hm : cursor.val < lmodel.length := by omega
      step with Slice.index_usize_spec left cursor hin as ⟨row, hrow⟩
      let l := lmodel[cursor.val]
      have hcurrent : BucketAt base input.val width.val row l := by
        simpa only [← hrow, List.get_eq_getElem] using hl.get hin hm
      have hStep := add_right_spec base baseSize buffer row right input width limits _ l rmodel hbase hb hbuf hcurrent hr
      have hPacked : (⟨limits.pairs, limits.values,
          ⟨limits.grouping.buckets, limits.grouping.nodes, limits.grouping.work⟩,
          limits.count⟩ : synthesis_step.Limits) = limits := by
        cases limits with
        | mk pairs vals grouping count =>
          cases grouping
          rfl
      rw [hPacked]
      step with hStep as ⟨status, next, hn⟩
      cases status with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        exact hn
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
        have hnew : later.val = cursor.val + 1 := by scalar_tac
        have hnext : later.val ≤ left.val.length := by omega
        have hdecr : left.val.length - later.val < left.val.length - cursor.val := by omega
        refine ⟨hnext, ?_, hdecr⟩
        rw [hnew, List.take_succ_eq_append_getElem hm]
        unfold constructorRows
        rw [List.flatMap_append]
        simpa [PairCheck, constructorRows] using hn
    · rename_i hdone
      have hc : cursor.val = lmodel.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [ProductsCheck, hc] using hbuf
  · exact ⟨by simp, by simpa using hcap, by simp, by simp, by simp [constructorRows], .nil⟩

theorem products_spec {slots : Nat} (base : List Node) (baseSize : Usize)
    (left right : Slice RawBucket) (input : Slice U128) (width : Usize) (limits : synthesis_step.Limits)
    (lmodel rmodel : Table slots) (hbase : baseSize.val = base.length)
    (hl : TableAt base input.val width.val left.val lmodel)
    (hr : TableAt base input.val width.val right.val rmodel) :
    synthesis_step.products baseSize left right input width limits ⦃ out =>
      ProductsCheck base width limits (constructorRows lmodel rmodel) out ⦄ := by
  unfold synthesis_step.products
  have hmax : synthesis_step.MAX_CELLS ⦃ cap => cap.val = maxCells ⦄ := by
    simpa only [synthesis_step.MAX_CELLS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec
  step with hmax as ⟨cap, hcap⟩
  split
  · rw [WP.spec_ok]
    exact Or.inr (Or.inl rfl)
  · rename_i hnode
    split
    · rw [WP.spec_ok]
      exact Or.inr (Or.inl rfl)
    · rename_i hbaseLimit
      split
      · rw [WP.spec_ok]
        exact Or.inl rfl
      · rename_i hpair
        split
        · rw [WP.spec_ok]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rename_i hvalue
          have hb : Bounds limits := ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
          have hroom : base.length ≤ limits.grouping.nodes.val := by scalar_tac
          split
          · rename_i hempty
            have hlen := hr.length_eq
            have hnil : rmodel = [] := List.length_eq_zero_iff.mp (by scalar_tac)
            rw [WP.spec_ok, hnil]
            have he : constructorRows lmodel [] = [] := by simp [constructorRows]
            rw [he]
            exact ⟨by simpa using hroom, by simp, by simp, by simp, .nil⟩
          · exact products_loop_spec base baseSize left right input width limits lmodel rmodel hbase hb hroom hl hr

end RwLogVerified.SynthesisStep
