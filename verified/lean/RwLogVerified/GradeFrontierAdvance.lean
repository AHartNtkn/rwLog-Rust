import RwLogVerified.GradeFrontier

/-!
# The public Rust grade-frontier transition

A fresh right batch becomes an immutable sorted chunk. Old left proofs are
registered against this chunk, and fresh left proofs are registered against
all chunks. The extracted queue releases precisely the newly admitted proof
pairs and keeps the rows that future budgets may serve.
-/

open Aeneas Aeneas.Std Result
open scoped List

namespace RwLogVerified.GradeFrontier

open rwlog_core RwLog alloc.vec

private def gradeLE (a b : Proof) : Bool :=
  decide (a.grade.val ≤ b.grade.val)

private theorem gradeLE_trans (a b c : Proof) (hab : gradeLE a b) (hbc : gradeLE b c) :
    gradeLE a c := by
  simp only [gradeLE, decide_eq_true_eq] at *
  exact hab.trans hbc

private theorem gradeLE_total (a b : Proof) : gradeLE a b || gradeLE b a := by
  simp [gradeLE, Nat.le_total]

private theorem tail_append_spec (start : Usize) (batch seed : Vec Proof)
    (hroom : seed.val.length + (batch.val.drop start.val).length ≤ Usize.max) :
    grade_frontier.sort_range_loop1 seed batch start ⦃ result =>
      result.val = seed.val ++ batch.val.drop start.val ⦄ := by
  unfold grade_frontier.sort_range_loop1
  apply loop.spec_decr_nat (fun c : Vec Proof × Usize => batch.val.length - c.2.val)
    (fun c => c.1.val ++ batch.val.drop c.2.val = seed.val ++ batch.val.drop start.val)
  · rintro ⟨acc, i⟩ he
    have hz := congrArg List.length he
    simp only [List.length_append, List.length_drop] at hz hroom
    dsimp only at he hz ⊢
    unfold grade_frontier.sort_range_loop1.body
    by_cases hi : i < Vec.len batch
    · rw [ite_eq_left hi, Vec.index_slice_index]
      have hidx : i.val < batch.val.length := by scalar_tac
      step with Vec.index_usize_spec batch i hidx as ⟨item, eh⟩
      step with Vec.push_spec acc item (by omega) as ⟨out, eout⟩
      have hmax := Vec.len_ineq batch
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, enext⟩
      have hnext : next.val = i.val + 1 := by scalar_tac
      refine ⟨?_, by omega⟩
      rw [eout, hnext, List.append_assoc]
      simpa only [List.singleton_append, eh, ← List.drop_eq_getElem_cons hidx] using he
    · rw [ite_eq_right hi, WP.spec_ok]
      have hidx : batch.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le hidx, List.append_nil] at he
      exact he
  · rfl

private theorem tail_append_right_spec (start : Usize) (batch seed : Vec Proof)
    (hroom : seed.val.length + (batch.val.drop start.val).length ≤ Usize.max) :
    grade_frontier.sort_range_loop2 seed batch start ⦃ result =>
      result.val = seed.val ++ batch.val.drop start.val ⦄ := by
  simpa only [grade_frontier.sort_range_loop1, grade_frontier.sort_range_loop2,
    grade_frontier.sort_range_loop1.body, grade_frontier.sort_range_loop2.body] using
    tail_append_spec start batch seed hroom

private def restMerge (left right : Vec Proof) (l r : Usize) : List Proof :=
  (left.val.drop l.val).merge (right.val.drop r.val) gradeLE

private theorem merge_prefix_spec (left right seed : Vec Proof) (li ri : Usize)
    (hroom : seed.val.length + (restMerge left right li ri).length ≤ Usize.max) :
    grade_frontier.sort_range_loop0 seed left right li ri ⦃ result =>
      result.1.val ++ restMerge left right result.2.1 result.2.2 =
        seed.val ++ restMerge left right li ri ∧
      (left.val.length ≤ result.2.1.val ∨ right.val.length ≤ result.2.2.val) ⦄ := by
  unfold grade_frontier.sort_range_loop0
  apply loop.spec_decr_nat (fun c : Vec Proof × Usize × Usize =>
    (restMerge left right c.2.1 c.2.2).length)
    (fun c => c.1.val ++ restMerge left right c.2.1 c.2.2 = seed.val ++ restMerge left right li ri)
  · rintro ⟨acc, l, r⟩ he
    have hsize := congrArg List.length he
    simp only [List.length_append, restMerge, List.length_merge, List.length_drop] at hsize hroom
    dsimp only at he hsize ⊢
    unfold grade_frontier.sort_range_loop0.body
    by_cases hl : l < Vec.len left
    · rw [ite_eq_left hl]
      by_cases hr : r < Vec.len right
      · rw [ite_eq_left hr]
        have hlidx : l.val < left.val.length := by scalar_tac
        have hridx : r.val < right.val.length := by scalar_tac
        rw [Vec.index_slice_index]
        step with Vec.index_usize_spec left l hlidx as ⟨a, ha⟩
        step with Vec.index_usize_spec right r hridx as ⟨b, hb⟩
        have hleft : left.val.drop l.val = a :: left.val.drop (l.val + 1) := by
          rw [ha, List.drop_eq_getElem_cons hlidx]
        have hright : right.val.drop r.val = b :: right.val.drop (r.val + 1) := by
          rw [hb, List.drop_eq_getElem_cons hridx]
        by_cases hbefore : a.grade ≤ b.grade
        · rw [ite_eq_left hbefore]
          have hk : gradeLE a b := by
            have h : a.grade.val ≤ b.grade.val := by scalar_tac
            simpa [gradeLE] using h
          step with Vec.push_spec acc a (by omega) as ⟨out, hout⟩
          have hmax := Vec.len_ineq left
          step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hnext : next.val = l.val + 1 := by scalar_tac
          have hde : restMerge left right l r = a :: restMerge left right next r := by
            simp [restMerge, hleft, hright, hnext, hk]
          refine ⟨?_, ?_⟩
          · rw [hout, List.append_assoc, List.singleton_append, ← hde]
            exact he
          · rw [hde]
            simp
        · rw [ite_eq_right hbefore]
          have hk : ¬ gradeLE a b := by
            have h : ¬ a.grade.val ≤ b.grade.val := by scalar_tac
            simpa [gradeLE] using h
          step with Vec.push_spec acc b (by omega) as ⟨out, hout⟩
          have hmax := Vec.len_ineq right
          step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hnext : next.val = r.val + 1 := by scalar_tac
          have hde : restMerge left right l r = b :: restMerge left right l next := by
            simp [restMerge, hleft, hright, hnext, hk]
          refine ⟨?_, ?_⟩
          · rw [hout, List.append_assoc, List.singleton_append, ← hde]
            exact he
          · rw [hde]
            simp
      · rw [ite_eq_right hr, WP.spec_ok]
        exact ⟨he, Or.inr (by scalar_tac)⟩
    · rw [ite_eq_right hl, WP.spec_ok]
      exact ⟨he, Or.inl (by scalar_tac)⟩
  · rfl

private def segment (values : List Proof) (lo hi : Nat) : List Proof :=
  (values.drop lo).take (hi - lo)

private theorem segment_length (values : List Proof) (lo hi : Nat) (h : hi ≤ values.length) :
    (segment values lo hi).length = hi - lo := by
  unfold segment
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private theorem segment_append (values : List Proof) (lo mid hi : Nat)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    segment values lo mid ++ segment values mid hi = segment values lo hi := by
  have hh := List.take_append_drop (mid - lo) (segment values lo hi)
  unfold segment at hh ⊢
  rw [List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left (by omega : mid - lo ≤ hi - lo),
    (by omega : lo + (mid - lo) = mid), (by omega : hi - lo - (mid - lo) = hi - mid)] at hh
  exact hh

private theorem segment_single (values : List Proof) (lo hi : Nat)
    (h : hi - lo = 1) (hl : lo < values.length) :
    segment values lo hi = [values[lo]] := by
  rw [segment, h, List.drop_eq_getElem_cons hl]
  rfl

private theorem assemble_merge_spec (left right seed : Vec Proof) (l r : Usize)
    (room : seed.val.length + (restMerge left right l r).length ≤ Usize.max)
    (exhausted : left.val.length ≤ l.val ∨ right.val.length ≤ r.val) :
    (do
      let out ← grade_frontier.sort_range_loop1 seed left l
      grade_frontier.sort_range_loop2 out right r) ⦃ result =>
        result.val = seed.val ++ restMerge left right l r ⦄ := by
  have hmerge : restMerge left right l r = left.val.drop l.val ++ right.val.drop r.val := by
    rcases exhausted with hl | hr
    · simp [restMerge, List.drop_eq_nil_of_le hl]
    · simp [restMerge, List.drop_eq_nil_of_le hr]
  rw [hmerge, List.length_append] at room
  step with tail_append_spec l left seed (by omega) as ⟨partialOut, hp⟩
  have room' : partialOut.val.length + (right.val.drop r.val).length ≤ Usize.max := by
    simpa only [hp, List.length_append, Nat.add_assoc] using room
  step with tail_append_right_spec r right partialOut room' as ⟨out, ho⟩
  rw [ho, hp, hmerge, List.append_assoc]

theorem sort_range_spec (values : Slice Proof) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ values.val.length) :
    grade_frontier.sort_range values lo hi ⦃ out =>
      out.val.Perm (segment values.val lo.val hi.val) ∧
      out.val.Pairwise (fun a b => a.grade.val ≤ b.grade.val) ⦄ := by
  rw [grade_frontier.sort_range]
  step with Usize.sub_spec (x := hi) (y := lo) (by scalar_tac) as ⟨size, hsize⟩
  by_cases hone : size = 1#usize
  · rw [ite_eq_left hone]
    have hlen : hi.val - lo.val = 1 := by scalar_tac
    have hpos : lo.val < values.val.length := by omega
    step with Slice.index_usize_spec values lo hpos as ⟨item, hitem⟩
    have hr : (Vec.new Proof).val.length < Usize.max := by
      simp only [Vec.new, Vec.from_val, List.length_nil]
      have hmax := usize_max_ge
      omega
    step with Vec.push_spec (Vec.new Proof) item hr as ⟨out, hout⟩
    simp [hout, segment_single _ _ _ hlen hpos, hitem]
  · rw [ite_eq_right hone]
    by_cases htwo : size > 1#usize
    · rw [ite_eq_left htwo]
      step with Usize.div_spec size (y := 2#usize) (by decide) as ⟨half, hhalf⟩
      have hd : half.val = (hi.val - lo.val) / 2 := by scalar_tac
      step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, hmid⟩
      have hStrict₁ : lo.val < mid.val := by scalar_tac
      have hStrict₂ : mid.val < hi.val := by scalar_tac
      step with sort_range_spec values lo mid (by omega) (by omega) as ⟨left, hleft, hlSorted⟩
      step with sort_range_spec values mid hi (by omega) hhi as ⟨right, hright, hrSorted⟩
      have hL := hleft.length_eq
      have hR := hright.length_eq
      rw [segment_length _ _ _ (by omega)] at hL
      rw [segment_length _ _ _ hhi] at hR
      have hmax := Slice.length_ineq values
      have hroom : (Vec.new Proof).val.length +
          (restMerge left right 0#usize 0#usize).length ≤ Usize.max := by
        simp [restMerge, List.length_merge]
        omega
      step with merge_prefix_spec left right (Vec.new Proof) 0#usize 0#usize hroom
        as ⟨out, i, j, hmerge, hExhausted⟩
      have room' : out.val.length + (restMerge left right i j).length ≤ Usize.max := by
        rw [← List.length_append, hmerge, List.length_append]
        exact hroom
      have hready := assemble_merge_spec left right out i j room' hExhausted
      refine WP.spec_mono hready ?_
      intro result hresult
      have hresult' : result.val = left.val.merge right.val gradeLE := by
        rw [hresult, hmerge]
        simp [restMerge]
      rw [hresult']
      refine ⟨(List.merge_perm_append gradeLE).trans ?_, ?_⟩
      · rw [← segment_append values.val lo.val mid.val hi.val (by omega) (by omega)]
        exact hleft.append hright
      · simpa [gradeLE] using
          List.pairwise_merge gradeLE_trans gradeLE_total left.val right.val
            (by simpa [gradeLE] using hlSorted) (by simpa [gradeLE] using hrSorted)
    · rw [ite_eq_right htwo, WP.spec_ok]
      have hz : hi.val - lo.val = 0 := by scalar_tac
      simp [segment, hz]
termination_by hi.val - lo.val

variable {nm : Option Nat → Sym}

private theorem vec_lookup_first {s : store.Store} (chunk : Chunk) (right : List Premise)
    (h : ChunkAt nm s chunk right) :
    ∃ hh : 0 < chunk.val.length, chunk.val[0]? = some (chunk.val[0]'hh) := by
  have hl := List.Forall₂.length_eq h.entries
  have hne := h.nonempty
  cases right with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    have hidx : 0 < chunk.val.length := by simp only [List.length_cons] at hl; omega
    exact ⟨hidx, List.getElem?_eq_getElem hidx⟩

/-- Existing left premises are scheduled against one freshly retained chunk. -/
theorem advance_old_left_spec (s : store.Store) (chunks : List Chunk)
    (waiting : Queue) (rows : List LogicalRow) (left : Vec Proof) (i : Usize)
    (ls : List Premise) (right : List Premise) (stream : Usize) (chunk : Chunk)
    (first : Proof) (h : QueueAt nm s chunks waiting rows) (hs : QueueOrdered rows)
    (hl : ProofsAt nm s (left.val.drop i.val) ls)
    (hr : ChunkAt nm s chunk right) (hc : chunks[stream.val]? = some chunk)
    (hf : chunk.val[0]? = some first) :
    grade_frontier.Frontier.advance_loop1 left waiting stream first i ⦃ out =>
      ∃ next, QueueAt nm s chunks out next ∧ QueueOrdered next ∧
        (logicalPairs next).Perm ((ls ×ˢ right) ++ logicalPairs rows) ⦄ := by
  have hlength := List.Forall₂.length_eq hl
  rw [List.length_drop] at hlength
  rw [grade_frontier.Frontier.advance_loop1, loop]
  simp only [grade_frontier.Frontier.advance_loop1.body]
  cases ls with
  | nil =>
    have hi : ¬ i < Vec.len left := by simp at hlength; scalar_tac
    simp only [hi, ite_false, bind_ok, WP.spec_ok]
    exact ⟨rows, h, hs, .refl _⟩
  | cons a tail =>
    have hidx : i.val < left.val.length := by simp at hlength; omega
    have hi : i < Vec.len left := by scalar_tac
    rw [ite_eq_left hi, Vec.index_slice_index]
    rw [List.drop_eq_getElem_cons hidx] at hl
    obtain ⟨ha, htail⟩ := List.forall₂_cons.mp hl
    step with Vec.index_usize_spec left i hidx as ⟨raw, he⟩
    have ha' : ProofAt nm s raw a := by rwa [he]
    step with add_row_spec h hs raw a ha' stream chunk hc right hr first hf
      as ⟨out, next, hn, horder, hperm⟩
    have hmax := Vec.len_ineq left
    step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨j, hj⟩
    have htail' : ProofsAt nm s (left.val.drop j.val) tail := by
      rw [show j.val = i.val + 1 by scalar_tac]
      exact htail
    refine WP.spec_mono (advance_old_left_spec s chunks out next left j tail right stream chunk first
      hn horder htail' hr hc hf) ?_
    rintro final ⟨rows', hf', hord, hp'⟩
    refine ⟨rows', hf', hord, hp'.trans ((hperm.append_left _).trans ?_)⟩
    simpa only [List.product_cons, List.append_assoc] using
      List.perm_append_comm_assoc (tail ×ˢ right) (right.map (a, ·)) (logicalPairs rows)
termination_by ls.length

/-- One fresh left proof is installed against every retained chunk. -/
theorem advance_streams_spec (s : store.Store)
    (streams : Vec Chunk) (stream : Usize) (waiting : Queue) (rows : List LogicalRow)
    (raw : Proof) (fact : Premise) (rights : List (List Premise))
    (h : QueueAt nm s streams.val waiting rows) (hs : QueueOrdered rows)
    (hl : ProofAt nm s raw fact) (hr : ChunksAt nm s (streams.val.drop stream.val) rights) :
    grade_frontier.Frontier.advance_loop0_loop0 streams waiting raw stream ⦃ out =>
      ∃ next, QueueAt nm s streams.val out next ∧ QueueOrdered next ∧
        (logicalPairs next).Perm (rights.flatten.map (fact, ·) ++ logicalPairs rows) ⦄ := by
  have hlength := List.Forall₂.length_eq hr
  rw [List.length_drop] at hlength
  rw [grade_frontier.Frontier.advance_loop0_loop0, loop]
  simp only [grade_frontier.Frontier.advance_loop0_loop0.body]
  cases rights with
  | nil =>
    have hi : ¬ stream < Vec.len streams := by simp at hlength; scalar_tac
    simp only [hi, ite_false, bind_ok, WP.spec_ok]
    exact ⟨rows, h, hs, .refl _⟩
  | cons chunkMeaning tail =>
    have hidx : stream.val < streams.val.length := by simp at hlength; omega
    have hi : stream < Vec.len streams := by scalar_tac
    rw [ite_eq_left hi, Vec.index_slice_index]
    rw [List.drop_eq_getElem_cons hidx] at hr
    obtain ⟨hchunk, htail⟩ := List.forall₂_cons.mp hr
    step with Vec.index_usize_spec streams stream hidx as ⟨chunk, he⟩
    have hchunk' : ChunkAt nm s chunk chunkMeaning := by rwa [he]
    have hlookup : streams.val[stream.val]? = some chunk := by
      rw [he, List.getElem?_eq_getElem hidx]
    obtain ⟨hzero, hfirst⟩ := vec_lookup_first chunk chunkMeaning hchunk'
    have hz : (0#usize).val < chunk.val.length := by
      have h0 : (0#usize).val = 0 := by decide
      simpa only [h0] using hzero
    step with Vec.index_usize_spec chunk 0#usize hz as ⟨first, hf⟩
    have hfirst' : chunk.val[0]? = some first := by
      rw [hf]
      exact hfirst
    step with add_row_spec h hs raw fact hl stream chunk hlookup chunkMeaning hchunk' first hfirst'
      as ⟨out, next, hq, ho, hperm⟩
    have hmax := Vec.len_ineq streams
    step with Usize.add_spec (x := stream) (y := 1#usize) (by scalar_tac) as ⟨i, hi⟩
    have htail' : ChunksAt nm s (streams.val.drop i.val) tail := by
      rw [show i.val = stream.val + 1 by scalar_tac]
      exact htail
    refine WP.spec_mono (advance_streams_spec s streams i out next raw fact tail hq ho hl htail') ?_
    rintro final ⟨newRows, hrows, hsorted, hprod⟩
    refine ⟨newRows, hrows, hsorted, hprod.trans ((hperm.append_left _).trans ?_)⟩
    simpa only [List.flatten_cons, List.map_append, List.append_assoc] using
      List.perm_append_comm_assoc (tail.flatten.map (fact, ·)) (chunkMeaning.map (fact, ·)) (logicalPairs rows)
termination_by rights.length

private theorem relate_append {γ δ : Type} {rel : γ → δ → Prop}
    {av bv : List γ} {xs ys : List δ} (ha : List.Forall₂ rel av xs)
    (hb : List.Forall₂ rel bv ys) : List.Forall₂ rel (av ++ bv) (xs ++ ys) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

/-- Register each fresh left premise against the entire retained right snapshot. -/
theorem advance_fresh_left_spec (s : store.Store) (newLeft : Slice Proof)
    (left : Vec Proof) (leftMeaning fresh : List Premise)
    (streams : Vec Chunk) (rights : List (List Premise)) (wait : Queue) (rows : List LogicalRow)
    (i : Usize) (hleft : ProofsAt nm s left.val leftMeaning)
    (hfresh : ProofsAt nm s (newLeft.val.drop i.val) fresh)
    (hr : ChunksAt nm s streams.val rights)
    (hq : QueueAt nm s streams.val wait rows) (hs : QueueOrdered rows)
    (hroom : left.val.length + fresh.length ≤ Usize.max) :
    grade_frontier.Frontier.advance_loop0 newLeft left streams wait i ⦃ result =>
      ProofsAt nm s result.1.val (leftMeaning ++ fresh) ∧
      ∃ next, QueueAt nm s streams.val result.2 next ∧ QueueOrdered next ∧
        (logicalPairs next).Perm ((fresh ×ˢ rights.flatten) ++ logicalPairs rows) ⦄ := by
  have hl := List.Forall₂.length_eq hfresh
  rw [List.length_drop] at hl
  rw [grade_frontier.Frontier.advance_loop0, loop]
  simp only [grade_frontier.Frontier.advance_loop0.body]
  cases fresh with
  | nil =>
    have hi : ¬ i < Slice.len newLeft := by simp at hl; scalar_tac
    simp only [hi, ite_false, bind_ok, WP.spec_ok]
    exact ⟨by simpa using hleft, rows, hq, hs, .refl _⟩
  | cons x xs =>
    have hidx : i.val < newLeft.val.length := by simp at hl; omega
    have hi : i < Slice.len newLeft := by scalar_tac
    rw [ite_eq_left hi]
    rw [List.drop_eq_getElem_cons hidx] at hfresh
    obtain ⟨hx, hxs⟩ := List.forall₂_cons.mp hfresh
    step with Slice.index_usize_spec newLeft i hidx as ⟨raw, he⟩
    have hx' : ProofAt nm s raw x := by rwa [he]
    have hright : ChunksAt nm s (streams.val.drop (0#usize).val) rights := by
      have hz : (0#usize).val = 0 := by scalar_tac
      rwa [hz, List.drop_zero]
    step with advance_streams_spec s streams 0#usize wait rows raw x rights hq hs hx' hright
      as ⟨waiting, newRows, hwait, horder, hperm⟩
    have hspace : left.val.length < Usize.max := by simp at hroom; omega
    step with Vec.push_spec left raw hspace as ⟨left', he'⟩
    have hmax := Slice.length_ineq newLeft
    step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨j, hj⟩
    have hleft' : ProofsAt nm s left'.val (leftMeaning ++ [x]) := by
      rw [he']
      exact relate_append hleft (.cons hx' .nil)
    have hfresh' : ProofsAt nm s (newLeft.val.drop j.val) xs := by
      rw [show j.val = i.val + 1 by scalar_tac]
      exact hxs
    have hroom' : left'.val.length + xs.length ≤ Usize.max := by
      simp only [he', List.length_append, List.length_cons, List.length_nil] at hroom ⊢
      omega
    have hrec := advance_fresh_left_spec s newLeft left' (leftMeaning ++ [x]) xs streams rights
      waiting newRows j hleft' hfresh' hr hwait horder hroom'
    refine WP.spec_mono hrec ?_
    rintro out ⟨hdata, next, hnext, hors, hparts⟩
    rw [List.append_assoc, List.singleton_append] at hdata
    refine ⟨hdata, next, hnext, hors, hparts.trans ((hperm.append_left _).trans ?_)⟩
    simpa only [List.product_cons, List.append_assoc] using
      List.perm_append_comm_assoc (xs ×ˢ rights.flatten) (rights.flatten.map (x, ·)) (logicalPairs rows)
termination_by fresh.length

theorem advance_fresh_left_more_spec (s : store.Store) (newLeft : Slice Proof)
    (left : Vec Proof) (leftMeaning fresh : List Premise)
    (streams : Vec Chunk) (rights : List (List Premise)) (wait : Queue) (rows : List LogicalRow)
    (i : Usize) (hleft : ProofsAt nm s left.val leftMeaning)
    (hfresh : ProofsAt nm s (newLeft.val.drop i.val) fresh)
    (hr : ChunksAt nm s streams.val rights)
    (hq : QueueAt nm s streams.val wait rows) (hs : QueueOrdered rows)
    (hroom : left.val.length + fresh.length ≤ Usize.max) :
    grade_frontier.Frontier.advance_loop2 newLeft left streams wait i ⦃ result =>
      ProofsAt nm s result.1.val (leftMeaning ++ fresh) ∧
      ∃ next, QueueAt nm s streams.val result.2 next ∧ QueueOrdered next ∧
        (logicalPairs next).Perm ((fresh ×ˢ rights.flatten) ++ logicalPairs rows) ⦄ := by
  simpa only [grade_frontier.Frontier.advance_loop0, grade_frontier.Frontier.advance_loop2,
    grade_frontier.Frontier.advance_loop0.body, grade_frontier.Frontier.advance_loop2.body,
    grade_frontier.Frontier.advance_loop0_loop0, grade_frontier.Frontier.advance_loop2_loop0,
    grade_frontier.Frontier.advance_loop0_loop0.body, grade_frontier.Frontier.advance_loop2_loop0.body]
    using advance_fresh_left_spec s newLeft left leftMeaning fresh streams rights wait rows
      i hleft hfresh hr hq hs hroom

private theorem proof_grades {s : store.Store} {raw : List Proof} {meaning : List Premise}
    (h : ProofsAt nm s raw meaning) :
    raw.map (fun p => p.grade.val) = meaning.map RwLog.Optimized.GradeFrontier.Premise.grade := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, h.grade, ih]

theorem sort_chunk_spec {s : store.Store} (fresh : Slice Proof) (meaning : List Premise)
    (h : ProofsAt nm s fresh.val meaning) (hne : meaning ≠ []) :
    grade_frontier.sort_range fresh 0#usize fresh.len ⦃ ordered =>
      ∃ ps, ChunkAt nm s ordered ps ∧ ps.Perm meaning ⦄ := by
  have hs := sort_range_spec fresh 0#usize fresh.len (by scalar_tac) (by scalar_tac)
  refine WP.spec_mono hs ?_
  rintro ordered ⟨hraw, hsort⟩
  have hperm : ordered.val.Perm fresh.val := by
    have hz : (0#usize).val = 0 := by scalar_tac
    simpa only [segment, hz, Slice.len_val, Nat.sub_zero, List.drop_zero, List.take_length] using hraw
  obtain ⟨ps, hps, hp⟩ := List.perm_comp_forall₂ hperm h
  have hneq : ps ≠ [] := by
    intro hz
    apply hne
    subst ps
    exact hp.symm.eq_nil
  refine ⟨ps, ⟨hps, hneq, ?_⟩, hp⟩
  have hg : (ordered.val.map (fun p => p.grade.val)).Pairwise Nat.le :=
    List.pairwise_map.mpr hsort
  rw [proof_grades hps] at hg
  exact List.pairwise_map.mp hg

/-- A partial computation covers the immutable Cartesian snapshot exactly:
each recorded candidate is either already attempted or retained in a row. -/
structure FrontierAt (nm : Option Nat → Sym) (arena : store.Store)
    (raw : grade_frontier.Frontier) (cap : Nat)
    (left : List Premise) (right : List (List Premise)) (history : List Pair) : Prop where
  arenaInv : Inv arena
  leftAt : ProofsAt nm arena raw.left.val left
  rightAt : ChunksAt nm arena raw.streams.val right
  historyBound : ∀ p ∈ history, RwLog.Optimized.GradeFrontier.threshold p ≤ cap
  waitingAt : ∃ rows, QueueAt nm arena raw.streams.val raw.waiting rows ∧ QueueOrdered rows ∧
    (history ++ logicalPairs rows).Perm (left ×ˢ right.flatten) ∧
    ∀ p ∈ logicalPairs rows, cap < RwLog.Optimized.GradeFrontier.threshold p

theorem frontier_new_spec {s : store.Store} (hi : Inv s) (op : grade_frontier.Join) :
    grade_frontier.Frontier.new op ⦃ out =>
      out.op = op ∧ FrontierAt nm s out 0 [] [] [] ⦄ := by
  refine WP.spec_mono (new_spec op) ?_
  rintro out ⟨ho, hl, hr, hq⟩
  refine ⟨ho, hi, ?_, ?_, by simp, ?_⟩
  · rw [hl]
    exact .nil
  · rw [hr]
    exact .nil
  · rw [hq]
    exact ⟨[], .empty, .nil, .refl _, by simp⟩

private def cost (op : grade_frontier.Join) (nil : Sym) (p : Pair) : Nat :=
  joinCost op nil p.1.value p.2.value

/-- Space for newly admitted outcomes can be bounded by the entire admitted
product. The same product gives a conservative arena estimate. -/
def admittedCost (op : grade_frontier.Join) (nil : Sym) (cap : Nat)
    (left right : List Premise) : Nat :=
  (((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap)).map (cost op nil)).sum

private theorem queueCost_eq (op : grade_frontier.Join) (nil : Sym) (cap : Nat)
    (rows : List LogicalRow) :
    queueCost op nil cap rows = ((readyPairs cap rows).map (cost op nil)).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    change rowCost op nil cap a.left a.rights + queueCost op nil cap tail =
      ((((rowReady cap a.left a.rights).map (a.left, ·) ++ readyPairs cap tail)).map
        (cost op nil)).sum
    rw [ih, List.map_append, List.sum_append]
    simp only [rowCost, List.map_map, Function.comp_def, cost]

private theorem paired_filter {s : store.Store} {chunks : List Chunk} {raw : Queue}
    {rows : List LogicalRow} (hq : QueueAt nm s chunks raw rows) (cap : Nat)
    (history : List Pair) (left right : List Premise)
    (hpart : (history ++ logicalPairs rows).Perm (left ×ˢ right))
    (hbound : ∀ p ∈ history, RwLog.Optimized.GradeFrontier.threshold p ≤ cap) :
    (history ++ readyPairs cap rows).Perm
      ((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap)) := by
  have hhist : history.filter (RwLog.Optimized.GradeFrontier.admitted cap) = history :=
    List.filter_eq_self.mpr (fun p hp => by
      simpa [RwLog.Optimized.GradeFrontier.admitted] using hbound p hp)
  have he := hpart.filter (RwLog.Optimized.GradeFrontier.admitted cap)
  rwa [List.filter_append, hhist, ← hq.ready_filter] at he

private theorem attempts_from_empty {s : store.Store} {op : grade_frontier.Join} {cap : Nat}
    {chunks : List Chunk} {rows : List LogicalRow} {out : Queue × store.Store × Vec Attempt}
    (h : ReleasedQueue nm op cap s chunks rows (Vec.new Attempt) out) :
    AttemptsAt nm out.2.1 out.2.2.val (RwLog.Optimized.GradeFrontier.tryCandidates
      (joinOp op) (readyPairs cap rows)) := by
  obtain ⟨xs, he, hs⟩ := h.attempts
  rw [he]
  simpa only [Vec.new, Vec.from_val, List.nil_append] using hs

private theorem adapt_chunks {s s' : store.Store} {raw : List Chunk}
    {meaning : List (List Premise)} (h : ChunksAt nm s raw meaning) (he : Extends s s') :
    ChunksAt nm s' raw meaning :=
  List.Forall₂.imp (fun _ _ h => ⟨h.entries.extends he, h.nonempty, h.ordered⟩) h

private theorem pair_ids_product (left right : List Premise) :
    (left ×ˢ right).map RwLog.Optimized.GradeFrontier.candidateKey =
      (left.map RwLog.Optimized.GradeFrontier.Premise.id) ×ˢ
        (right.map RwLog.Optimized.GradeFrontier.Premise.id) := by
  induction left with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.product_cons, List.map_append, List.map_map, List.map_cons,
      RwLog.Optimized.GradeFrontier.candidateKey, Function.comp_def] at ih ⊢
    rw [ih]

private theorem product_keys_nodup {γ δ : Type} {left : List γ} {right : List δ}
    (hl : left.Nodup) (hr : right.Nodup) : (left ×ˢ right).Nodup := by
  induction left with
  | nil => exact .nil
  | cons a tail ih =>
    rw [List.product_cons, List.nodup_append']
    refine ⟨hr.map (fun _ _ h => congrArg Prod.snd h), ih hl.tail, ?_⟩
    intro p hp hq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact (List.nodup_cons.mp hl).1 (List.mem_product.mp hq).1

private theorem pair_key_nodup (left right : List Premise) (all : List Pair)
    (hl : (left.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hr : (right.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hp : all.Perm (left ×ˢ right)) :
    (all.map RwLog.Optimized.GradeFrontier.candidateKey).Nodup := by
  apply (hp.map _).nodup_iff.mpr
  rw [pair_ids_product]
  exact product_keys_nodup hl hr

private theorem pair_mem {p : Pair} {left right : List Premise} :
    p ∈ left ×ˢ right ↔ p.1 ∈ left ∧ p.2 ∈ right := by
  cases p
  exact List.mem_product

private theorem product_perm_right {γ δ : Type} (left : List γ) {a b : List δ}
    (h : a.Perm b) : left ×ˢ a ~ left ×ˢ b := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product_cons]
    exact (h.map (x, ·)).append ih

private theorem product_left_append {γ δ : Type} (a b : List γ) (right : List δ) :
    (a ++ b) ×ˢ right = a ×ˢ right ++ b ×ˢ right := by
  change (a ++ b).flatMap _ = a.flatMap _ ++ b.flatMap _
  rw [List.flatMap_append]

private theorem product_right_append {γ δ : Type} (left : List γ) (a b : List δ) :
    left ×ˢ (a ++ b) ~ left ×ˢ a ++ left ×ˢ b := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product_cons, List.map_append]
    refine (ih.append_left _).trans ?_
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := b.map (x, ·)) (l₂ := xs ×ˢ a)).append_right
        (xs ×ˢ b)).append_left (a.map (x, ·))

/-- A prepared agenda is a Cartesian partition, including pairs whose
budgets are still too high to release. -/
private structure Prepared (nm : Option Nat → Sym) (arena : store.Store)
    (raw : grade_frontier.Frontier) (op : grade_frontier.Join)
    (left right : List Premise) (history : List Pair) : Prop where
  operation : raw.op = op
  leftAt : ProofsAt nm arena raw.left.val left
  table : ∃ batches, ChunksAt nm arena raw.streams.val batches ∧ batches.flatten.Perm right
  waiting : ∃ rows, QueueAt nm arena raw.streams.val raw.waiting rows ∧ QueueOrdered rows ∧
    (history ++ logicalPairs rows).Perm (left ×ˢ right)

private theorem prep_partition (ls fresh rs extra : List Premise)
    (history pending schedule : List Pair)
    (hpart : (history ++ pending).Perm (ls ×ˢ rs))
    (hprep : schedule.Perm ((fresh ×ˢ (rs ++ extra)) ++ (ls ×ˢ extra) ++ pending)) :
    (history ++ schedule).Perm ((ls ++ fresh) ×ˢ (rs ++ extra)) := by
  rw [product_left_append]
  refine (hprep.append_left history).trans ?_
  have hs₁ := (List.perm_append_comm_assoc (fresh ×ˢ (rs ++ extra)) (ls ×ˢ extra) pending)
  have hs₂ : ((ls ×ˢ extra) ++ ((fresh ×ˢ (rs ++ extra)) ++ pending)).Perm
      (pending ++ ((ls ×ˢ extra) ++ (fresh ×ˢ (rs ++ extra)))) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := ((ls ×ˢ extra) ++ (fresh ×ˢ (rs ++ extra)))) (l₂ := pending))
  have hs₃ := (hs₁.trans hs₂).append_left history
  have hleft := hpart.append_right ((ls ×ˢ extra) ++ (fresh ×ˢ (rs ++ extra)))
  have hjoin := (product_right_append ls rs extra).symm.append_right (fresh ×ˢ (rs ++ extra))
  exact (by simpa only [List.append_assoc] using hs₃ :
    _ ~ ((history ++ pending) ++ ((ls ×ˢ extra) ++ (fresh ×ˢ (rs ++ extra))))).trans
      (hleft.trans (by simpa only [List.append_assoc] using hjoin))

private def rustPrepare (self : grade_frontier.Frontier) (newLeft newRight : Slice Proof) :
    Result grade_frontier.Frontier := do
  let empty ← core.slice.Slice.is_empty newRight
  if empty then
    let (left, waiting) ← grade_frontier.Frontier.advance_loop0 newLeft self.left self.streams
      self.waiting 0#usize
    ok { self with left, waiting }
  else
    let ordered ← grade_frontier.sort_range newRight 0#usize newRight.len
    let stream := Vec.len self.streams
    let first ← Vec.index (core.slice.index.SliceIndexUsizeSlice Proof) ordered 0#usize
    let streams ← Vec.push self.streams ordered
    let waiting ← grade_frontier.Frontier.advance_loop1 self.left self.waiting stream first 0#usize
    let (left, waiting) ← grade_frontier.Frontier.advance_loop2 newLeft self.left streams waiting 0#usize
    ok { self with left, streams, waiting }

private theorem rustPrepare_spec (s : store.Store) (self : grade_frontier.Frontier)
    (newLeft newRight : Slice Proof) (cap : Nat) (left : List Premise) (chunks : List (List Premise))
    (moreLeft moreRight : List Premise) (history : List Pair)
    (h : FrontierAt nm s self cap left chunks history)
    (hl : ProofsAt nm s newLeft.val moreLeft) (hr : ProofsAt nm s newRight.val moreRight)
    (hspaceLeft : self.left.val.length + moreLeft.length ≤ Usize.max)
    (hspaceRight : moreRight ≠ [] → self.streams.val.length < Usize.max) :
    rustPrepare self newLeft newRight ⦃ prepared =>
      Prepared nm s prepared self.op (left ++ moreLeft) (chunks.flatten ++ moreRight) history ⦄ := by
  unfold rustPrepare
  obtain ⟨rows, hqueue, hs, hpart, _⟩ := h.waitingAt
  have hzero : (0#usize).val = 0 := by decide
  have hl₀ : ProofsAt nm s (newLeft.val.drop (0#usize).val) moreLeft := by
    rwa [hzero, List.drop_zero]
  step with core.slice.Slice.is_empty_spec newRight as ⟨empty, he⟩
  by_cases hb : newRight.val.length = 0
  · have hraw : newRight.val = [] := List.length_eq_zero_iff.mp hb
    have hnone : moreRight = [] := List.forall₂_nil_left_iff.mp (hraw ▸ hr)
    have hempty : empty = true := by simpa [hb] using he
    simp only [hempty, ↓reduceIte]
    step with advance_fresh_left_spec s newLeft self.left left moreLeft self.streams chunks
      self.waiting rows 0#usize h.leftAt hl₀ h.rightAt hqueue hs hspaceLeft
      as ⟨outLeft, outQueue, hleft, nextRows, hnext, hsort, hperm⟩
    refine ⟨rfl, hleft, ⟨chunks, h.rightAt, by simp [hnone]⟩, ⟨nextRows, hnext, hsort, ?_⟩⟩
    have htemp :
        (logicalPairs nextRows).Perm ((moreLeft ×ˢ (chunks.flatten ++ moreRight)) ++
          (left ×ˢ moreRight) ++ logicalPairs rows) := by simpa [hnone] using hperm
    exact prep_partition left moreLeft chunks.flatten moreRight history (logicalPairs rows)
      (logicalPairs nextRows) hpart htemp
  · have hn : moreRight ≠ [] := by
      intro hnil
      obtain hlen := List.Forall₂.length_eq hr
      exact hb (by simpa only [hnil, List.length_nil] using hlen)
    have hempty : empty = false := by simpa [hb] using he
    simp only [hempty, Bool.false_eq_true, ite_false]
    step with sort_chunk_spec newRight moreRight hr hn as ⟨ordered, added, hchunk, hchunkPerm⟩
    obtain ⟨hindex, hfirst⟩ := vec_lookup_first ordered added hchunk
    have h0 : (0#usize).val < ordered.val.length := by rwa [hzero]
    step with Vec.index_usize_spec ordered 0#usize h0 as ⟨first, hf⟩
    have hf' : ordered.val[0]? = some first := by rw [hf]; exact hfirst
    step with Vec.push_spec self.streams ordered (hspaceRight hn) as ⟨streams, hstream⟩
    have happendAt : ChunksAt nm s streams.val (chunks ++ [added]) := by
      rw [hstream]
      exact relate_append h.rightAt (.cons hchunk .nil)
    have htable := hqueue.append_chunks [ordered]
    have htable' : QueueAt nm s streams.val self.waiting rows := by rwa [hstream]
    have hlookup : streams.val[(Vec.len self.streams).val]? = some ordered := by
      simp [hstream]
    have hleft₀ : ProofsAt nm s (self.left.val.drop (0#usize).val) left := by
      simpa only [hzero, List.drop_zero] using h.leftAt
    step with advance_old_left_spec s streams.val self.waiting rows self.left 0#usize left added
      (Vec.len self.streams) ordered first htable' hs hleft₀ hchunk hlookup hf'
      as ⟨wait, rs, hwait, hsorted, hperm⟩
    step with advance_fresh_left_more_spec s newLeft self.left left moreLeft streams
      (chunks ++ [added]) wait rs 0#usize h.leftAt hl₀ happendAt hwait hsorted hspaceLeft
      as ⟨outLeft, outQueue, hleft, nextRows, hnext, hsort, hp⟩
    have hright : (chunks ++ [added]).flatten.Perm (chunks.flatten ++ moreRight) := by
      simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using
        hchunkPerm.append_left chunks.flatten
    refine ⟨rfl, hleft, ⟨chunks ++ [added], happendAt, hright⟩, ⟨nextRows, hnext, hsort, ?_⟩⟩
    have hab := (product_perm_right moreLeft hright).append (product_perm_right left hchunkPerm)
    have hprod := (hp.trans (hperm.append_left _)).trans
      (by simpa only [List.append_assoc] using hab.append_right (logicalPairs rows))
    exact prep_partition left moreLeft chunks.flatten moreRight history (logicalPairs rows)
      (logicalPairs nextRows) hpart (by simpa only [List.append_assoc] using hprod)

private def resumePrepared (self : grade_frontier.Frontier) (s : store.Store)
    (cap : Usize) : Result ((Vec Attempt × grade_frontier.Frontier) × store.Store) := do
  let (waiting, arena, attempts) ← grade_frontier.release s self.op cap self.waiting
    self.streams.deref (Vec.new Attempt)
  ok ((attempts, { self with waiting }), arena)

private theorem advance_prepare_release (self : grade_frontier.Frontier)
    (s : store.Store) (cap : Usize) (newLeft newRight : Slice Proof) :
    grade_frontier.Frontier.advance self s cap newLeft newRight = (do
      let prepared ← rustPrepare self newLeft newRight
      resumePrepared prepared s cap) := by
  unfold grade_frontier.Frontier.advance rustPrepare resumePrepared
  rw [Aeneas.Std.bind_assoc]
  congr 1
  funext empty
  cases empty
  · simp only [Bool.false_eq_true, ite_false, Aeneas.Std.bind_assoc]
    congr 1
    funext ordered
    congr 1
    funext first
    congr 1
    funext streams
    congr 1
    funext waiting
    congr 1
    funext result
    rcases result with ⟨left, rows⟩
    change _ = Aeneas.Std.bind (ok (⟨self.op, left, streams, rows⟩ : grade_frontier.Frontier)) _
    rw [Aeneas.Std.bind_ok]
    rfl
  · simp only [ite_true, Aeneas.Std.bind_assoc]
    congr 1
    funext result
    rcases result with ⟨left, rows⟩
    change _ = Aeneas.Std.bind (ok (⟨self.op, left, self.streams, rows⟩ : grade_frontier.Frontier)) _
    rw [Aeneas.Std.bind_ok]
    rfl

/-- The public transition adds only distinct, exactly justified candidate
attempts. The accumulated prior and new candidate keys are precisely the
Cartesian product admitted by the new budget. -/
structure Advanced (nm : Option Nat → Sym) (original : store.Store) (op : grade_frontier.Join)
    (cap : Nat) (left right : List Premise) (history : List Pair)
    (result : (Vec Attempt × grade_frontier.Frontier) × store.Store) : Prop where
  arenaExtends : Extends original result.2
  operation : result.1.2.op = op
  state : ∃ chunks fresh, chunks.flatten.Perm right ∧
    FrontierAt nm result.2 result.1.2 cap left chunks (history ++ fresh) ∧
    AttemptsAt nm result.2 result.1.1.val
      (RwLog.Optimized.GradeFrontier.tryCandidates (joinOp op) fresh) ∧
    ((history ++ fresh).map RwLog.Optimized.GradeFrontier.candidateKey).Nodup ∧
    (∀ p, p ∈ fresh ↔ p.1 ∈ left ∧ p.2 ∈ right ∧
      RwLog.Optimized.GradeFrontier.threshold p ≤ cap ∧ p ∉ history) ∧
    (history ++ fresh).Perm ((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap))
  ticks : result.2.ticks.val ≤ original.ticks.val + admittedCost op (nm none) cap left right

/-- Failed operations occupy one entry just as successful operations do. -/
theorem Advanced.attempt_count {s : store.Store} {op : grade_frontier.Join} {cap : Nat}
    {left right : List Premise} {history : List Pair}
    {out : (Vec Attempt × grade_frontier.Frontier) × store.Store}
    (h : Advanced nm s op cap left right history out) :
    out.1.1.val.length =
      ((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap)).length - history.length := by
  obtain ⟨chunks, fresh, _, _, attempts, _, _, exactPairs⟩ := h.state
  have hl := exactPairs.length_eq
  have ha := List.Forall₂.length_eq attempts
  simp only [List.length_append] at hl
  simp only [RwLog.Optimized.GradeFrontier.tryCandidates, List.length_map] at ha
  omega

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem resume_prepared_spec (hnm : Function.Injective nm)
    (f : grade_frontier.Frontier) (s : store.Store) (op : grade_frontier.Join) (cap : Usize)
    (left right : List Premise) (history : List Pair) (hi : Inv s)
    (prepared : Prepared nm s f op left right history)
    (hbudget : ∀ p ∈ history, RwLog.Optimized.GradeFrontier.threshold p ≤ cap.val)
    (hleft : (left.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hright : (right.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hroom : Room s (admittedCost op (nm none) cap.val left right))
    (hcapacity : ((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap.val)).length ≤ Usize.max) :
    resumePrepared f s cap ⦃ out => Advanced nm s op cap.val left right history out ⦄ := by
  unfold resumePrepared
  rw [prepared.operation]
  obtain ⟨batches, hchunks, hrightBatches⟩ := prepared.table
  obtain ⟨rows, hqueue, hsorted, hpartition⟩ := prepared.waiting
  have hq : QueueAt nm s f.streams.deref.val f.waiting rows := by
    simpa [Vec.deref] using hqueue
  have hfilter := paired_filter hqueue cap.val history left right hpartition hbudget
  have hroomQueue : Room s (queueCost op (nm none) cap.val rows) := by
    apply hroom.mono
    have he := sum_perm (hfilter.map (cost op (nm none)))
    rw [List.map_append, List.sum_append, ← queueCost_eq] at he
    unfold admittedCost
    omega
  have hspaceQueue : (Vec.new Attempt).val.length + (readyPairs cap.val rows).length ≤ Usize.max := by
    have he := hfilter.length_eq
    simp only [Vec.new, Vec.from_val, List.length_nil, Nat.zero_add]
    rw [List.length_append] at he
    omega
  step with release_spec hnm op cap s f.streams.deref f.waiting rows (Vec.new Attempt) hi hq hsorted
    hspaceQueue hroomQueue as ⟨waiting, after, attempts, hrelease⟩
  obtain ⟨nextRows, hnext, hnextSorted, hnextPerm⟩ := hrelease.pending
  have hnext' : QueueAt nm after f.streams.val waiting nextRows := by
    simpa [Vec.deref] using hnext
  let fresh := readyPairs cap.val rows
  have hrest : (fresh ++ waitingPairs cap.val rows).Perm (logicalPairs rows) := by
    rw [show fresh = readyPairs cap.val rows by rfl, hq.ready_filter, hq.waiting_filter]
    exact List.filter_append_perm _ _
  have hnewpart : ((history ++ fresh) ++ logicalPairs nextRows).Perm (left ×ˢ batches.flatten) := by
    refine List.Perm.trans ?_ (product_perm_right left hrightBatches.symm)
    have hs := (((hnextPerm.append_left fresh).trans hrest).append_left history).trans hpartition
    simpa only [List.append_assoc] using hs
  have hnewWaiting : ∀ p ∈ logicalPairs nextRows, cap.val < RwLog.Optimized.GradeFrontier.threshold p := by
    intro p hp
    have hm := hnextPerm.mem_iff.mp hp
    rw [hq.waiting_filter] at hm
    have ht : (!RwLog.Optimized.GradeFrontier.admitted cap.val p) = true := (List.mem_filter.mp hm).2
    apply Nat.lt_of_not_ge
    intro hh
    simp [RwLog.Optimized.GradeFrontier.admitted, hh] at ht
  have hnewHistory : ∀ p ∈ history ++ fresh, RwLog.Optimized.GradeFrontier.threshold p ≤ cap.val := by
    intro p hp
    have hm := hfilter.mem_iff.mp hp
    simpa only [RwLog.Optimized.GradeFrontier.admitted, decide_eq_true_eq] using
      (List.mem_filter.mp hm).2
  have holdKeys := pair_key_nodup left right _ hleft hright hpartition
  have hhistNew : history ++ fresh <+ history ++ logicalPairs rows := by
    change history ++ readyPairs cap.val rows <+ _
    rw [hq.ready_filter]
    exact List.filter_sublist.append_left _
  have hids := holdKeys.sublist (hhistNew.map RwLog.Optimized.GradeFrontier.candidateKey)
  have hnew : ∀ p, p ∈ fresh ↔ p.1 ∈ left ∧ p.2 ∈ right ∧
      RwLog.Optimized.GradeFrontier.threshold p ≤ cap.val ∧ p ∉ history := by
    intro p
    constructor
    · intro hp
      have hacc : p ∈ history ++ fresh := List.mem_append_right _ hp
      have ⟨hmem, hcap⟩ := List.mem_filter.mp (hfilter.mem_iff.mp hacc)
      have ⟨hl, hr⟩ := pair_mem.mp hmem
      refine ⟨hl, hr, ?_, ?_⟩
      · simpa only [RwLog.Optimized.GradeFrontier.admitted, decide_eq_true_eq] using hcap
      · have hdup : ((history.map RwLog.Optimized.GradeFrontier.candidateKey) ++
          (fresh.map RwLog.Optimized.GradeFrontier.candidateKey)).Nodup := by
          simpa only [List.map_append] using hids
        intro hprev
        exact (List.nodup_append'.mp hdup).2.2 (List.mem_map_of_mem hprev) (List.mem_map_of_mem hp)
    · rintro ⟨hl, hr, hcap, hprev⟩
      have hm : p ∈ (left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted cap.val) :=
        List.mem_filter.mpr ⟨pair_mem.mpr ⟨hl, hr⟩, by
          simpa only [RwLog.Optimized.GradeFrontier.admitted, decide_eq_true_eq] using hcap⟩
      exact (List.mem_append.mp (hfilter.mem_iff.mpr hm)).resolve_left hprev
  refine ⟨hrelease.extendsArena, rfl, ?_, ?_⟩
  · refine ⟨batches, fresh, hrightBatches, ?_, attempts_from_empty hrelease, hids, hnew, hfilter⟩
    refine ⟨hrelease.inv, prepared.leftAt.extends hrelease.extendsArena,
      adapt_chunks hchunks hrelease.extendsArena, hnewHistory,
      nextRows, hnext', hnextSorted, hnewpart, hnewWaiting⟩
  · change after.ticks.val ≤ s.ticks.val + admittedCost op (nm none) cap.val left right
    have ht := hrelease.ticks
    change after.ticks.val ≤ s.ticks.val + queueCost op (nm none) cap.val rows at ht
    have he := sum_perm (hfilter.map (cost op (nm none)))
    rw [List.map_append, List.sum_append, ← queueCost_eq] at he
    unfold admittedCost
    omega

/-- Rust advances an existing exact proof frontier under a larger budget,
using the same immutable snapshots and returning each new attempted join once. -/
theorem frontier_advance_spec (hnm : Function.Injective nm) (f : grade_frontier.Frontier)
    (s : store.Store) (cap : Usize) (newLeft newRight : Slice Proof) (previous : Nat)
    (left : List Premise) (right : List (List Premise)) (freshLeft freshRight : List Premise)
    (history : List Pair) (h : FrontierAt nm s f previous left right history)
    (hcap : previous ≤ cap.val)
    (hl : ProofsAt nm s newLeft.val freshLeft) (hr : ProofsAt nm s newRight.val freshRight)
    (hleft : ((left ++ freshLeft).map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hright : ((right.flatten ++ freshRight).map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hspaceLeft : f.left.val.length + freshLeft.length ≤ Usize.max)
    (hspaceRight : freshRight ≠ [] → f.streams.val.length < Usize.max)
    (hroom : Room s (admittedCost f.op (nm none) cap.val (left ++ freshLeft) (right.flatten ++ freshRight)))
    (hcapacity : (((left ++ freshLeft) ×ˢ (right.flatten ++ freshRight)).filter
      (RwLog.Optimized.GradeFrontier.admitted cap.val)).length ≤ Usize.max) :
    grade_frontier.Frontier.advance f s cap newLeft newRight ⦃ out =>
      Advanced nm s f.op cap.val (left ++ freshLeft) (right.flatten ++ freshRight) history out ⦄ := by
  rw [advance_prepare_release]
  step with rustPrepare_spec s f newLeft newRight previous left right freshLeft freshRight history h hl hr
    hspaceLeft hspaceRight as ⟨prepared, hp⟩
  exact resume_prepared_spec hnm prepared s f.op cap (left ++ freshLeft) (right.flatten ++ freshRight)
    history h.arenaInv hp (fun p hm => (h.historyBound p hm).trans hcap) hleft hright hroom hcapacity

end RwLogVerified.GradeFrontier
