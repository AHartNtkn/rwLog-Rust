import RwLogVerified.CanonicalMap.Lookup

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (compareGround)
open RwLog.Optimized.GroundCanonicalMaps.Map
  (unionRows unionRows_cons unionRows_nil_left unionRows_nil_right
    intersectionRows intersectionRows_cons intersectionRows_nil_left intersectionRows_nil_right)

namespace RwLogVerified.CanonicalMap

def MergeCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store) (expected : List Pair) :
    core.result.Result (Vec canonical_map.Entry) canonical_map.Error → Prop
  | .Ok rows => RowsAt nm ranks arena.nodes.val rows.val expected
  | .Err error => error = .CapacityLimit

private structure MergeState (mergeRows : List Pair → List Pair → List Pair) (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena : store.Store) (left right : List Pair) (limits : canonical_map.Limits) (fuel : Usize)
    (state : store.Store × Usize × Vec canonical_map.Entry × Usize × Usize) : Prop where
  budget : Budget arena state.1 fuel state.2.1
  bound : state.2.2.1.val.length ≤ limits.rows.val
  left_le : state.2.2.2.1.val ≤ left.length
  right_le : state.2.2.2.2.val ≤ right.length
  merged : ∃ doneRows, RowsAt nm ranks arena.nodes.val state.2.2.1.val doneRows ∧
    doneRows ++ mergeRows (left.drop state.2.2.2.1.val) (right.drop state.2.2.2.2.val) =
      mergeRows left right

private def pending (left right : List Pair)
    (state : store.Store × Usize × Vec canonical_map.Entry × Usize × Usize) : Nat :=
  (left.length - state.2.2.2.1.val) + (right.length - state.2.2.2.2.val)

private theorem sorted_left_cell (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (entries : Slice canonical_map.Entry) (pairs : List Pair) (index : Usize)
    (hrows : RowsAt nm ranks arena.nodes.val entries.val pairs)
    (h : index.val < entries.val.length) :
    Slice.index_usize entries index ⦃ row =>
      ∃ pair, EntryAt nm ranks arena.nodes.val row pair ∧
        pairs.drop index.val = pair :: pairs.drop (index.val + 1) ⦄ := by
  have hpair : index.val < pairs.length := hrows.length_eq ▸ h
  step with Slice.index_usize_spec entries index h as ⟨row, hrow⟩
  refine ⟨pairs[index.val], ?_, List.drop_eq_getElem_cons hpair⟩
  simpa only [List.get_eq_getElem, ← hrow] using hrows.get h hpair

private theorem merge_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (lmodel rmodel : List Pair)
    (limits : canonical_map.Limits) (fuel : Usize)
    (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hleft : RowsAt nm ranks arena.nodes.val left.val lmodel)
    (hright : RowsAt nm ranks arena.nodes.val right.val rmodel) :
    canonical_map.merge_rows_loop arena left right ranks limits fuel
      (Vec.new canonical_map.Entry) 0#usize 0#usize ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (unionRows lmodel rmodel) out ∧
        match out with
        | .Ok rows => rows.val.length ≤ limits.rows.val
        | .Err _ => True ⦄ := by
  have hllen := hleft.length_eq
  have hrlen := hright.length_eq
  unfold canonical_map.merge_rows_loop
  apply loop.spec_decr_nat (pending lmodel rmodel) (MergeState unionRows nm ranks arena lmodel rmodel limits fuel)
  · rintro ⟨s, f, rows, l, r⟩ ⟨hb, hbound, hl, hr, finished, hprefix, hrest⟩
    unfold canonical_map.merge_rows_loop.body
    dsimp only at hb hbound hl hr hprefix hrest ⊢
    split
    · rename_i hsome
      split
      · rw [WP.spec_ok]
        exact ⟨hb, rfl, trivial⟩
      · rename_i hfull
        have hpush : rows.val.length < Usize.max := by scalar_tac
        have hnotfull : rows.val.length + 1 ≤ limits.rows.val := by scalar_tac
        have advance (s' : store.Store) (f' : Usize) (l' r' : Usize)
            (out : Vec canonical_map.Entry) (row : canonical_map.Entry) (pair : Pair)
            (hb' : Budget arena s' fuel f') (hout : out.val = rows.val ++ [row])
            (hat : EntryAt nm ranks arena.nodes.val row pair)
            (hl' : l'.val ≤ lmodel.length) (hr' : r'.val ≤ rmodel.length)
            (hpending : pending lmodel rmodel (s', f', out, l', r') <
              pending lmodel rmodel (s, f, rows, l, r))
            (hunion : unionRows (lmodel.drop l.val) (rmodel.drop r.val) =
              pair :: unionRows (lmodel.drop l'.val) (rmodel.drop r'.val)) :
            MergeState unionRows nm ranks arena lmodel rmodel limits fuel (s', f', out, l', r') ∧
              pending lmodel rmodel (s', f', out, l', r') < pending lmodel rmodel (s, f, rows, l, r) := by
          refine ⟨⟨hb', ?_, hl', hr', finished ++ [pair], ?_, ?_⟩, hpending⟩
          · simpa [hout] using hnotfull
          · rw [hout]
            exact List.rel_append hprefix (.cons hat .nil)
          · dsimp only
            rw [List.append_assoc]
            exact (congrArg (finished ++ ·) hunion).symm.trans hrest
        split
        · rename_i hdoneL
          have hlend : l.val = lmodel.length := by scalar_tac
          have hrlt : r.val < right.val.length := by scalar_tac
          step with sorted_left_cell nm ranks arena right rmodel r hright hrlt
            as ⟨row, pair, hat, hsuffix⟩
          step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hinc⟩
          have hval : r'.val = r.val + 1 := by scalar_tac
          step with Vec.push_spec rows row hpush as ⟨out, hout⟩
          apply advance s f l r' out row pair hb hout hat hl (by omega)
            (by simp only [pending, hval]; omega)
          rw [hlend, List.drop_length, unionRows_nil_left, unionRows_nil_left, hval]
          exact hsuffix
        · rename_i hsomeL
          have hllt : l.val < left.val.length := by scalar_tac
          split
          · rename_i hdoneR
            have hrend : r.val = rmodel.length := by scalar_tac
            step with sorted_left_cell nm ranks arena left lmodel l hleft hllt
              as ⟨row, pair, hat, hsuffix⟩
            step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hinc⟩
            have hval : l'.val = l.val + 1 := by scalar_tac
            step with Vec.push_spec rows row hpush as ⟨out, hout⟩
            apply advance s f l' r out row pair hb hout hat (by omega) hr
              (by simp only [pending, hval]; omega)
            rw [hrend, List.drop_length, unionRows_nil_right, unionRows_nil_right, hval]
            exact hsuffix
          · rename_i hsomeR
            have hrlt : r.val < right.val.length := by scalar_tac
            step with sorted_left_cell nm ranks arena left lmodel l hleft hllt
              as ⟨lrow, a, ha, hls⟩
            step with sorted_left_cell nm ranks arena right rmodel r hright hrlt
              as ⟨rrow, b, hbRow, hrs⟩
            step with compare_spec ranks hname s lrow.key rrow.key limits.depth f hb.inv (hb.room hroom)
              (ha.1.rebase hb) (hbRow.1.rebase hb) as ⟨comp, s', f', hbudget, hcmp⟩
            have hb' := hb.trans hbudget
            cases comp with
            | Err error =>
              have he : error = .CapacityLimit := hcmp
              subst error
              simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
              exact ⟨hb', rfl, trivial⟩
            | Ok ord =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              change order ord = compareGround a.1 b.1 at hcmp
              have heq := unionRows_cons a b (lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))
              change unionRows (a :: lmodel.drop (l.val + 1)) (b :: rmodel.drop (r.val + 1)) =
                (match compareGround a.1 b.1 with
                | .lt => a :: unionRows (lmodel.drop (l.val + 1)) (b :: rmodel.drop (r.val + 1))
                | .eq => b :: unionRows (lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))
                | .gt => b :: unionRows (a :: lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))) at heq
              cases ord with
              | Less =>
                step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hinc⟩
                have hval : l'.val = l.val + 1 := by scalar_tac
                step with Vec.push_spec rows lrow hpush as ⟨out, hout⟩
                apply advance s' f' l' r out lrow a hb' hout ha (by omega) hr
                  (by simp only [pending, hval]; omega)
                rw [hval, hls, hrs, heq, ← hcmp]
                rfl
              | Equal =>
                step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hincL⟩
                step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hincR⟩
                have hvalL : l'.val = l.val + 1 := by scalar_tac
                have hvalR : r'.val = r.val + 1 := by scalar_tac
                step with Vec.push_spec rows rrow hpush as ⟨out, hout⟩
                apply advance s' f' l' r' out rrow b hb' hout hbRow (by omega) (by omega)
                  (by simp only [pending, hvalL, hvalR]; omega)
                rw [hvalL, hvalR, hls, hrs, heq, ← hcmp]
                rfl
              | Greater =>
                step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hinc⟩
                have hval : r'.val = r.val + 1 := by scalar_tac
                step with Vec.push_spec rows rrow hpush as ⟨out, hout⟩
                apply advance s' f' l r' out rrow b hb' hout hbRow hl (by omega)
                  (by simp only [pending, hval]; omega)
                rw [hval, hls, hrs, heq, ← hcmp]
                rfl
    · rename_i hdone
      have hlend : l.val = lmodel.length := by scalar_tac
      have hrend : r.val = rmodel.length := by scalar_tac
      rw [hlend, hrend, List.drop_length, List.drop_length, unionRows_nil_left, List.append_nil] at hrest
      rw [WP.spec_ok]
      exact ⟨hb, hrest ▸ hprefix, hbound⟩
  · exact ⟨Budget.refl arena fuel hinv, by simp, by simp, by simp, [], .nil, by simp⟩

/-- The checked merge keeps the output within its row capacity. -/
theorem merge_rows_bounded_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry)
    (lmodel rmodel : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm)
    (limits : canonical_map.Limits) (fuel : Usize)
    (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hleft : RowsAt nm ranks arena.nodes.val left.val lmodel.rows)
    (hright : RowsAt nm ranks arena.nodes.val right.val rmodel.rows) :
    canonical_map.merge_rows arena left right ranks limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (lmodel.union rmodel).rows out ∧
        match out with
        | .Ok rows => rows.val.length ≤ limits.rows.val
        | .Err _ => True ⦄ :=
  merge_loop_spec nm ranks arena left right lmodel.rows rmodel.rows limits fuel
    hname hinv hroom hcap hleft hright

/-- One pass of the checked native merge reads only its two input slices and
returns exactly the ordered rows of the right-biased Lean union. -/
theorem merge_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry)
    (lmodel rmodel : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm)
    (limits : canonical_map.Limits) (fuel : Usize)
    (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hleft : RowsAt nm ranks arena.nodes.val left.val lmodel.rows)
    (hright : RowsAt nm ranks arena.nodes.val right.val rmodel.rows) :
    canonical_map.merge_rows arena left right ranks limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (lmodel.union rmodel).rows out ⦄ := by
  refine WP.spec_mono (merge_rows_bounded_spec nm ranks arena left right lmodel rmodel limits fuel
    hname hinv hroom hcap hleft hright) ?_
  rintro ⟨_, _, _⟩ ⟨hb, hm, _⟩
  exact ⟨hb, hm⟩

private theorem intersect_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (lmodel rmodel : List Pair)
    (limits : canonical_map.Limits) (fuel : Usize)
    (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hleft : RowsAt nm ranks arena.nodes.val left.val lmodel)
    (hright : RowsAt nm ranks arena.nodes.val right.val rmodel) :
    canonical_map.intersect_rows_loop arena left right ranks limits fuel
      (Vec.new canonical_map.Entry) 0#usize 0#usize ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (intersectionRows lmodel rmodel) out ⦄ := by
  have hllen := hleft.length_eq
  have hrlen := hright.length_eq
  unfold canonical_map.intersect_rows_loop
  apply loop.spec_decr_nat (pending lmodel rmodel)
    (MergeState intersectionRows nm ranks arena lmodel rmodel limits fuel)
  · rintro ⟨s, f, rows, l, r⟩ ⟨hb, hbound, hl, hr, finished, hprefix, hrest⟩
    unfold canonical_map.intersect_rows_loop.body
    dsimp only at hb hbound hl hr hprefix hrest ⊢
    have doneRows (empty : intersectionRows (lmodel.drop l.val) (rmodel.drop r.val) = []) :
        RowsAt nm ranks arena.nodes.val rows.val (intersectionRows lmodel rmodel) := by
      rw [empty, List.append_nil] at hrest
      exact hrest ▸ hprefix
    split
    · have hllt : l.val < left.val.length := by scalar_tac
      split
      · have hrlt : r.val < right.val.length := by scalar_tac
        step with sorted_left_cell nm ranks arena left lmodel l hleft hllt as ⟨lrow, a, ha, hls⟩
        step with sorted_left_cell nm ranks arena right rmodel r hright hrlt as ⟨rrow, b, hbRow, hrs⟩
        step with compare_spec ranks hname s lrow.key rrow.key limits.depth f hb.inv (hb.room hroom)
          (ha.1.rebase hb) (hbRow.1.rebase hb) as ⟨comp, s', f', hbudget, hcmp⟩
        have hb' := hb.trans hbudget
        cases comp with
        | Err error =>
          have he : error = .CapacityLimit := hcmp
          subst error
          simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
          exact ⟨hb', rfl⟩
        | Ok ord =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          change order ord = compareGround a.1 b.1 at hcmp
          have heq := intersectionRows_cons a b (lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))
          change intersectionRows (a :: lmodel.drop (l.val + 1)) (b :: rmodel.drop (r.val + 1)) =
            (match compareGround a.1 b.1 with
            | .lt => intersectionRows (lmodel.drop (l.val + 1)) (b :: rmodel.drop (r.val + 1))
            | .eq => b :: intersectionRows (lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))
            | .gt => intersectionRows (a :: lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))) at heq
          have skip (l' r' : Usize) (hl' : l'.val ≤ lmodel.length) (hr' : r'.val ≤ rmodel.length)
              (hmove : pending lmodel rmodel (s', f', rows, l', r') <
                pending lmodel rmodel (s, f, rows, l, r))
              (he : intersectionRows (lmodel.drop l.val) (rmodel.drop r.val) =
                intersectionRows (lmodel.drop l'.val) (rmodel.drop r'.val)) :
              MergeState intersectionRows nm ranks arena lmodel rmodel limits fuel (s', f', rows, l', r') ∧
              pending lmodel rmodel (s', f', rows, l', r') < pending lmodel rmodel (s, f, rows, l, r) :=
            ⟨⟨hb', hbound, hl', hr', finished, hprefix, (congrArg (finished ++ ·) he).symm.trans hrest⟩, hmove⟩
          cases ord with
          | Less =>
            step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hinc⟩
            have hval : l'.val = l.val + 1 := by scalar_tac
            apply skip l' r (by omega) hr (by simp only [pending, hval]; omega)
            rw [hval, hls, hrs, heq, ← hcmp]
            rfl
          | Equal =>
            dsimp only
            split
            · rw [WP.spec_ok]
              exact ⟨hb', rfl⟩
            · have hpush : rows.val.length < Usize.max := by scalar_tac
              have hnotfull : rows.val.length + 1 ≤ limits.rows.val := by scalar_tac
              step with Vec.push_spec rows rrow hpush as ⟨out, hout⟩
              step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hincL⟩
              step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hincR⟩
              have hvalL : l'.val = l.val + 1 := by scalar_tac
              have hvalR : r'.val = r.val + 1 := by scalar_tac
              have hl' : l'.val ≤ lmodel.length := by omega
              have hr' : r'.val ≤ rmodel.length := by omega
              refine ⟨⟨hb', by simpa [hout] using hnotfull, hl', hr',
                finished ++ [b], ?_, ?_⟩, by simp only [pending, hvalL, hvalR]; omega⟩
              · rw [hout]
                exact List.rel_append hprefix (.cons hbRow .nil)
              · have he : intersectionRows (lmodel.drop l.val) (rmodel.drop r.val) =
                    b :: intersectionRows (lmodel.drop l'.val) (rmodel.drop r'.val) := by
                  rw [hvalL, hvalR, hls, hrs, heq, ← hcmp]
                  rfl
                dsimp only
                rw [List.append_assoc]
                exact (congrArg (finished ++ ·) he).symm.trans hrest
          | Greater =>
            step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hinc⟩
            have hval : r'.val = r.val + 1 := by scalar_tac
            apply skip l r' hl (by omega) (by simp only [pending, hval]; omega)
            rw [hval, hls, hrs, heq, ← hcmp]
            rfl
      · have hrend : r.val = rmodel.length := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨hb, doneRows (by rw [hrend, List.drop_length, intersectionRows_nil_right])⟩
    · have hlend : l.val = lmodel.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hb, doneRows (by rw [hlend, List.drop_length, intersectionRows_nil_left])⟩
  · exact ⟨Budget.refl arena fuel hinv, by simp, by simp, by simp, [], .nil, by simp⟩

/-- The native intersection keeps precisely the shared keys, with right-hand payloads. -/
theorem intersect_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry)
    (lmodel rmodel : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm)
    (limits : canonical_map.Limits) (fuel : Usize)
    (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hleft : RowsAt nm ranks arena.nodes.val left.val lmodel.rows)
    (hright : RowsAt nm ranks arena.nodes.val right.val rmodel.rows) :
    canonical_map.intersect_rows arena left right ranks limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (lmodel.intersection rmodel).rows out ⦄ :=
  intersect_loop_spec nm ranks arena left right lmodel.rows rmodel.rows limits fuel
    hname hinv hroom hcap hleft hright

end RwLogVerified.CanonicalMap
