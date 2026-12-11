import RwLogVerified.CanonicalMap.Union
import RwLogVerified.FinitePlanHelpers

/-! # Exact native edits of canonical ground maps -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (mapCodec)

namespace RwLogVerified.CanonicalMap

private abbrev GroundMap := RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm

private theorem key_id_eq {nm : Option Nat → Sym} {ranks : Slice U32} {arena : store.Store}
    {i j : Nat} {a b : GTerm} (hnames : RankedSymbols nm ranks) (hi : Inv arena)
    (ha : RankedAt nm ranks arena.nodes.val i a) (hb : RankedAt nm ranks arena.nodes.val j b) :
    i = j ↔ a = b := by
  constructor
  · intro ids
    exact FinitePlan.groundPattern_injective (ha.repr.unique (ids ▸ hb.repr))
  · intro terms
    subst b
    exact Repr.inj hnames.injective hi.nodesOK ha.repr hb.repr

private theorem delete_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (key : store.TermId) (model : GroundMap) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena rows.val.length)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val model.rows)
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_map.delete_rows_loop arena rows key rows.len (Vec.new canonical_map.Entry) 0#usize ⦃ s out =>
      Inv s ∧ s.nodes.val = arena.nodes.val ∧ s.ticks.val = arena.ticks.val + rows.val.length ∧
        RowsAt nm ranks arena.nodes.val out.val (model.delete wanted).rows ∧ out.val.length ≤ rows.val.length ⦄ := by
  let keep : Pair → Bool := fun pair => pair.1 != wanted
  let count := rows.val.length
  have hlen := hrows.length_eq
  unfold canonical_map.delete_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × Vec canonical_map.Entry × Usize => count - state.2.2.val)
    (fun state => state.2.2.val ≤ count ∧ Inv state.1 ∧ state.1.nodes.val = arena.nodes.val ∧
      state.1.ticks.val = arena.ticks.val + state.2.2.val ∧
      RowsAt nm ranks arena.nodes.val state.2.1.val ((model.rows.take state.2.2.val).filter keep))
  · rintro ⟨s, retained, index⟩ ⟨hindex, hs, hnodes, hticks, hfiltered⟩
    unfold canonical_map.delete_rows_loop.body
    dsimp only at hindex hs hnodes hticks hfiltered ⊢
    split
    · have hraw : index.val < rows.val.length := by scalar_tac
      have hmodel : index.val < model.rows.length := hlen ▸ hraw
      step with Slice.index_usize_spec rows index hraw as ⟨row, hrow⟩
      let pair := model.rows[index.val]
      have hp : EntryAt nm ranks arena.nodes.val row pair := by
        simpa only [List.get_eq_getElem, ← hrow] using hrows.get hraw hmodel
      have hroom₁ : Room s 1 := (hroom.next hticks.le hraw.le).mono (by omega)
      step with same_spec s row.key key hs hroom₁ as ⟨same, next, hsame, hstep⟩
      have hmatch : same = true ↔ pair.1 = wanted := by
        rw [hsame, decide_eq_true_eq]
        exact key_id_eq hnames hi hp.1 hkey
      have filterNext (later : Usize) (hinc : later.val = index.val + 1) :
          (model.rows.take later.val).filter keep =
            (model.rows.take index.val).filter keep ++ [pair].filter keep := by
        rw [hinc, List.take_succ_eq_append_getElem hmodel, List.filter_append]
      have advance (out : Vec canonical_map.Entry) (later : Usize) (hinc : later.val = index.val + 1)
          (hout : RowsAt nm ranks arena.nodes.val out.val ((model.rows.take later.val).filter keep)) :
          later.val ≤ count ∧ Inv next ∧ next.nodes.val = arena.nodes.val ∧
            next.ticks.val = arena.ticks.val + later.val ∧
            RowsAt nm ranks arena.nodes.val out.val ((model.rows.take later.val).filter keep) ∧
            count - later.val < count - index.val := by
        have hlt : index.val < count := hraw
        have ht := hstep.ticks
        exact ⟨by omega, hstep.inv, hstep.nodes.trans hnodes, by omega, hout, by omega⟩
      by_cases he : same = true
      · rw [ite_eq_left he, bind_ok]
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
        have hinc : later.val = index.val + 1 := by scalar_tac
        apply advance retained later hinc
        rw [filterNext later hinc]
        simpa [keep, hmatch.mp he] using hfiltered
      · rw [ite_eq_right he]
        have hlenOut : retained.val.length ≤ index.val := by
          rw [hfiltered.length_eq]
          exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
        have hspace : retained.val.length < Usize.max :=
          (hlenOut.trans_lt hraw).trans_le rows.property
        step with Vec.push_spec retained row hspace as ⟨out, hout⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
        have hinc : later.val = index.val + 1 := by scalar_tac
        apply advance out later hinc
        rw [hout, filterNext later hinc]
        have hpne : pair.1 ≠ wanted := fun eq => he (hmatch.mpr eq)
        simpa [keep, hpne] using List.rel_append hfiltered (.cons hp .nil)
    · have hdone : index.val = rows.val.length := by
        change index.val ≤ rows.val.length at hindex
        scalar_tac
      have hmodel : index.val = model.rows.length := hdone.trans hlen
      rw [hmodel, List.take_length] at hfiltered
      exact (WP.spec_ok _).mpr ⟨hs, hnodes, hdone ▸ hticks, hfiltered,
        hfiltered.length_eq.trans_le ((List.length_filter_le _ _).trans hlen.symm.le)⟩
  · exact ⟨by simp, hi, rfl, by simp, .nil⟩

/-- Deletion preserves the order of retained rows. A successful scan spends
one tick per input row, and insufficient scan fuel leaves the arena intact. -/
theorem delete_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (key : store.TermId) (fuel : Usize) (model : GroundMap) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val model.rows)
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_map.delete_rows arena rows key fuel ⦃ out s remaining =>
      Budget arena s fuel remaining ∧
      match out with
      | .Ok kept => RowsAt nm ranks arena.nodes.val kept.val (model.delete wanted).rows ∧
          kept.val.length ≤ rows.val.length ∧ s.ticks.val = arena.ticks.val + rows.val.length ∧
          remaining.val + rows.val.length = fuel.val
      | .Err error => error = .CapacityLimit ∧ s = arena ∧ remaining = fuel ⦄ := by
  unfold canonical_map.delete_rows
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Budget.refl arena fuel hi, rfl, rfl, rfl⟩
  · have hlimit : rows.val.length ≤ fuel.val := by scalar_tac
    step with Usize.sub_spec (x := fuel) (y := rows.len) (by scalar_tac) as ⟨remaining, hremaining⟩
    have hsum : remaining.val + rows.val.length = fuel.val := by scalar_tac
    step with delete_loop_spec nm ranks arena rows key model wanted hnames hi (hroom.mono hlimit) hrows hkey
      as ⟨next, kept, hInv, hnodes, hticks, hfiltered, hsize⟩
    have hbudget : Budget arena next fuel remaining := ⟨hInv, hnodes, by omega, by omega⟩
    exact ⟨hbudget, hfiltered, hsize, hticks, hsum⟩

private def EditValueAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    Option store.TermId → Option GTerm → Prop
  | none, none => True
  | some id, some value => RankedAt nm ranks nodes id.val value
  | _, _ => False

private def editModel (model : GroundMap) (key : GTerm) : Option GTerm → GroundMap
  | none => model.delete key
  | some value => model.update key value

private theorem checked_ground_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term : store.TermId) (depth fuel : Usize) (value : GTerm) (hi : Inv arena)
    (hroom : Room arena fuel.val) (hvalue : RankedAt nm ranks arena.nodes.val term.val value) :
    canonical_map.ground arena term ranks depth fuel ⦃ out s remaining =>
      Budget arena s fuel remaining ∧
      match out with
      | .Ok _ => True
      | .Err error => error = .CapacityLimit ⦄ := by
  refine WP.spec_mono (ground_spec nm ranks arena term depth fuel hi hroom) ?_
  rintro ⟨out, s, remaining⟩ ⟨hbudget, hground⟩
  refine ⟨hbudget, ?_⟩
  cases out with
  | Ok _ => trivial
  | Err error =>
    cases error with
    | Malformed | UnmappedSymbol => exact False.elim (hground ⟨value, hvalue⟩)
    | CapacityLimit => rfl

private theorem edit_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (key : store.TermId) (rawValue : Option store.TermId)
    (limits : canonical_map.Limits) (fuel : Usize) (model : GroundMap) (wanted : GTerm) (value : Option GTerm)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val model.rows)
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted)
    (hvalue : EditValueAt nm ranks arena.nodes.val rawValue value) :
    canonical_map.edit_rows arena rows key rawValue ranks limits fuel ⦃ out s remaining =>
      Budget arena s fuel remaining ∧ MergeCheck nm ranks arena (editModel model wanted value).rows out ⦄ := by
  cases rawValue with
  | none =>
    cases value with
    | some _ => cases hvalue
    | none =>
      unfold canonical_map.edit_rows
      refine WP.spec_mono (delete_rows_spec nm ranks arena rows key fuel model wanted
        hnames hi hroom hrows hkey) ?_
      rintro ⟨out, _, _⟩ ⟨hbudget, hdelete⟩
      cases out <;> exact ⟨hbudget, hdelete.1⟩
  | some raw =>
    cases value with
    | none => cases hvalue
    | some value =>
      unfold canonical_map.edit_rows
      step with checked_ground_spec nm ranks arena raw limits.depth fuel value hi hroom hvalue
        as ⟨checked, next, remaining, hread, hchecked⟩
      cases checked with
      | Err error =>
        have he : error = .CapacityLimit := hchecked
        subst error
        simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
        exact ⟨hread, rfl⟩
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
        let entry : canonical_map.Entry := ⟨key, raw⟩
        let single := (Array.make 1#usize [entry]).to_slice
        let replacement := RwLog.Optimized.GroundCanonicalMaps.Map.singleton wanted value
        have hs : single.val = [entry] := by simp [single]
        have hsingle : RowsAt nm ranks next.nodes.val single.val replacement.rows := by
          rw [hs]
          exact .cons ⟨hkey.rebase hread, RankedAt.rebase hvalue hread⟩ .nil
        have hinput : RowsAt nm ranks next.nodes.val rows.val model.rows := by rwa [hread.nodes]
        refine WP.spec_mono (merge_rows_spec nm ranks next rows single model replacement limits remaining
          hnames hread.inv (hread.room hroom) hcap hinput hsingle) ?_
        rintro ⟨result, out, left⟩ ⟨hmerged, hchecked⟩
        refine ⟨hread.trans hmerged, ?_⟩
        cases result with
        | Err _ => exact hchecked
        | Ok _ =>
          simpa only [MergeCheck, editModel, hread.nodes, replacement,
            RwLog.Optimized.GroundCanonicalMaps.Map.update] using hchecked

private theorem edit_source_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key : store.TermId) (rawValue : Option store.TermId) (symbols : canonical_map.Symbols)
    (limits : canonical_map.Limits) (model : GroundMap) (wanted : GTerm) (value : Option GTerm)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hi : Inv arena)
    (hmap : RankedAt nm ranks arena.nodes.val term.val (mapCodec.encode model))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted)
    (hvalue : EditValueAt nm ranks arena.nodes.val rawValue value) :
    canonical_map.edit_source arena term key rawValue ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (editModel model wanted value)) out ⦄ := by
  let expected := editModel model wanted value
  have hraw : RawRows nm ranks arena.nodes.val symbols term model.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  unfold canonical_map.edit_source
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsymbols.distinct)
    · exact False.elim (hc.2.2 hcovered)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact union_capacity nm ranks arena arena limits.ticks limits.ticks (mapCodec.encode expected)
        (Budget.refl arena limits.ticks hi)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.1.2.2
    have hcap := hc.1.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena term symbols limits limits.ticks hnames hi hroom hcap
      as ⟨decoded, s₁, f₁, hb₁, hd⟩
    cases decoded with
    | Err error =>
      cases error
      · exact False.elim (hd ⟨model, hraw⟩)
      · exact False.elim (hd ⟨model, hraw⟩)
      · simp only [residual_same, bind_ok, WP.spec_ok]
        exact union_capacity nm ranks arena s₁ limits.ticks f₁ (mapCodec.encode expected) hb₁
    | Ok entries =>
      simp only [bind_ok]
      obtain ⟨found, hfound, hentries⟩ := hd
      have he := decoded_model_unique hsymbols hcovered hfound hraw
      subst found
      step with checked_ground_spec nm ranks s₁ key limits.depth f₁ wanted hb₁.inv
        (hb₁.room hroom) (hkey.rebase hb₁) as ⟨keyCheck, s₂, f₂, hb₂, hchecked⟩
      have hb₁₂ := hb₁.trans hb₂
      cases keyCheck with
      | Err error =>
        have he : error = .CapacityLimit := hchecked
        subst error
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact union_capacity nm ranks arena s₂ limits.ticks f₂ (mapCodec.encode expected) hb₁₂
      | Ok _ =>
        simp only [bind_ok]
        have hinput : RowsAt nm ranks s₂.nodes.val entries.deref.val model.rows := by
          rw [hb₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hentries
        have hnewValue : EditValueAt nm ranks s₂.nodes.val rawValue value := hb₁₂.nodes ▸ hvalue
        step with edit_rows_spec nm ranks s₂ entries.deref key rawValue limits f₂ model wanted value
          hnames hb₁₂.inv (hb₁₂.room hroom) hcap hinput (hkey.rebase hb₁₂) hnewValue
          as ⟨edited, s₃, f₃, hb₃, hedit⟩
        exact encode_merge_spec nm ranks arena s₂ s₃ limits.ticks f₃ symbols expected edited
          hsymbols hcovered hroom (hb₁₂.trans hb₃) hb₃.nodes hedit

/-- Native update emits the encoded sorted map with the supplied value at
exactly the chosen key. Capacity refusal preserves the original arena nodes. -/
theorem update_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key rawValue : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (model : GroundMap) (wanted value : GTerm) (hnames : RankedSymbols nm ranks)
    (hsymbols : SymbolsAt nm symbols) (hcovered : TagRanks ranks symbols) (hi : Inv arena)
    (hmap : RankedAt nm ranks arena.nodes.val term.val (mapCodec.encode model))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted)
    (hvalue : RankedAt nm ranks arena.nodes.val rawValue.val value) :
    canonical_map.update arena term key rawValue ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (model.update wanted value)) out ⦄ := by
  unfold canonical_map.update
  exact edit_source_spec nm ranks arena term key (some rawValue) symbols limits model wanted (some value)
    hnames hsymbols hcovered hi hmap hkey hvalue

/-- Native deletion emits the encoded sorted map with exactly the chosen key
removed. Capacity refusal preserves the original arena nodes. -/
theorem delete_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (model : GroundMap) (wanted : GTerm) (hnames : RankedSymbols nm ranks)
    (hsymbols : SymbolsAt nm symbols) (hcovered : TagRanks ranks symbols) (hi : Inv arena)
    (hmap : RankedAt nm ranks arena.nodes.val term.val (mapCodec.encode model))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_map.delete arena term key ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (model.delete wanted)) out ⦄ := by
  unfold canonical_map.delete
  exact edit_source_spec nm ranks arena term key none symbols limits model wanted none
    hnames hsymbols hcovered hi hmap hkey trivial

end RwLogVerified.CanonicalMap
