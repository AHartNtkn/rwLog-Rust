import RwLogVerified.CanonicalSet.Encode
import RwLogVerified.CanonicalMap.Union

/-! # Exact union and intersection of canonical source sets -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (KeySet Map setCodec)
open RwLog.Optimized.GroundCanonicalMaps.Map (map_unionRows map_intersectionRows)

namespace RwLogVerified.CanonicalSet

open CanonicalMap

private theorem lookupModel_rows (set : KeySet) :
    (lookupModel set).rows = set.rows.map (fun row => (row.1, row.1)) := by
  simp [lookupModel, mirroredRows, keys, List.map_map, Function.comp_def]

private theorem lookupModel_union_rows (left right : KeySet) :
    ((lookupModel left).union (lookupModel right)).rows = (lookupModel (left.union right)).rows := by
  simpa only [lookupModel_rows, Map.rows_union] using
    (map_unionRows (fun key (_ : Unit) => key) left.rows right.rows).symm

private theorem lookupModel_intersection_rows (left right : KeySet) :
    ((lookupModel left).intersection (lookupModel right)).rows = (lookupModel (left.intersection right)).rows := by
  simpa only [lookupModel_rows, Map.rows_intersection] using
    (map_intersectionRows (fun key (_ : Unit) => key) left.rows right.rows).symm

private def resultModel (mode : canonical_set.MergeMode) (left right : KeySet) : KeySet :=
  match mode with
  | .Union => left.union right
  | .Intersection => left.intersection right

/-- Both native row merges preserve the mirrored representation of the exact set result. -/
theorem merge_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (limits : canonical_map.Limits) (fuel : Usize)
    (mode : canonical_set.MergeMode) (lmodel rmodel : KeySet)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val) (hcap : limits.rows.val < Usize.max)
    (hl : RowsAt nm ranks arena.nodes.val left.val (lookupModel lmodel).rows)
    (hr : RowsAt nm ranks arena.nodes.val right.val (lookupModel rmodel).rows) :
    canonical_set.merge_rows arena left right ranks limits fuel mode ⦃ out s f =>
      Budget arena s fuel f ∧ MergeCheck nm ranks arena (lookupModel (resultModel mode lmodel rmodel)).rows out ⦄ := by
  unfold canonical_set.merge_rows
  cases mode with
  | Union =>
    simpa only [resultModel, lookupModel_union_rows] using
      CanonicalMap.merge_rows_spec nm ranks arena left right (lookupModel lmodel) (lookupModel rmodel)
        limits fuel hnames hi hroom hcap hl hr
  | Intersection =>
    simpa only [resultModel, lookupModel_intersection_rows] using
      CanonicalMap.intersect_rows_spec nm ranks arena left right (lookupModel lmodel) (lookupModel rmodel)
        limits fuel hnames hi hroom hcap hl hr

private theorem merge_source_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (mode : canonical_set.MergeMode) (lmodel rmodel : KeySet)
    (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (setCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (setCodec.encode rmodel)) :
    canonical_set.merge_source arena left right ranks symbols limits mode ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (setCodec.encode (resultModel mode lmodel rmodel)) out ⦄ := by
  let expected := resultModel mode lmodel rmodel
  unfold canonical_set.merge_source
  step with check_spec nm arena ranks symbols limits hsy htags as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    have he : error = .CapacityLimit := hc
    subst error
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact union_capacity nm ranks arena arena limits.ticks limits.ticks (setCodec.encode expected)
      (Budget.refl arena limits.ticks hi)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.2.2
    have hcap := hc.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena left symbols limits limits.ticks lmodel hnames hsy hi hroom hcap hleft
      as ⟨decodedL, s₁, f₁, hb₁, hd₁⟩
    cases decodedL with
    | Err error =>
      have he : error = .CapacityLimit := hd₁
      subst error
      simp only [residual_same, bind_ok, WP.spec_ok]
      exact union_capacity nm ranks arena s₁ limits.ticks f₁ (setCodec.encode expected) hb₁
    | Ok lrows =>
      simp only [bind_ok]
      step with decode_rows_spec nm ranks s₁ right symbols limits f₁ rmodel hnames hsy hb₁.inv (hb₁.room hroom) hcap
        (hright.rebase hb₁) as ⟨decodedR, s₂, f₂, hb₂, hd₂⟩
      have hb₁₂ := hb₁.trans hb₂
      cases decodedR with
      | Err error =>
        have he : error = .CapacityLimit := hd₂
        subst error
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact union_capacity nm ranks arena s₂ limits.ticks f₂ (setCodec.encode expected) hb₁₂
      | Ok rrows =>
        simp only [bind_ok]
        have hleftAt : RowsAt nm ranks s₂.nodes.val lrows.deref.val (lookupModel lmodel).rows := by
          rw [hb₁₂.nodes]
          simpa only [CheckedResult, Vec.deref, Vec.val, Slice.from_val] using hd₁
        have hrightAt : RowsAt nm ranks s₂.nodes.val rrows.deref.val (lookupModel rmodel).rows := by
          rw [hb₂.nodes]
          simpa only [CheckedResult, Vec.deref, Vec.val, Slice.from_val] using hd₂
        step with merge_rows_spec nm ranks s₂ lrows.deref rrows.deref limits f₂ mode lmodel rmodel
          hnames hb₁₂.inv (hb₁₂.room hroom) hcap hleftAt hrightAt as ⟨merged, s₃, f₃, hb₃, hm⟩
        have hb₁₂₃ := hb₁₂.trans hb₃
        cases merged with
        | Err error =>
          have he : error = .CapacityLimit := hm
          subst error
          simp only [residual_same, bind_ok, WP.spec_ok]
          exact union_capacity nm ranks arena s₃ limits.ticks f₃ (setCodec.encode expected) hb₁₂₃
        | Ok merged =>
          simp only [bind_ok]
          have hrows : RowsAt nm ranks s₃.nodes.val merged.deref.val (mirroredRows (keys expected)) := by
            rw [hb₃.nodes]
            simpa only [MergeCheck, Vec.deref, Vec.val, Slice.from_val, lookupModel, expected] using hm
          step with encode_rows_spec nm ranks s₃ merged.deref symbols f₃ (keys expected) hsy htags
            hb₁₂₃.inv (hb₁₂₃.room hroom) hrows as ⟨out, s₄, hencode⟩
          cases out with
          | Err error =>
            cases error with
            | Malformed | UnmappedSymbol => exact False.elim hencode
            | CapacityLimit =>
              have he : s₄ = s₃ := hencode.2
              subst s₄
              exact union_capacity nm ranks arena s₃ limits.ticks f₃ (setCodec.encode expected) hb₁₂₃
          | Ok id =>
            obtain ⟨hcost, hgrowth, hencoded⟩ := hencode
            refine ⟨hgrowth.inv, ?_, ?_, ?_⟩
            · have ht := hb₁₂₃.ticks
              rw [hgrowth.ticks_eq]
              omega
            · rw [← hb₁₂₃.nodes]
              exact hgrowth.nodes
            · rwa [← sourceMembers_codec expected]

/-- Native union returns the canonical source encoding of the exact set union.
A capacity refusal preserves the input arena nodes. -/
theorem union_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (lmodel rmodel : KeySet) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (setCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (setCodec.encode rmodel)) :
    canonical_set.union arena left right ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (setCodec.encode (lmodel.union rmodel)) out ⦄ := by
  unfold canonical_set.union
  exact merge_source_spec nm ranks arena left right symbols limits .Union lmodel rmodel
    hnames hsy htags hi hleft hright

/-- Native intersection returns the canonical source encoding of the exact set
intersection. A capacity refusal preserves the input arena nodes. -/
theorem intersection_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (lmodel rmodel : KeySet) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (setCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (setCodec.encode rmodel)) :
    canonical_set.intersection arena left right ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (setCodec.encode (lmodel.intersection rmodel)) out ⦄ := by
  unfold canonical_set.intersection
  exact merge_source_spec nm ranks arena left right symbols limits .Intersection lmodel rmodel
    hnames hsy htags hi hleft hright

end RwLogVerified.CanonicalSet
