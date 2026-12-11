import RwLogVerified.CanonicalMap.Encode
import RwLogVerified.CanonicalMap.Merge

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (mapCodec)

namespace RwLogVerified.CanonicalMap

def UnionCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena s : store.Store) (fuel : Usize)
    (expected : GTerm) (out : core.result.Result store.TermId canonical_map.Error) : Prop :=
  Inv s ∧ s.ticks.val ≤ arena.ticks.val + fuel.val ∧
  match out with
  | .Ok id => arena.nodes.val <+: s.nodes.val ∧ RankedAt nm ranks s.nodes.val id.val expected
  | .Err err => err = .CapacityLimit ∧ s.nodes.val = arena.nodes.val

theorem union_capacity (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena s : store.Store) (fuel next : Usize) (expected : GTerm) (hb : Budget arena s fuel next) :
    UnionCheck nm ranks arena s fuel expected (.Err .CapacityLimit) := by
  refine ⟨hb.inv, ?_, rfl, hb.nodes⟩
  have ht := hb.ticks
  omega

private abbrev GroundMap := RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm

private def mergeModel (mode : canonical_map.MergeMode) (left right : GroundMap) : GroundMap :=
  match mode with
  | .Union => left.union right
  | .Intersection => left.intersection right

theorem encode_merge_spec (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena phase current : store.Store) (fuel remaining : Usize) (symbols : canonical_map.Symbols)
    (expected : GroundMap) (merged : core.result.Result (Vec canonical_map.Entry) canonical_map.Error)
    (hsymbols : SymbolsAt nm symbols) (hcovered : TagRanks ranks symbols) (hroom : Room arena fuel.val)
    (hbudget : Budget arena current fuel remaining) (hnodes : current.nodes.val = phase.nodes.val)
    (hmerge : MergeCheck nm ranks phase expected.rows merged) :
    (do
      let control ← core.result.Result.Insts.CoreOpsTry.branch merged
      match control with
      | core.ops.control_flow.ControlFlow.Continue rows =>
        canonical_map.encode_rows current rows.deref symbols remaining
      | core.ops.control_flow.ControlFlow.Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          store.TermId (core.convert.FromSame canonical_map.Error) residual
        ok (error, current)) ⦃ out s => UnionCheck nm ranks arena s fuel (mapCodec.encode expected) out ⦄ := by
  cases merged with
  | Err error =>
    have he : error = .CapacityLimit := hmerge
    subst error
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact union_capacity nm ranks arena current fuel remaining (mapCodec.encode expected) hbudget
  | Ok rows =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hos : RowsAt nm ranks current.nodes.val rows.deref.val expected.rows := by
      rw [hnodes]
      simpa only [MergeCheck, Vec.deref, Vec.val, Slice.from_val] using hmerge
    step with encode_rows_spec nm ranks current rows.deref symbols remaining expected.rows
      hsymbols hcovered hbudget.inv (hbudget.room hroom) hos as ⟨out, next, hencode⟩
    cases out with
    | Err e =>
      cases e
      · exact False.elim hencode
      · exact False.elim hencode
      · have he : next = current := hencode.2
        subst next
        exact union_capacity nm ranks arena current fuel remaining (mapCodec.encode expected) hbudget
    | Ok id =>
      obtain ⟨hcost, hgrowth, hencoded⟩ := hencode
      refine ⟨hgrowth.inv, ?_, ?_, ?_⟩
      · have ht := hbudget.ticks
        rw [hgrowth.ticks_eq]
        omega
      · rw [← hbudget.nodes]
        exact hgrowth.nodes
      · rwa [← sourceRows_codec]

private theorem merge_source_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (mode : canonical_map.MergeMode) (lmodel rmodel : GroundMap)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hinv : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (mapCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (mapCodec.encode rmodel)) :
    canonical_map.merge_source arena left right ranks symbols limits mode ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (mergeModel mode lmodel rmodel)) out ⦄ := by
  have hl : RawRows nm ranks arena.nodes.val symbols left lmodel.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  have hr : RawRows nm ranks arena.nodes.val symbols right rmodel.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  unfold canonical_map.merge_source
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsymbols.distinct)
    · exact False.elim (hc.2.2 hcovered)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact union_capacity nm ranks arena arena limits.ticks limits.ticks (mapCodec.encode (mergeModel mode lmodel rmodel)) (Budget.refl arena limits.ticks hinv)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.1.2.2
    have hcap := hc.1.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena left symbols limits limits.ticks hnames hinv hroom hcap
      as ⟨dl, s₁, f₁, hb₁, hd₁⟩
    cases dl with
    | Err e =>
      cases e
      · exact False.elim (hd₁ ⟨lmodel, hl⟩)
      · exact False.elim (hd₁ ⟨lmodel, hl⟩)
      · simp only [residual_same, bind_ok, WP.spec_ok]
        exact union_capacity nm ranks arena s₁ limits.ticks f₁ (mapCodec.encode (mergeModel mode lmodel rmodel)) hb₁
    | Ok lentries =>
      simp only [bind_ok]
      obtain ⟨foundL, hfl, hlentries⟩ := hd₁
      have hel := decoded_model_unique hsymbols hcovered hfl hl
      subst foundL
      step with decode_rows_spec nm ranks s₁ right symbols limits f₁ hnames hb₁.inv (hb₁.room hroom) hcap
        as ⟨dr, s₂, f₂, hb₂, hd₂⟩
      have hb₁₂ := hb₁.trans hb₂
      rw [hb₁.nodes] at hd₂
      cases dr with
      | Err e =>
        cases e
        · exact False.elim (hd₂ ⟨rmodel, hr⟩)
        · exact False.elim (hd₂ ⟨rmodel, hr⟩)
        · simp only [residual_same, bind_ok, WP.spec_ok]
          exact union_capacity nm ranks arena s₂ limits.ticks f₂ (mapCodec.encode (mergeModel mode lmodel rmodel)) hb₁₂
      | Ok rentries =>
        simp only [bind_ok]
        obtain ⟨foundR, hfr, hrentries⟩ := hd₂
        have her := decoded_model_unique hsymbols hcovered hfr hr
        subst foundR
        have hlev : RowsAt nm ranks s₂.nodes.val lentries.deref.val lmodel.rows := by
          rw [hb₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hlentries
        have hrev : RowsAt nm ranks s₂.nodes.val rentries.deref.val rmodel.rows := by
          rw [hb₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hrentries
        cases mode with
        | Union =>
          step with merge_rows_spec nm ranks s₂ lentries.deref rentries.deref lmodel rmodel limits f₂ hnames
            hb₁₂.inv (hb₁₂.room hroom) hcap hlev hrev as ⟨merged, s₃, f₃, hb₃, hg⟩
          exact encode_merge_spec nm ranks arena s₂ s₃ limits.ticks f₃ symbols (lmodel.union rmodel) merged
            hsymbols hcovered hroom (hb₁₂.trans hb₃) hb₃.nodes hg
        | Intersection =>
          step with intersect_rows_spec nm ranks s₂ lentries.deref rentries.deref lmodel rmodel limits f₂ hnames
            hb₁₂.inv (hb₁₂.room hroom) hcap hlev hrev as ⟨merged, s₃, f₃, hb₃, hg⟩
          exact encode_merge_spec nm ranks arena s₂ s₃ limits.ticks f₃ symbols (lmodel.intersection rmodel) merged
            hsymbols hcovered hroom (hb₁₂.trans hb₃) hb₃.nodes hg

/-- On two represented canonical source maps, native union returns an ordinary
source term for the right-biased union, or a capacity error without publishing
new arena nodes. The exact output uses the original immutable symbol table. -/
theorem union_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (lmodel rmodel : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hinv : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (mapCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (mapCodec.encode rmodel)) :
    canonical_map.union arena left right ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (lmodel.union rmodel)) out ⦄ := by
  unfold canonical_map.union
  exact merge_source_spec nm ranks arena left right symbols limits .Union lmodel rmodel
    hnames hsymbols hcovered hinv hleft hright

/-- On two represented canonical source maps, native intersection encodes
exactly the shared keys with right-hand values. A capacity error preserves
all original arena nodes. -/
theorem intersection_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (lmodel rmodel : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hinv : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (mapCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (mapCodec.encode rmodel)) :
    canonical_map.intersection arena left right ranks symbols limits ⦃ out s =>
      UnionCheck nm ranks arena s limits.ticks (mapCodec.encode (lmodel.intersection rmodel)) out ⦄ := by
  unfold canonical_map.intersection
  exact merge_source_spec nm ranks arena left right symbols limits .Intersection lmodel rmodel
    hnames hsymbols hcovered hinv hleft hright


end RwLogVerified.CanonicalMap
