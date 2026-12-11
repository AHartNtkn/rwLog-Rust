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

private theorem union_capacity (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena s : store.Store) (fuel next : Usize) (expected : GTerm) (hb : Budget arena s fuel next) :
    UnionCheck nm ranks arena s fuel expected (.Err .CapacityLimit) := by
  refine ⟨hb.inv, ?_, rfl, hb.nodes⟩
  have ht := hb.ticks
  omega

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
  have hl : RawRows nm ranks arena.nodes.val symbols left lmodel.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  have hr : RawRows nm ranks arena.nodes.val symbols right rmodel.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  unfold canonical_map.union
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsymbols.distinct)
    · exact False.elim (hc.2.2 hcovered)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact union_capacity nm ranks arena arena limits.ticks limits.ticks (mapCodec.encode (lmodel.union rmodel)) (Budget.refl arena limits.ticks hinv)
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
        exact union_capacity nm ranks arena s₁ limits.ticks f₁ (mapCodec.encode (lmodel.union rmodel)) hb₁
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
          exact union_capacity nm ranks arena s₂ limits.ticks f₂ (mapCodec.encode (lmodel.union rmodel)) hb₁₂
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
        step with merge_rows_spec nm ranks s₂ lentries.deref rentries.deref lmodel rmodel limits f₂ hnames
          hb₁₂.inv (hb₁₂.room hroom) hcap hlev hrev as ⟨merge, s₃, f₃, hb₃, hg⟩
        have hb₁₂₃ := hb₁₂.trans hb₃
        cases merge with
        | Err e =>
          have he : e = .CapacityLimit := hg
          subst e
          simp only [residual_same, bind_ok, WP.spec_ok]
          exact union_capacity nm ranks arena s₃ limits.ticks f₃ (mapCodec.encode (lmodel.union rmodel)) hb₁₂₃
        | Ok merged =>
          simp only [bind_ok]
          have hos : RowsAt nm ranks s₃.nodes.val merged.deref.val (lmodel.union rmodel).rows := by
            rw [hb₃.nodes]
            simpa only [MergeCheck, Vec.deref, Vec.val, Slice.from_val] using hg
          step with encode_rows_spec nm ranks s₃ merged.deref symbols f₃ (lmodel.union rmodel).rows
            hsymbols hcovered hb₁₂₃.inv (hb₁₂₃.room hroom) hos as ⟨out, s₄, hencode⟩
          cases out with
          | Err e =>
            cases e
            · exact False.elim hencode
            · exact False.elim hencode
            · have he : s₄ = s₃ := hencode.2
              subst s₄
              exact union_capacity nm ranks arena s₃ limits.ticks f₃ (mapCodec.encode (lmodel.union rmodel)) hb₁₂₃
          | Ok id =>
            obtain ⟨hcost, hgrowth, hencoded⟩ := hencode
            refine ⟨hgrowth.inv, ?_, ?_, ?_⟩
            · have ht := hb₁₂₃.ticks
              rw [hgrowth.ticks_eq]
              omega
            · rw [← hb₁₂₃.nodes]
              exact hgrowth.nodes
            · rwa [← sourceRows_codec]

end RwLogVerified.CanonicalMap
