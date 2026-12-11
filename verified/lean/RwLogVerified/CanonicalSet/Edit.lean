import RwLogVerified.CanonicalSet.Encode
import RwLogVerified.CanonicalMap.Union
import RwLogVerified.CanonicalMap.Edit

/-! # Exact native insertion and deletion of canonical source sets -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (KeySet Map setCodec)
open RwLog.Optimized.GroundCanonicalMaps.Map (map_unionRows)

namespace RwLogVerified.CanonicalSet

open CanonicalMap

private theorem lookupModel_rows (set : KeySet) :
    (lookupModel set).rows = set.rows.map (fun row => (row.1, row.1)) := by
  simp [lookupModel, mirroredRows, keys, List.map_map, Function.comp_def]

private theorem lookupModel_insert_rows (set : KeySet) (key : GTerm) :
    ((lookupModel set).union (Map.singleton key key)).rows = (lookupModel (set.insert key)).rows := by
  change ((lookupModel set).union (Map.singleton key key)).rows =
    (lookupModel (set.union (Map.singleton key ()))).rows
  simpa only [lookupModel_rows, Map.rows_union, Map.singleton, List.map_cons, List.map_nil] using
    (map_unionRows (fun key (_ : Unit) => key) set.rows [(key, ())]).symm

private theorem lookupModel_delete_rows (set : KeySet) (key : GTerm) :
    ((lookupModel set).delete key).rows = (lookupModel (set.delete key)).rows := by
  simp only [lookupModel_rows, Map.delete, List.filter_map, Function.comp_def]

def edited (operation : canonical_set.Edit) (set : KeySet) (key : GTerm) : KeySet :=
  match operation with
  | .Insert => set.insert key
  | .Delete => set.delete key

theorem edited_elements (operation : canonical_set.Edit) (set : KeySet) (key : GTerm) :
    (edited operation set key).elements =
      match operation with
      | .Insert => Insert.insert key set.elements
      | .Delete => set.elements.erase key := by
  cases operation with
  | Insert => exact RwLog.Optimized.GroundCanonicalMaps.KeySet.insert_exact set key
  | Delete => exact RwLog.Optimized.GroundCanonicalMaps.KeySet.delete_exact set key

private theorem edit_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (key : store.TermId) (limits : canonical_map.Limits) (fuel : Usize)
    (operation : canonical_set.Edit) (set : KeySet) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max) (hsize : rows.val.length ≤ limits.rows.val)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val (lookupModel set).rows)
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_set.edit_rows arena rows key ranks limits fuel operation ⦃ out s remaining =>
      Budget arena s fuel remaining ∧ CheckedResult (fun entries =>
        RowsAt nm ranks arena.nodes.val entries.val (lookupModel (edited operation set wanted)).rows ∧
          entries.val.length ≤ limits.rows.val) out ⦄ := by
  unfold canonical_set.edit_rows
  cases operation with
  | Insert =>
    simp only [lift, bind_ok]
    let entry : canonical_map.Entry := ⟨key, key⟩
    let single := (Array.make 1#usize [entry]).to_slice
    have hone : RowsAt nm ranks arena.nodes.val single.val (Map.singleton wanted wanted).rows :=
      .cons ⟨hkey, hkey⟩ .nil
    refine WP.spec_mono (merge_rows_bounded_spec nm ranks arena rows single (lookupModel set)
      (Map.singleton wanted wanted) limits fuel hnames hi hroom hcap hrows hone) ?_
    rintro ⟨out, _, _⟩ ⟨hb, hm, hbound⟩
    cases out with
    | Ok _ =>
      refine ⟨hb, ?_, hbound⟩
      simpa only [MergeCheck, lookupModel_insert_rows, edited] using hm
    | Err _ => exact ⟨hb, hm⟩
  | Delete =>
    refine WP.spec_mono (delete_rows_spec nm ranks arena rows key fuel (lookupModel set) wanted
      hnames hi hroom hrows hkey) ?_
    rintro ⟨out, _, _⟩ ⟨hb, hdelete⟩
    cases out with
    | Ok _ =>
      refine ⟨hb, ?_, hdelete.2.1.trans hsize⟩
      exact lookupModel_delete_rows set wanted ▸ hdelete.1
    | Err _ => exact ⟨hb, hdelete.1⟩

/-- A complete edit gives the canonical result and charges its whole encoding.
Every capacity refusal preserves the original term records. -/
def EditCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena next : store.Store)
    (limits : canonical_map.Limits) (expected : KeySet) (out : core.result.Result store.TermId canonical_map.Error) : Prop :=
  UnionCheck nm ranks arena next limits.ticks (setCodec.encode expected) out ∧
  match out with
  | .Ok _ => expected.rows.length ≤ limits.rows.val ∧
      ∃ phase remaining,
        Budget arena phase limits.ticks remaining ∧
        2 + 2 * expected.rows.length ≤ remaining.val ∧
        Growth phase next (2 + 2 * expected.rows.length)
  | .Err _ => True

theorem EditCheck.decoded {nm : Option Nat → Sym} {ranks : Slice U32} {arena next : store.Store}
    {limits : canonical_map.Limits} {expected : KeySet} {id : store.TermId} {term : GTerm}
    (h : EditCheck nm ranks arena next limits expected (.Ok id))
    (hterm : RankedAt nm ranks next.nodes.val id.val term) :
    setCodec.decode term = some expected := by
  have hencoded : RankedAt nm ranks next.nodes.val id.val (setCodec.encode expected) := h.1.2.2.2
  have he := FinitePlan.groundPattern_injective (hencoded.repr.unique hterm.repr)
  rw [← he]
  exact setCodec.roundtrip expected

private theorem edit_capacity (nm : Option Nat → Sym) (ranks : Slice U32) (arena next : store.Store)
    (limits : canonical_map.Limits) (expected : KeySet) (remaining : Usize)
    (h : Budget arena next limits.ticks remaining) :
    EditCheck nm ranks arena next limits expected (.Err .CapacityLimit) :=
  ⟨union_capacity nm ranks arena next limits.ticks remaining _ h, trivial⟩

/-- Execute the chosen single-key operation on a ranked canonical set. -/
theorem edit_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (operation : canonical_set.Edit) (set : KeySet) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hterm : RankedAt nm ranks arena.nodes.val term.val (setCodec.encode set))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_set.edit arena term key ranks symbols limits operation ⦃ out s =>
      EditCheck nm ranks arena s limits (edited operation set wanted) out ⦄ := by
  let expected := edited operation set wanted
  unfold canonical_set.edit
  step with check_spec nm arena ranks symbols limits hsy htags as ⟨check, hc⟩
  cases check with
  | Err error =>
    have he : error = .CapacityLimit := hc
    subst error
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact edit_capacity nm ranks arena arena limits expected limits.ticks (Budget.refl arena limits.ticks hi)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.2.2
    have hcap := hc.1.trans_lt max_rows_lt
    step with decode_rows_bounded_spec nm ranks arena term symbols limits limits.ticks set hnames hsy hi hroom hcap
      hterm as ⟨decoded, s₁, f₁, hb₁, hd⟩
    cases decoded with
    | Err error =>
      have he : error = .CapacityLimit := hd
      subst error
      simp only [residual_same, bind_ok, WP.spec_ok]
      exact edit_capacity nm ranks arena s₁ limits expected f₁ hb₁
    | Ok rows =>
      simp only [bind_ok]
      step with known_ground_spec nm ranks s₁ key limits.depth f₁ wanted hb₁.inv (hb₁.room hroom)
        (hkey.rebase hb₁) as ⟨checked, s₂, f₂, hb₂, hg⟩
      have hb₁₂ := hb₁.trans hb₂
      cases checked with
      | Err error =>
        have he : error = .CapacityLimit := hg
        subst error
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact edit_capacity nm ranks arena s₂ limits expected f₂ hb₁₂
      | Ok _ =>
        simp only [bind_ok]
        have hrows : RowsAt nm ranks s₂.nodes.val rows.deref.val (lookupModel set).rows := by
          rw [hb₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hd.1
        have hsize : rows.deref.val.length ≤ limits.rows.val := by
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hd.2
        step with edit_rows_spec nm ranks s₂ rows.deref key limits f₂ operation set wanted hnames hb₁₂.inv
          (hb₁₂.room hroom) hcap hsize hrows (hkey.rebase hb₁₂) as ⟨changed, s₃, f₃, hb₃, hm⟩
        have hb := hb₁₂.trans hb₃
        cases changed with
        | Err error =>
          have he : error = .CapacityLimit := hm
          subst error
          simp only [residual_same, bind_ok, WP.spec_ok]
          exact edit_capacity nm ranks arena s₃ limits expected f₃ hb
        | Ok entries =>
          simp only [bind_ok]
          have hentries : RowsAt nm ranks s₃.nodes.val entries.deref.val (mirroredRows (keys expected)) := by
            rw [hb₃.nodes]
            simpa only [Vec.deref, Vec.val, Slice.from_val, lookupModel, expected] using hm.1
          have hlen : entries.val.length = expected.rows.length := by
            simpa only [Vec.deref, Vec.val, Slice.from_val, mirroredRows, keys, List.length_map] using hentries.length_eq
          have hbound : expected.rows.length ≤ limits.rows.val := by exact hlen ▸ hm.2
          step with encode_rows_spec nm ranks s₃ entries.deref symbols f₃ (keys expected) hsy htags
            hb.inv (hb.room hroom) hentries as ⟨out, s₄, hencode⟩
          cases out with
          | Err error =>
            cases error with
            | Malformed | UnmappedSymbol => exact False.elim hencode
            | CapacityLimit =>
              have he : s₄ = s₃ := hencode.2
              subst s₄
              exact edit_capacity nm ranks arena s₃ limits expected f₃ hb
          | Ok id =>
            obtain ⟨hcost, hgrowth, hencoded⟩ := hencode
            refine ⟨⟨hgrowth.inv, ?_, ?_, ?_⟩, hbound, s₃, f₃, hb, ?_, ?_⟩
            · have ht := hb.ticks
              rw [hgrowth.ticks_eq]
              omega
            · rw [← hb.nodes]
              exact hgrowth.nodes
            · rwa [← sourceMembers_codec expected]
            · simpa only [keys, List.length_map] using hcost
            · simpa only [keys, List.length_map] using hgrowth

/-- Native insertion encodes exactly the source set with the new key. -/
theorem insert_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (set : KeySet) (wanted : GTerm) (hnames : RankedSymbols nm ranks)
    (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hterm : RankedAt nm ranks arena.nodes.val term.val (setCodec.encode set))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_set.insert arena term key ranks symbols limits ⦃ out s =>
      EditCheck nm ranks arena s limits (set.insert wanted) out ⦄ :=
  edit_spec nm ranks arena term key symbols limits .Insert set wanted hnames hsy htags hi hterm hkey

/-- Native deletion encodes exactly the source set with the selected key removed. -/
theorem delete_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term key : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (set : KeySet) (wanted : GTerm) (hnames : RankedSymbols nm ranks)
    (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hterm : RankedAt nm ranks arena.nodes.val term.val (setCodec.encode set))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_set.delete arena term key ranks symbols limits ⦃ out s =>
      EditCheck nm ranks arena s limits (set.delete wanted) out ⦄ :=
  edit_spec nm ranks arena term key symbols limits .Delete set wanted hnames hsy htags hi hterm hkey

end RwLogVerified.CanonicalSet
