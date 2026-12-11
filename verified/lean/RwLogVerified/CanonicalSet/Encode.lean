import RwLogVerified.CanonicalMap.Encode
import RwLogVerified.CanonicalSet.Decode

/-! # Fuel-checked encoding of canonical ground-set rows -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.CanonicalSet

open CanonicalMap

private structure EncodeState (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena : store.Store) (rows : Slice canonical_map.Entry) (members : List GTerm)
    (state : store.Store × store.TermId × Usize) : Prop where
  bound : state.2.2.val ≤ rows.val.length
  growth : Growth arena state.1 (2 * (rows.val.length - state.2.2.val))
  encoded : RankedAt nm ranks state.1.nodes.val state.2.1.val (sourceMembers (members.drop state.2.2.val))

private theorem encode_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (members : List GTerm) (cons base : store.TermId)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val (mirroredRows members))
    (hcons : RankedAt nm ranks arena.nodes.val cons.val (.sym "cons"))
    (hbase : RankedAt nm ranks arena.nodes.val base.val (.sym "nil"))
    (hi : Inv arena) (hr : Room arena (2 * rows.val.length)) :
    canonical_set.encode_rows_loop arena rows cons base rows.len ⦃ s result =>
      Growth arena s (2 * rows.val.length) ∧ RankedAt nm ranks s.nodes.val result.val (sourceMembers members) ⦄ := by
  have hlen : rows.val.length = members.length := by simpa [mirroredRows] using hrows.length_eq
  unfold canonical_set.encode_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × store.TermId × Usize => state.2.2.val)
    (EncodeState nm ranks arena rows members)
  · rintro ⟨s, result, remaining⟩ ⟨hle, hg, hresult⟩
    unfold canonical_set.encode_rows_loop.body
    dsimp only at hle hg hresult ⊢
    split
    · have hnonzero : 1 ≤ remaining.val := by scalar_tac
      step with Usize.sub_spec (x := remaining) (y := 1#usize) (by simpa using hnonzero) as ⟨index, hindex⟩
      have hidx : index.val < rows.val.length := by scalar_tac
      have hmember : index.val < members.length := by omega
      have hmirror : index.val < (mirroredRows members).length := by simpa [mirroredRows] using hmember
      have hremain : Room s (2 * remaining.val) := hg.room (by
        have he : 2 * (rows.val.length - remaining.val) + 2 * remaining.val = 2 * rows.val.length := by omega
        rwa [he])
      step with Slice.index_usize_spec rows index hidx as ⟨row, hrow⟩
      let key := members[index.val]
      have hentry : EntryAt nm ranks s.nodes.val row (key, key) := by
        rw [hrow]
        simpa [mirroredRows, key] using (hrows.extend hg).get hidx hmirror
      step with allocate_application nm ranks s cons row.key (.sym "cons") key hg.inv
        (hremain.mono (by omega)) (hcons.extend hg) hentry.1 as ⟨head, s₁, h₁, hhead⟩
      have hroom₁ : Room s₁ 1 := h₁.room (hremain.mono (by omega))
      step with allocate_application nm ranks s₁ head result (.app (.sym "cons") key)
        (sourceMembers (members.drop remaining.val)) h₁.inv hroom₁ hhead (hresult.extend h₁)
        as ⟨root, s₂, h₂, hroot⟩
      have hspent : 2 * (rows.val.length - remaining.val) + 1 + 1 =
          2 * (rows.val.length - index.val) := by scalar_tac
      have hsucc : remaining.val = index.val + 1 := by scalar_tac
      refine ⟨⟨hidx.le, hspent ▸ (hg.trans h₁).trans h₂, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hmember, ← hsucc]
      exact hroot
    · have hz : remaining.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa [hz] using hg, by simpa [hz] using hresult⟩
  · refine ⟨by scalar_tac, ?_, ?_⟩
    · simpa using Growth.refl arena hi
    · have hdrop : members.drop rows.len.val = [] := by
        apply List.drop_eq_nil_of_le
        scalar_tac
      change RankedAt nm ranks arena.nodes.val base.val (sourceMembers (members.drop rows.len.val))
      rw [hdrop]
      exact hbase

/-- Either the complete output is encoded with its exact fuel charge, or the
preflight refuses before allocating any source nodes. -/
def EncodeCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (fuel : Usize) (members : List GTerm) (out : core.result.Result store.TermId canonical_map.Error)
    (next : store.Store) : Prop :=
  match out with
  | .Ok id => 2 + 2 * members.length ≤ fuel.val ∧ Growth arena next (2 + 2 * members.length) ∧
      RankedAt nm ranks next.nodes.val id.val (sourceMembers members)
  | .Err .CapacityLimit => fuel.val < 2 + 2 * members.length ∧ next = arena
  | .Err _ => False

theorem encode_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (symbols : canonical_set.Symbols) (fuel : Usize)
    (members : List GTerm) (hsy : SymbolsAt nm symbols) (ht : TagRanks ranks symbols)
    (hi : Inv arena) (hr : Room arena fuel.val) (hrows : RowsAt nm ranks arena.nodes.val rows.val (mirroredRows members)) :
    canonical_set.encode_rows arena rows symbols fuel ⦃ out s => EncodeCheck nm ranks arena fuel members out s ⦄ := by
  have hlen : rows.val.length = members.length := by simpa [mirroredRows] using hrows.length_eq
  unfold canonical_set.encode_rows
  split
  · rw [WP.spec_ok]
    exact ⟨by scalar_tac, rfl⟩
  · step with Usize.sub_spec (x := fuel) (y := 2#usize) (by scalar_tac) as ⟨margin, hm⟩
    step with Usize.div_spec margin (y := 2#usize) (by decide) as ⟨slots, hslots⟩
    split
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, rfl⟩
    · have hneeded : 2 + 2 * rows.val.length ≤ fuel.val := by scalar_tac
      have ha := hr.mono hneeded
      step with allocate_symbol nm ranks arena symbols.cons "cons" hi (ha.mono (by omega)) hsy.cons ht.cons
        as ⟨cons, s₁, h₁, hc⟩
      have ha₁ : Room s₁ (1 + 2 * rows.val.length) := h₁.room (by simpa only [← Nat.add_assoc] using ha)
      step with allocate_symbol nm ranks s₁ symbols.nil "nil" h₁.inv (ha₁.mono (by omega)) hsy.nil ht.nil
        as ⟨base, s₂, h₂, hb⟩
      have ha₂ : Room s₂ (2 * rows.val.length) := h₂.room ha₁
      have hg := h₁.trans h₂
      step with encode_loop_spec nm ranks s₂ rows members cons base (hrows.extend hg) (hc.extend h₂) hb h₂.inv ha₂
        as ⟨s₃, id, h₃, hrank⟩
      exact ⟨hlen ▸ hneeded, hlen ▸ hg.trans h₃, hrank⟩

end RwLogVerified.CanonicalSet
