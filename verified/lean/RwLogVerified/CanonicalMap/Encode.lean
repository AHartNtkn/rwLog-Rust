import RwLogVerified.CanonicalMap.Entry

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.CanonicalMaps (binary)

namespace RwLogVerified.CanonicalMap

structure Growth (start finish : store.Store) (ticks : Nat) : Prop where
  inv : Inv finish
  nodes : start.nodes.val <+: finish.nodes.val
  ticks_eq : finish.ticks.val = start.ticks.val + ticks

theorem Growth.refl (s : store.Store) (h : Inv s) : Growth s s 0 :=
  ⟨h, ⟨[], by simp⟩, by simp⟩

theorem Growth.trans {s t u : store.Store} {a b : Nat} (h : Growth s t a) (h' : Growth t u b) :
    Growth s u (a + b) :=
  ⟨h'.inv, h.nodes.trans h'.nodes, by rw [h'.ticks_eq, h.ticks_eq, Nat.add_assoc]⟩

theorem Growth.room {s t : store.Store} {a b : Nat} (h : Growth s t a) (hr : Room s (a + b)) :
    Room t b := by
  unfold Room at *
  rw [h.ticks_eq, Nat.add_assoc]
  exact hr

private theorem RankedAt.appendNodes {nm : Option Nat → Sym} {ranks : Slice U32}
    {nodes : List store.Node} {id : Nat} {term : GTerm} (h : RankedAt nm ranks nodes id term)
    (more : List store.Node) : RankedAt nm ranks (nodes ++ more) id term := by
  induction h with
  | sym hn hr => exact .sym (getElem?_append_of_some hn more) hr
  | app hn _ _ ih₁ ih₂ => exact .app (getElem?_append_of_some hn more) ih₁ ih₂

theorem RankedAt.extend {nm : Option Nat → Sym} {ranks : Slice U32} {s t : store.Store}
    {id : Nat} {term : GTerm} {ticks : Nat} (h : RankedAt nm ranks s.nodes.val id term)
    (hg : Growth s t ticks) : RankedAt nm ranks t.nodes.val id term := by
  obtain ⟨extra, he⟩ := hg.nodes
  rw [← he]
  exact h.appendNodes extra

private theorem allocate_symbol (nm : Option Nat → Sym) (ranks : Slice U32) (s : store.Store)
    (symbol : U32) (tag : Sym) (hinv : Inv s) (hroom : Room s 1)
    (hname : nm (some symbol.val) = tag) (hcover : symbol.val < ranks.val.length) :
    store.Store.alloc s (.Sym symbol) ⦃ id t =>
      Growth s t 1 ∧ RankedAt nm ranks t.nodes.val id.val (.sym tag) ⦄ := by
  have hs := alloc_spec s (.Sym symbol) hinv trivial hroom
  step with hs as ⟨id, t, ht, hticks, _, extra, hnodes, hnode⟩
  exact ⟨⟨ht, ⟨extra, hnodes.symm⟩, hticks⟩, hname ▸ RankedAt.sym hnode hcover⟩

private theorem allocate_application (nm : Option Nat → Sym) (ranks : Slice U32) (s : store.Store)
    (a b : store.TermId) (u v : GTerm) (hinv : Inv s) (hroom : Room s 1)
    (ha : RankedAt nm ranks s.nodes.val a.val u) (hb : RankedAt nm ranks s.nodes.val b.val v) :
    store.Store.alloc s (.App a b) ⦃ id t =>
      Growth s t 1 ∧ RankedAt nm ranks t.nodes.val id.val (.app u v) ⦄ := by
  have hs := alloc_spec s (.App a b) hinv ⟨ha.repr.lt, hb.repr.lt⟩ hroom
  step with hs as ⟨id, t, ht, hticks, _, extra, hnodes, hnode⟩
  have hgr : Growth s t 1 := ⟨ht, ⟨extra, hnodes.symm⟩, hticks⟩
  exact ⟨hgr, .app hnode (ha.extend hgr) (hb.extend hgr)⟩

private theorem RowsAt.extend {nm : Option Nat → Sym} {ranks : Slice U32} {s t : store.Store}
    {rows : List canonical_map.Entry} {pairs : List Pair} {ticks : Nat}
    (h : RowsAt nm ranks s.nodes.val rows pairs) (hg : Growth s t ticks) :
    RowsAt nm ranks t.nodes.val rows pairs := by
  induction h with
  | nil => exact .nil
  | cons hentry _ ih => exact .cons ⟨hentry.1.extend hg, hentry.2.extend hg⟩ ih

private structure EncodeState (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena : store.Store) (rows : Slice canonical_map.Entry)
    (pairs : List Pair) (state : store.Store × store.TermId × Usize) : Prop where
  bound : state.2.2.val ≤ rows.val.length
  growth : Growth arena state.1 (4 * (rows.val.length - state.2.2.val))
  encoded : RankedAt nm ranks state.1.nodes.val state.2.1.val (sourceRows (pairs.drop state.2.2.val))

private theorem encode_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (pairs : List Pair) (cons pair base : store.TermId)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val pairs)
    (hcons : RankedAt nm ranks arena.nodes.val cons.val (.sym "cons"))
    (hpair : RankedAt nm ranks arena.nodes.val pair.val (.sym "pair"))
    (hbase : RankedAt nm ranks arena.nodes.val base.val (.sym "nil"))
    (hi : Inv arena) (hr : Room arena (4 * rows.val.length)) :
    canonical_map.encode_rows_loop arena rows cons pair base rows.len ⦃ s result =>
      Growth arena s (4 * rows.val.length) ∧ RankedAt nm ranks s.nodes.val result.val (sourceRows pairs) ⦄ := by
  have hlen := hrows.length_eq
  unfold canonical_map.encode_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × store.TermId × Usize => state.2.2.val)
    (EncodeState nm ranks arena rows pairs)
  · rintro ⟨s, result, remaining⟩ ⟨hle, hg, hresult⟩
    unfold canonical_map.encode_rows_loop.body
    dsimp only at hle hg hresult ⊢
    split
    · rename_i hn
      have hnonzero : 1 ≤ remaining.val := by scalar_tac
      step with Usize.sub_spec (x := remaining) (y := 1#usize) (by simpa using hnonzero)
        as ⟨index, hindex⟩
      have hik : index.val < rows.val.length := by scalar_tac
      have hip : index.val < pairs.length := by omega
      have hremain : Room s (4 * remaining.val) := hg.room (by
        have he : 4 * (rows.val.length - remaining.val) + 4 * remaining.val = 4 * rows.val.length := by omega
        rwa [he])
      step with Slice.index_usize_spec rows index hik as ⟨row, hrow⟩
      have hentry : EntryAt nm ranks s.nodes.val row pairs[index.val] := by
        rw [hrow]
        simpa only [List.get_eq_getElem] using (hrows.extend hg).get hik hip
      generalize hlayout : pairs[index.val] = decoded at hentry
      obtain ⟨key, value⟩ := decoded
      have hcons₀ := hcons.extend hg
      have hpair₀ := hpair.extend hg
      step with allocate_application nm ranks s pair row.key (.sym "pair") key hg.inv
        (hremain.mono (by omega)) hpair₀ hentry.1 as ⟨pairHead, s₁, h₁, hpairHead⟩
      have hroom₁ : Room s₁ 3 := h₁.room (hremain.mono (by omega))
      step with allocate_application nm ranks s₁ pairHead row.value (.app (.sym "pair") key) value h₁.inv
        (hroom₁.mono (by decide)) hpairHead (hentry.2.extend h₁) as ⟨entry, s₂, h₂, hp⟩
      have hroom₂ : Room s₂ 2 := h₂.room hroom₁
      step with allocate_application nm ranks s₂ cons entry (.sym "cons") (binary "pair" key value) h₂.inv
        (hroom₂.mono (by decide)) (hcons₀.extend (h₁.trans h₂)) hp as ⟨consHead, s₃, h₃, hc⟩
      have hroom₃ : Room s₃ 1 := h₃.room hroom₂
      step with allocate_application nm ranks s₃ consHead result (.app (.sym "cons") (binary "pair" key value))
        (sourceRows (pairs.drop remaining.val)) h₃.inv hroom₃ hc
        (hresult.extend ((h₁.trans h₂).trans h₃)) as ⟨root, s₄, h₄, hroot⟩
      have hs₄ := (((hg.trans h₁).trans h₂).trans h₃).trans h₄
      have he : 4 * (rows.val.length - remaining.val) + 1 + 1 + 1 + 1 =
          4 * (rows.val.length - index.val) := by scalar_tac
      have heq : remaining.val = index.val + 1 := by scalar_tac
      refine ⟨⟨hik.le, he ▸ hs₄, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hip, hlayout, ← heq]
      exact hroot
    · rename_i hz
      have hn : remaining.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa [hn] using hg, by simpa [hn] using hresult⟩
  · refine ⟨by scalar_tac, ?_, ?_⟩
    · simpa using Growth.refl arena hi
    · have hdrop : pairs.drop rows.len.val = [] := by
        apply List.drop_eq_nil_of_le
        scalar_tac
      change RankedAt nm ranks arena.nodes.val base.val (sourceRows (pairs.drop rows.len.val))
      rw [hdrop]
      exact hbase

def EncodeCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (fuel : Usize) (pairs : List Pair) (out : core.result.Result store.TermId canonical_map.Error)
    (s : store.Store) : Prop :=
  match out with
  | .Ok id => 3 + 4 * pairs.length ≤ fuel.val ∧ Growth arena s (3 + 4 * pairs.length) ∧
      RankedAt nm ranks s.nodes.val id.val (sourceRows pairs)
  | .Err .CapacityLimit => fuel.val < 3 + 4 * pairs.length ∧ s = arena
  | .Err _ => False

theorem encode_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (symbols : canonical_map.Symbols) (fuel : Usize)
    (pairs : List Pair) (hsy : SymbolsAt nm symbols) (hcover : TagRanks ranks symbols)
    (hi : Inv arena) (hr : Room arena fuel.val) (hrows : RowsAt nm ranks arena.nodes.val rows.val pairs) :
    canonical_map.encode_rows arena rows symbols fuel ⦃ out s => EncodeCheck nm ranks arena fuel pairs out s ⦄ := by
  have hlen := hrows.length_eq
  unfold canonical_map.encode_rows
  split
  · rename_i ht
    rw [WP.spec_ok]
    exact ⟨by scalar_tac, rfl⟩
  · rename_i ht
    step with Usize.sub_spec (x := fuel) (y := 3#usize) (by scalar_tac) as ⟨margin, hm⟩
    step with Usize.div_spec margin (y := 4#usize) (by decide) as ⟨slots, hslots⟩
    split
    · rename_i hlt
      rw [WP.spec_ok]
      exact ⟨by scalar_tac, rfl⟩
    · rename_i hle
      have hneeded : 3 + 4 * rows.val.length ≤ fuel.val := by scalar_tac
      have ha := hr.mono hneeded
      step with allocate_symbol nm ranks arena symbols.cons "cons" hi (ha.mono (by omega))
        hsy.cons hcover.2.1 as ⟨cons, s₁, h₁, hc⟩
      have ha₁ : Room s₁ (2 + 4 * rows.val.length) := h₁.room (by simpa only [← Nat.add_assoc] using ha)
      step with allocate_symbol nm ranks s₁ symbols.pair "pair" h₁.inv (ha₁.mono (by omega))
        hsy.pair hcover.2.2 as ⟨pair, s₂, h₂, hp⟩
      have ha₂ : Room s₂ (1 + 4 * rows.val.length) := h₂.room (by simpa only [← Nat.add_assoc] using ha₁)
      step with allocate_symbol nm ranks s₂ symbols.nil "nil" h₂.inv (ha₂.mono (by omega))
        hsy.nil hcover.1 as ⟨base, s₃, h₃, hb⟩
      have ha₃ : Room s₃ (4 * rows.val.length) := h₃.room ha₂
      have hg := (h₁.trans h₂).trans h₃
      step with encode_loop_spec nm ranks s₃ rows pairs cons pair base (hrows.extend hg)
        (hc.extend (h₂.trans h₃)) (hp.extend h₃) hb h₃.inv ha₃ as ⟨s₄, id, h₄, hrank⟩
      exact ⟨hlen ▸ hneeded, hlen ▸ hg.trans h₄, hrank⟩

end RwLogVerified.CanonicalMap
