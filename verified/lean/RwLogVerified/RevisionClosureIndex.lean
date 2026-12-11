import RwLogVerified.RevisionClosureNative
import RwLogVerified.FiniteClosure

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec
open RwLog.Optimized.RevisionClosure (Snapshot)

namespace RwLogVerified.RevisionClosure

abbrev Edge := Usize × Usize

def encodeSnapshot (seeds : Slice Usize) (edges : Slice Edge) : Snapshot Usize :=
  ⟨seeds.val.toFinset, edges.val.toFinset⟩

structure IndexAt (vertices : Nat) (index : revision_closure.Index) (source : Snapshot Usize) : Prop where
  seed_size : index.seeds.val.length = vertices
  seed_exact : ∀ x, marked index.seeds.val x = true ↔ x ∈ source.seeds
  edge_exact : index.edges.val.toFinset = source.edges
  edge_bound : ∀ p ∈ index.edges.val, p.1.val < vertices ∧ p.2.val < vertices
  outgoing : RowsAt vertices index.outgoing.deref
  incoming : RowsAt vertices index.incoming.deref
  outgoing_exact : ∀ x y, y ∈ rowAt index.outgoing.deref x ↔ (x, y) ∈ source.edges
  incoming_exact : ∀ x y, x ∈ rowAt index.incoming.deref y ↔ (x, y) ∈ source.edges

def maxSlots : Nat := core.num.Isize.MAX.val.toNat / (8 * (System.Platform.numBits / 8))

theorem max_slots_spec : revision_closure.MAX_SLOTS ⦃ out => out.val = maxSlots ⦄ := by
  unfold revision_closure.MAX_SLOTS
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hsigned⟩
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Usize.BITS, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
        UScalar.max_USize_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  have hb' : bytes.val = System.Platform.numBits / 8 := by
    simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes
  have hmul : (8#usize).val * bytes.val ≤ Usize.max := by
    rw [hb']
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 8#usize) (y := bytes) hmul as ⟨block, hblock⟩
  have hblock' : block.val = 8 * (System.Platform.numBits / 8) := by
    rw [hblock, hb']
  have hnz : block.val ≠ 0 := by rw [hblock']; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := block) hnz as ⟨slots, hslots⟩
  have hsign : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hsigned
  rw [hslots, hsign, hblock', maxSlots]

theorem max_slots_lt : maxSlots < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxSlots, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

def ValidSeeds (vertices : Nat) (seeds : List Usize) : Prop :=
  ∀ key ∈ seeds, key.val < vertices

theorem valid_seeds_spec (vertices : Usize) (seeds : Slice Usize) :
    revision_closure.valid_seeds seeds vertices ⦃ valid =>
      valid = true ↔ ValidSeeds vertices.val seeds.val ⦄ := by
  unfold revision_closure.valid_seeds revision_closure.valid_seeds_loop
  apply loop.spec_decr_nat (fun pos : Usize => seeds.val.length - pos.val)
    (fun pos => pos.val ≤ seeds.val.length ∧ ValidSeeds vertices.val (seeds.val.take pos.val))
  · rintro pos ⟨hp, hvalid⟩
    unfold revision_closure.valid_seeds_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : pos.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds pos hb as ⟨key, hk⟩
      split
      · rename_i hbad
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro h
        have hv := h key (by rw [hk]; exact List.getElem_mem hb)
        scalar_tac
      · rename_i hgood
        have hv : key.val < vertices.val := by scalar_tac
        step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hs : next.val = pos.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro x hx
        rw [hs, List.take_succ_eq_append_getElem hb, ← hk, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hvalid x) (fun e => e.symm ▸ hv)
    · rename_i hge
      have he : pos.val = seeds.val.length := by scalar_tac
      rw [he, List.take_length] at hvalid
      simpa only [WP.spec_ok, true_iff] using hvalid
  · simp [ValidSeeds]

private theorem mark_seeds_spec (vertices : Nat) (seeds : Slice Usize) (bits : Vec Bool)
    (hvalid : ValidSeeds vertices seeds.val) (hbits : bits.val = List.replicate vertices false) :
    revision_closure.make_index_loop0 seeds bits 0#usize ⦃ out =>
      out.val.length = vertices ∧ ∀ x, marked out.val x = true ↔ x ∈ seeds.val ⦄ := by
  unfold revision_closure.make_index_loop0
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Usize => seeds.val.length - state.2.val)
    (fun state => state.2.val ≤ seeds.val.length ∧ state.1.val.length = vertices ∧
      ∀ x, marked state.1.val x = true ↔ x ∈ seeds.val.take state.2.val)
  · rintro ⟨bits, cursor⟩ ⟨hc, hl, hm⟩
    unfold revision_closure.make_index_loop0.body
    dsimp only at hc hl hm ⊢
    split
    · rename_i hlt
      have hb : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hb as ⟨key, hk⟩
      have hv : key.val < bits.val.length := hl ▸ hvalid key (by rw [hk]; exact List.getElem_mem hb)
      step with Vec.index_mut_usize_spec bits key hv as ⟨_, write, _, hwrite⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      have hset : (write true).val = bits.val.set key.val true := by rw [hwrite, Vec.set_val_eq]
      refine ⟨by omega, by simp [hset, hl], ?_, by omega⟩
      intro x
      rw [hset, hs, List.take_succ_eq_append_getElem hb, ← hk, List.mem_append, List.mem_singleton]
      by_cases he : x = key
      · subst x
        simp [marked, List.getElem?_set_self hv]
      · have hne : x.val ≠ key.val := he ∘ UScalar.eq_of_val_eq
        rw [marked, List.getElem?_set_ne hne.symm]
        simpa only [he, or_false, marked] using hm x
    · rename_i hge
      have he : cursor.val = seeds.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hl, by simpa only [he, List.take_length] using hm⟩
  · refine ⟨by simp, by simp [hbits], ?_⟩
    intro x
    change marked bits.val x = true ↔ x ∈ seeds.val.take (0#usize).val
    rw [hbits, marked]
    by_cases hx : x.val < vertices
    · rw [List.getElem?_eq_getElem (by simpa using hx : x.val < (List.replicate vertices false).length)]
      simp
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hx)]
      simp

private theorem copy_edges_spec (edges : Slice Edge) :
    revision_closure.make_index_loop1 edges (Vec.new Edge) (Vec.new Edge) 0#usize ⦃ reversed copied =>
      reversed.val = edges.val.map Prod.swap ∧ copied.val = edges.val ⦄ := by
  unfold revision_closure.make_index_loop1
  apply loop.spec_decr_nat (fun state : Vec Edge × Vec Edge × Usize => edges.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ edges.val.length ∧
      state.1.val = (edges.val.take state.2.2.val).map Prod.swap ∧
      state.2.1.val = edges.val.take state.2.2.val)
  · rintro ⟨reversed, copied, cursor⟩ ⟨hc, hr, hc'⟩
    unfold revision_closure.make_index_loop1.body
    dsimp only at hc hr hc' ⊢
    split
    · rename_i hlt
      have hb : cursor.val < edges.val.length := by scalar_tac
      step with Slice.index_usize_spec edges cursor hb as ⟨edge, he⟩
      obtain ⟨source, target⟩ := edge
      have hrl : reversed.val.length = cursor.val := by
        simp only [hr, List.length_map, List.length_take, Nat.min_eq_left hb.le]
      have hcl : copied.val.length = cursor.val := by
        simp only [hc', List.length_take, Nat.min_eq_left hb.le]
      step with Vec.push_spec reversed (target, source) (by scalar_tac) as ⟨rev, hrev⟩
      step with Vec.push_spec copied (source, target) (by scalar_tac) as ⟨copy, hcopy⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hrev, hr, hs, List.take_succ_eq_append_getElem hb, ← he, List.map_append]
        rfl
      · rw [hcopy, hc', hs, List.take_succ_eq_append_getElem hb, ← he]
    · rename_i hge
      have he : cursor.val = edges.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa only [he, List.take_length] using hr, by simpa only [he, List.take_length] using hc'⟩
  · simp


theorem deref_values {α : Type} (vec : Vec α) : vec.deref.val = vec.val := by
  simp only [Vec.deref, Vec.val, Slice.from_val]

private theorem adj_row (rows : Vec (Vec Usize)) (key : Usize) :
    rowAt rows.deref key = RwLogVerified.FiniteClosure.rowAt rows.val key.val := by
  simp only [rowAt, RwLogVerified.FiniteClosure.rowAt, deref_values]

private theorem validated_rows {vertices : Nat} {edges : List Edge} {rows : Vec (Vec Usize)}
    (h : RwLogVerified.FiniteClosure.RowsAt vertices edges rows.val)
    (he : ∀ p ∈ edges, p.1.val < vertices ∧ p.2.val < vertices) : RowsAt vertices rows.deref := by
  refine ⟨by rw [deref_values]; exact h.size, ?_⟩
  intro row hrow key hk
  rw [deref_values] at hrow
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.1 hrow
  have hsize : rows.val.length ≤ UScalar.max .Usize := by scalar_tac
  rw [UScalar.max] at hsize
  have hi' : i < 2 ^ UScalarTy.Usize.numBits := by omega
  let source := Usize.ofNatCore i hi'
  have hs : source.val = i := Usize.ofNatCore_val_eq hi'
  have hb : source.val < rows.deref.val.length := by rw [deref_values, hs]; exact hi
  have hm : key ∈ rowAt rows.deref source := by
    rw [rowAt_get hb]
    simpa only [deref_values, hs, hir] using hk
  exact (he _ ((h.lookup source key).1 ((adj_row rows source) ▸ hm))).2

def HasCapacity (vertices : Nat) (edges : Slice Edge) (limits : revision_closure.Limits) : Prop :=
  vertices ≤ limits.vertices.val ∧ vertices ≤ maxSlots ∧
    edges.val.length ≤ limits.edges.val ∧ edges.val.length ≤ maxSlots

def ValidInput (vertices : Nat) (seeds : Slice Usize) (edges : Slice Edge) : Prop :=
  ValidSeeds vertices seeds.val ∧ ∀ p ∈ edges.val, p.1.val < vertices ∧ p.2.val < vertices

def IndexOutcome (vertices : Nat) (seeds : Slice Usize) (edges : Slice Edge)
    (limits : revision_closure.Limits)
    (out : core.result.Result revision_closure.Index revision_closure.Error) : Prop :=
  match out with
  | .Err .InsufficientCapacity => ¬HasCapacity vertices edges limits
  | .Err .InvalidVertex => HasCapacity vertices edges limits ∧ ¬ValidInput vertices seeds edges
  | .Ok index => HasCapacity vertices edges limits ∧ ValidInput vertices seeds edges ∧
      IndexAt vertices index (encodeSnapshot seeds edges)

theorem make_index_spec (vertices : Usize) (seeds : Slice Usize) (edges : Slice Edge)
    (limits : revision_closure.Limits) :
    revision_closure.make_index vertices seeds edges limits ⦃ out =>
      IndexOutcome vertices.val seeds edges limits out ⦄ := by
  unfold revision_closure.make_index
  split
  · rename_i h
    rw [WP.spec_ok]
    intro hc
    have hb := hc.1
    scalar_tac
  · rename_i hv
    step with max_slots_spec as ⟨slots, hslots⟩
    split
    · rename_i h
      rw [WP.spec_ok]
      intro hc
      have hb := hc.2.1
      scalar_tac
    · rename_i hs
      split
      · rename_i h
        rw [WP.spec_ok]
        intro hc
        have hb := hc.2.2.1
        scalar_tac
      · rename_i he
        split
        · rename_i h
          rw [WP.spec_ok]
          intro hc
          have hb := hc.2.2.2
          scalar_tac
        · rename_i hes
          have hcap : HasCapacity vertices.val edges limits := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
          step with valid_seeds_spec vertices seeds as ⟨valid, hvalid⟩
          cases valid
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨hcap, fun h => Bool.false_ne_true (hvalid.2 h.1)⟩
          · simp only [↓reduceIte]
            step with RwLogVerified.FiniteClosure.valid_facts_spec edges vertices as ⟨edgeValid, hEdgeValid⟩
            cases edgeValid
            · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              exact ⟨hcap, fun h => Bool.false_ne_true (hEdgeValid.2 h.2)⟩
            · simp only [↓reduceIte]
              have hgood : ValidInput vertices.val seeds edges := ⟨hvalid.1 rfl, hEdgeValid.1 rfl⟩
              step with empty_membership_spec vertices as ⟨bits, hbits⟩
              step with mark_seeds_spec vertices.val seeds bits hgood.1 hbits as ⟨seedBits, hlen, hmarked⟩
              step with copy_edges_spec edges as ⟨reversed, copied, reversedEq, copiedEq⟩
              step with RwLogVerified.FiniteClosure.adjacency_spec vertices edges hgood.2 as ⟨outgoing, hout⟩
              have hrev : ∀ p ∈ reversed.deref.val, p.1.val < vertices.val ∧ p.2.val < vertices.val := by
                intro p hp
                rw [deref_values, reversedEq, List.mem_map] at hp
                obtain ⟨entry, hm, rfl⟩ := hp
                exact ⟨(hgood.2 entry hm).2, (hgood.2 entry hm).1⟩
              step with RwLogVerified.FiniteClosure.adjacency_spec vertices reversed.deref hrev as ⟨incoming, hin⟩
              refine ⟨hcap, hgood, ⟨hlen, ?_, by simp [copiedEq, encodeSnapshot], ?_,
                validated_rows hout hgood.2, validated_rows hin hrev, ?_, ?_⟩⟩
              · intro x
                exact (hmarked x).trans List.mem_toFinset.symm
              · intro p hp
                exact hgood.2 p (copiedEq ▸ hp)
              · intro x y
                rw [adj_row, hout.lookup]
                exact List.mem_toFinset.symm
              · intro x y
                rw [adj_row, hin.lookup, deref_values, reversedEq]
                change (y, x) ∈ edges.val.map Prod.swap ↔ (x, y) ∈ edges.val.toFinset
                rw [List.mem_toFinset, List.mem_map]
                constructor
                · rintro ⟨edge, he, heq⟩
                  have hp : edge = (x, y) := by simpa only [Prod.swap_swap, Prod.swap_prod_mk] using congrArg Prod.swap heq
                  exact hp ▸ he
                · exact fun he => ⟨(x, y), he, rfl⟩

end RwLogVerified.RevisionClosure
