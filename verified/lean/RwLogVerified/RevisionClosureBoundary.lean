import RwLogVerified.RevisionClosureNative

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.RevisionClosure

private theorem marked_get {bits : List Bool} {key : Usize} (h : key.val < bits.length) :
    marked bits key = bits[key.val] := by
  simp only [marked, List.getElem?_eq_getElem h, Option.getD_some]

def Retained (oldKnown region : Slice Bool) (key : Usize) : Prop :=
  marked oldKnown.val key = true ∧ marked region.val key = false

theorem retained_predecessor_spec (vertices : Nat) (row : Slice Usize) (oldKnown region : Slice Bool)
    (ho : oldKnown.val.length = vertices) (hr : region.val.length = vertices)
    (hrow : ∀ x ∈ row.val, x.val < vertices) :
    revision_closure.retained_predecessor row oldKnown region ⦃ found =>
      found = true ↔ ∃ x ∈ row.val, Retained oldKnown region x ⦄ := by
  unfold revision_closure.retained_predecessor revision_closure.retained_predecessor_loop
  apply loop.spec_decr_nat (fun cursor : Usize => row.val.length - cursor.val)
    (fun cursor => cursor.val ≤ row.val.length ∧
      ∀ x ∈ row.val.take cursor.val, ¬Retained oldKnown region x)
  · rintro cursor ⟨hc, hnone⟩
    unfold revision_closure.retained_predecessor_loop.body
    dsimp only
    split
    · rename_i hlt
      have hbound : cursor.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row cursor hbound as ⟨key, hk⟩
      have hmem : key ∈ row.val := by simpa only [← hk] using List.getElem_mem hbound
      have hkey := hrow key hmem
      have hold : key.val < oldKnown.val.length := ho ▸ hkey
      have hregion : key.val < region.val.length := hr ▸ hkey
      have advance (hno : ¬Retained oldKnown region key) (next : Usize)
          (hs : next.val = cursor.val + 1) : next.val ≤ row.val.length ∧
            (∀ x ∈ row.val.take next.val, ¬Retained oldKnown region x) ∧
              row.val.length - next.val < row.val.length - cursor.val := by
        refine ⟨by omega, ?_, by omega⟩
        intro x hx
        rw [hs, List.take_succ_eq_append_getElem hbound, ← hk, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hnone x) (fun e => e.symm ▸ hno)
      step with Slice.index_usize_spec oldKnown key hold as ⟨old, hOld⟩
      have hOld' : marked oldKnown.val key = old := (marked_get hold).trans hOld.symm
      cases old
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact advance (by simp [Retained, hOld']) next (by scalar_tac)
      · simp only [↓reduceIte]
        step with Slice.index_usize_spec region key hregion as ⟨affected, ha⟩
        have ha' : marked region.val key = affected := (marked_get hregion).trans ha.symm
        cases affected
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, true_iff]
          exact ⟨key, hmem, hOld', ha'⟩
        · simp only [↓reduceIte]
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact advance (by simp [Retained, ha']) next (by scalar_tac)
    · rename_i hge
      have hd : cursor.val = row.val.length := by scalar_tac
      rw [hd, List.take_length] at hnone
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨x, hx, hRetained⟩
      exact hnone x hx hRetained
  · simp


def Supported (seeds : Vec Bool) (rows : Slice (Vec Usize)) (oldKnown region : Slice Bool)
    (key : Usize) : Prop :=
  (∃ prior ∈ rowAt rows key, Retained oldKnown region prior) ∨ marked seeds.val key = true

private theorem boundary_publish_spec (vertices : Nat) (queue : revision_closure.Queue)
    (seeds : Vec Bool) (key : Usize) (found : Bool) (hsize : seeds.val.length = vertices)
    (hq : QueueAt vertices queue) (hk : key.val < vertices) (hcap : vertices < Usize.max) :
    (if found then revision_closure.Queue.add queue key else do
      let bit ← seeds.index_usize key
      if bit then revision_closure.Queue.add queue key else ok queue) ⦃ out =>
      QueueAt vertices out ∧
        Adds queue.facts.val (fun x => x = key ∧ (found = true ∨ marked seeds.val x = true)) out.facts.val ⦄ := by
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte, false_or]
    have hb : key.val < seeds.val.length := hsize ▸ hk
    step with Vec.index_usize_spec seeds key hb as ⟨bit, hv⟩
    have hm : marked seeds.val key = bit := (marked_get hb).trans hv.symm
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hq, (Adds.none _).congr fun x => ?_⟩
      simp only [false_iff]
      rintro ⟨rfl, h⟩
      simp [hm] at h
    · simp only [↓reduceIte]
      step with queue_add_spec vertices queue key hq hk hcap as ⟨out, ho, ha⟩
      exact ⟨ho, ha.congr fun _ => ⟨fun e => ⟨e, e.symm ▸ hm⟩, And.left⟩⟩
  · simp only [↓reduceIte, true_or, and_true]
    exact queue_add_spec vertices queue key hq hk hcap

theorem repair_seeds_spec (vertices : Nat) (current : revision_closure.Index)
    (oldKnown : Slice Bool) (region : revision_closure.Queue)
    (hseed : current.seeds.val.length = vertices) (hrows : RowsAt vertices current.incoming.deref)
    (hold : oldKnown.val.length = vertices) (hr : QueueAt vertices region)
    (hcap : vertices < Usize.max) :
    revision_closure.repair_seeds current oldKnown region ⦃ out =>
      QueueAt vertices out ∧ ∀ x, x ∈ out.facts.val ↔
        x ∈ region.facts.val ∧ Supported current.seeds current.incoming.deref oldKnown region.seen.deref x ⦄ := by
  unfold revision_closure.repair_seeds
  step with queue_new_spec current.seeds.len as ⟨queue, hq, he⟩
  have hq' : QueueAt vertices queue := by simpa [hseed] using hq
  unfold revision_closure.repair_seeds_loop
  let allowed := Supported current.seeds current.incoming.deref oldKnown region.seen.deref
  apply loop.spec_decr_nat
    (fun state : revision_closure.Queue × Usize => region.facts.val.length - state.2.val)
    (fun state => state.2.val ≤ region.facts.val.length ∧ QueueAt vertices state.1 ∧
      ∀ x, x ∈ state.1.facts.val ↔ x ∈ region.facts.val.take state.2.val ∧ allowed x)
  · rintro ⟨queue, cursor⟩ ⟨hc, hw, hmem⟩
    unfold revision_closure.repair_seeds_loop.body
    dsimp only at hc hw hmem ⊢
    simp only [Vec.index_slice_index]
    split
    · rename_i hlt
      have hb : cursor.val < region.facts.val.length := by scalar_tac
      step with Vec.index_usize_spec region.facts cursor hb as ⟨key, hk⟩
      have hx : key ∈ region.facts.val := by simpa only [← hk] using List.getElem_mem hb
      have hv := hr.within key hx
      have hin : key.val < current.incoming.val.length := by simpa [Vec.deref, Vec.val] using
        (hrows.size ▸ hv : key.val < current.incoming.deref.val.length)
      step with Vec.index_usize_spec current.incoming key hin as ⟨row, hrow⟩
      have hrowmem : row ∈ current.incoming.deref.val := by
        have : row ∈ current.incoming.val := by simpa only [← hrow] using List.getElem_mem hin
        simpa only [Vec.deref, Vec.val, Slice.from_val] using this
      have hsize : region.seen.deref.val.length = vertices := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hr.size
      have hvalid : ∀ x ∈ row.deref.val, x.val < vertices := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hrows.targets row hrowmem
      step with retained_predecessor_spec vertices row.deref oldKnown region.seen.deref hold hsize hvalid
        as ⟨found, hf⟩
      step with boundary_publish_spec vertices queue current.seeds key found hseed hw hv hcap
        as ⟨out, ho, ha⟩
      have hin' : key.val < current.incoming.deref.val.length := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hin
      have hrow' : rowAt current.incoming.deref key = row.deref.val := by
        rw [rowAt_get hin']
        simp only [Vec.deref, Vec.val, Slice.from_val] at hrow ⊢
        rw [hrow]
      have hfound : found = true ↔ ∃ prior ∈ rowAt current.incoming.deref key,
          Retained oldKnown region.seen.deref prior := by rw [hrow']; exact hf
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ho, ?_, by omega⟩
      intro x
      rw [ha.exact_mem, hmem, hs, List.take_succ_eq_append_getElem hb, ← hk, List.mem_append,
        List.mem_singleton, or_and_right]
      apply or_congr Iff.rfl
      constructor <;> rintro ⟨rfl, hp⟩
      · exact ⟨rfl, (or_congr hfound Iff.rfl).1 hp⟩
      · exact ⟨rfl, (or_congr hfound Iff.rfl).2 hp⟩
    · rename_i hge
      have he : cursor.val = region.facts.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hw, by simpa only [he, List.take_length] using hmem⟩
  · exact ⟨by simp, hq', by simp [he]⟩


def retainedList (old : List Usize) (region : Slice Bool) : List Usize :=
  old.filter fun key => !marked region.val key

private theorem retain_one_spec (vertices : Nat) (queue : revision_closure.Queue) (list : Vec Usize)
    (key : Usize) (affected : Bool) (hq : QueueAt vertices queue)
    (hkey : key.val < vertices) (hcap : vertices < Usize.max) (hlist : list.val.length < Usize.max) :
    (if affected then ok (queue, list) else do
      let known ← revision_closure.Queue.add queue key
      let retained ← list.push key
      ok (known, retained)) ⦃ known retained =>
      QueueAt vertices known ∧
      Adds queue.facts.val (fun x => x = key ∧ affected = false) known.facts.val ∧
      retained.val = list.val ++ if affected then [] else [key] ⦄ := by
  cases affected
  · simp only [Bool.false_eq_true, ↓reduceIte, and_true]
    step with queue_add_spec vertices queue key hq hkey hcap as ⟨out, ho, ha⟩
    step with Vec.push_spec list key hlist as ⟨more, hm⟩
    exact ⟨ho, ha, hm⟩
  · simp only [↓reduceIte, WP.spec_ok, Bool.true_eq_false, and_false, List.append_nil]
    exact ⟨hq, Adds.none _, rfl⟩

theorem retain_spec (vertices : Nat) (old : Slice Usize) (region : Slice Bool)
    (known : revision_closure.Queue) (hq : QueueAt vertices known)
    (hregion : region.val.length = vertices) (hold : ∀ key ∈ old.val, key.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.retain old region known ⦃ retained out =>
      QueueAt vertices out ∧ Adds known.facts.val (· ∈ retained.val) out.facts.val ∧
        retained.val = retainedList old.val region ⦄ := by
  unfold revision_closure.retain revision_closure.retain_loop
  let initial := known.facts.val
  apply loop.spec_decr_nat
    (fun state : revision_closure.Queue × Vec Usize × Usize => old.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ old.val.length ∧ QueueAt vertices state.1 ∧
      Adds initial (· ∈ state.2.1.val) state.1.facts.val ∧
      state.2.1.val = retainedList (old.val.take state.2.2.val) region)
  · rintro ⟨known, retained, cursor⟩ ⟨hc, hw, ha, hr⟩
    unfold revision_closure.retain_loop.body
    dsimp only at hc hw ha hr ⊢
    split
    · rename_i hlt
      have hb : cursor.val < old.val.length := by scalar_tac
      step with Slice.index_usize_spec old cursor hb as ⟨key, hk⟩
      have hmem : key ∈ old.val := by simpa only [← hk] using List.getElem_mem hb
      have hkey := hold key hmem
      have hin : key.val < region.val.length := hregion ▸ hkey
      step with Slice.index_usize_spec region key hin as ⟨affected, haff⟩
      have hm : marked region.val key = affected := (marked_get hin).trans haff.symm
      have hlen : retained.val.length ≤ cursor.val := by
        rw [hr]
        exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
      have hlist : retained.val.length < Usize.max := by scalar_tac
      step with retain_one_spec vertices known retained key affected hw hkey hcap hlist
        as ⟨out, list, ho, hadd, hmore⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ho, (ha.then hadd).congr (fun x => ?_), ?_, by omega⟩
      · rw [hmore, List.mem_append]
        apply or_congr Iff.rfl
        cases affected <;> simp
      · rw [hmore, hr, hs, List.take_succ_eq_append_getElem hb, ← hk]
        simp only [retainedList, List.filter_append]
        cases affected <;> simp [hm]
    · rename_i hge
      have he : cursor.val = old.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hw, ha, by simpa only [he, List.take_length] using hr⟩
  · exact ⟨by simp, hq, (Adds.none _).congr (by simp), by simp [retainedList]⟩

end RwLogVerified.RevisionClosure
