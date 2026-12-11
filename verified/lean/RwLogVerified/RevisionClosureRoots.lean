import RwLogVerified.RevisionClosureNative

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.RevisionClosure

private theorem contains_spec (row : Slice Usize) (target : Usize) :
    revision_closure.contains row target ⦃ found =>
      found = true ↔ target ∈ row.val ⦄ := by
  unfold revision_closure.contains revision_closure.contains_loop
  apply loop.spec_decr_nat (fun cursor : Usize => row.val.length - cursor.val)
    (fun cursor => cursor.val ≤ row.val.length ∧ target ∉ row.val.take cursor.val)
  · rintro cursor ⟨hc, hnone⟩
    unfold revision_closure.contains_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : cursor.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row cursor hb as ⟨key, hk⟩
      split
      · rename_i he
        simp only [WP.spec_ok, true_iff]
        simpa only [← he, hk] using List.getElem_mem hb
      · rename_i he
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hs : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hs, List.take_succ_eq_append_getElem hb, ← hk, List.mem_append, List.mem_singleton]
        exact fun h => h.elim hnone (fun e => he e.symm)
    · rename_i hge
      have he : cursor.val = row.val.length := by scalar_tac
      rw [he, List.take_length] at hnone
      simpa only [WP.spec_ok, Bool.false_eq_true, false_iff] using hnone
  · simp

private theorem conditional_add_spec (vertices : Nat) (queue : revision_closure.Queue)
    (key : Usize) (add : Prop) [Decidable add] (hq : QueueAt vertices queue)
    (hk : key.val < vertices) (hcap : vertices < Usize.max) :
    (if add then revision_closure.Queue.add queue key else ok queue) ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x = key ∧ add) out.facts.val ⦄ := by
  split
  · rename_i h
    simpa only [h, and_true] using queue_add_spec vertices queue key hq hk hcap
  · rename_i h
    rw [WP.spec_ok]
    exact ⟨hq, (Adds.none _).congr (by simp [h])⟩

private theorem add_absent_spec (vertices : Nat) (queue : revision_closure.Queue)
    (key : Usize) (found : Bool) (hq : QueueAt vertices queue)
    (hk : key.val < vertices) (hcap : vertices < Usize.max) :
    (if found then ok queue else revision_closure.Queue.add queue key) ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x = key ∧ found = false) out.facts.val ⦄ := by
  cases found
  · simpa only [Bool.false_eq_true, ↓reduceIte, and_true] using queue_add_spec vertices queue key hq hk hcap
  · simp only [↓reduceIte, WP.spec_ok, Bool.true_eq_false, and_false]
    exact ⟨hq, Adds.none _⟩

def ChangedTarget (edges : List (Usize × Usize)) (other : Slice (Vec Usize)) (target : Usize) : Prop :=
  ∃ source, (source, target) ∈ edges ∧ target ∉ rowAt other source

private theorem changedTarget_append {edges : List (Usize × Usize)} {other : Slice (Vec Usize)}
    {source target x : Usize} :
    ChangedTarget (edges ++ [(source, target)]) other x ↔
      ChangedTarget edges other x ∨ x = target ∧ target ∉ rowAt other source := by
  simp only [ChangedTarget, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨y, h, hn⟩
    rcases h with he | ⟨rfl, rfl⟩
    · exact Or.inl ⟨y, he, hn⟩
    · exact Or.inr ⟨rfl, hn⟩
  · rintro (⟨y, he, hn⟩ | ⟨rfl, hn⟩)
    · exact ⟨y, Or.inl he, hn⟩
    · exact ⟨source, Or.inr ⟨rfl, rfl⟩, hn⟩

theorem changed_edge_targets_spec (vertices : Nat) (queue : revision_closure.Queue)
    (edges : Slice (Usize × Usize)) (other : Slice (Vec Usize))
    (hq : QueueAt vertices queue) (hsize : other.val.length = vertices)
    (hedge : ∀ p ∈ edges.val, p.1.val < vertices ∧ p.2.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.changed_edge_targets queue edges other ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (ChangedTarget edges.val other) out.facts.val ⦄ := by
  unfold revision_closure.changed_edge_targets revision_closure.changed_edge_targets_loop
  let initial := queue.facts.val
  apply loop.spec_decr_nat
    (fun state : revision_closure.Queue × Usize => edges.val.length - state.2.val)
    (fun state => state.2.val ≤ edges.val.length ∧ QueueAt vertices state.1 ∧
      Adds initial (ChangedTarget (edges.val.take state.2.val) other) state.1.facts.val)
  · rintro ⟨queue, cursor⟩ ⟨hc, hw, ha⟩
    unfold revision_closure.changed_edge_targets_loop.body
    dsimp only at hc hw ha ⊢
    split
    · rename_i hlt
      have hb : cursor.val < edges.val.length := by scalar_tac
      step with Slice.index_usize_spec edges cursor hb as ⟨pair, hv⟩
      obtain ⟨source, target⟩ := pair
      have hmem : (source, target) ∈ edges.val := by simpa only [← hv] using List.getElem_mem hb
      obtain ⟨hsource, htarget⟩ := hedge _ hmem
      have hs : source.val < other.val.length := hsize ▸ hsource
      step with Slice.index_usize_spec other source hs as ⟨row, hrow⟩
      step with contains_spec row.deref target as ⟨found, hf⟩
      have hf' : found = false ↔ target ∉ rowAt other source := by
        rw [rowAt_get hs, ← hrow]
        have h : found = true ↔ target ∈ row.val := by
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hf
        cases found <;> simp_all
      step with add_absent_spec vertices queue target found hw htarget hcap as ⟨out, ho, ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ho, (ha.then ha').congr fun x => ?_, by omega⟩
      rw [hnext, List.take_succ_eq_append_getElem hb, ← hv, changedTarget_append, hf']
    · rename_i hge
      have he : cursor.val = edges.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hw, by simpa only [he, List.take_length] using ha⟩
  · refine ⟨by simp, hq, (Adds.none _).congr ?_⟩
    simp [ChangedTarget]


def ChangedSeed (old current : Vec Bool) (key : Usize) : Prop :=
  marked old.val key ≠ marked current.val key

private theorem changed_seed_loop_spec (vertices : Nat) (old : Vec Bool)
    (current : revision_closure.Index) (queue : revision_closure.Queue)
    (ho : old.val.length = vertices) (hc : current.seeds.val.length = vertices)
    (hq : QueueAt vertices queue) (he : queue.facts.val = []) (hcap : vertices < Usize.max) :
    revision_closure.changed_roots_loop old current queue 0#usize ⦃ out roots =>
      out = current ∧ QueueAt vertices roots ∧
        ∀ x, x ∈ roots.facts.val ↔ x.val < vertices ∧ ChangedSeed old current.seeds x ⦄ := by
  unfold revision_closure.changed_roots_loop
  apply loop.spec_decr_nat
    (fun state : revision_closure.Queue × Usize => vertices - state.2.val)
    (fun state => state.2.val ≤ vertices ∧ QueueAt vertices state.1 ∧
      ∀ x, x ∈ state.1.facts.val ↔ x.val < state.2.val ∧ ChangedSeed old current.seeds x)
  · rintro ⟨roots, vertex⟩ ⟨hi, hw, hr⟩
    unfold revision_closure.changed_roots_loop.body
    dsimp only at hi hw hr ⊢
    simp only [Vec.index_slice_index]
    split
    · rename_i hlt
      have hb : vertex.val < old.val.length := by scalar_tac
      have hv : vertex.val < vertices := ho ▸ hb
      have hc' : vertex.val < current.seeds.val.length := hc ▸ hv
      step with Vec.index_usize_spec old vertex hb as ⟨before, hb'⟩
      step with Vec.index_usize_spec current.seeds vertex hc' as ⟨after, ha'⟩
      have hj : ChangedSeed old current.seeds vertex ↔ (before != after) = true := by
        simp only [ChangedSeed, marked, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hc',
          Option.getD_some, ← hb', ← ha']
        cases before <;> cases after <;> decide
      step with conditional_add_spec vertices roots vertex ((before != after) = true) hw hv hcap as ⟨out, hout, ha⟩
      step with Usize.add_spec (x := vertex) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = vertex.val + 1 := by scalar_tac
      refine ⟨by omega, hout, ?_, by omega⟩
      intro x
      rw [ha.exact_mem, hr, ← hj, hs]
      have heq : x.val = vertex.val ↔ x = vertex := ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      rw [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, heq, or_and_right]
      apply or_congr Iff.rfl
      constructor <;> rintro ⟨rfl, hh⟩ <;> exact ⟨rfl, hh⟩
    · rename_i hge
      have hf : vertex.val = vertices := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, hw, by simpa only [hf] using hr⟩
  · exact ⟨by simp, hq, by simp [he]⟩

private theorem changedSeed_within (vertices : Nat) (old current : Vec Bool)
    (ho : old.val.length = vertices) (hc : current.val.length = vertices) (x : Usize)
    (h : ChangedSeed old current x) : x.val < vertices := by
  by_contra! hbad
  have hb₁ : old.val.length ≤ x.val := ho ▸ hbad
  have hb₂ : current.val.length ≤ x.val := hc ▸ hbad
  exact h (by simp [marked, List.getElem?_eq_none hb₁, List.getElem?_eq_none hb₂])

theorem changed_roots_spec (vertices : Nat) (old current : revision_closure.Index)
    (ho : old.seeds.val.length = vertices) (hc : current.seeds.val.length = vertices)
    (hor : old.outgoing.val.length = vertices) (hcr : current.outgoing.val.length = vertices)
    (hoe : ∀ p ∈ old.edges.val, p.1.val < vertices ∧ p.2.val < vertices)
    (hce : ∀ p ∈ current.edges.val, p.1.val < vertices ∧ p.2.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.changed_roots old current ⦃ out =>
      QueueAt vertices out ∧
      ∀ x, x ∈ out.facts.val ↔ ChangedSeed old.seeds current.seeds x ∨
        ChangedTarget old.edges.val current.outgoing.deref x ∨
        ChangedTarget current.edges.val old.outgoing.deref x ⦄ := by
  unfold revision_closure.changed_roots
  step with queue_new_spec old.seeds.len as ⟨queue, hq, hqnil⟩
  have hq' : QueueAt vertices queue := by simpa [ho] using hq
  step with changed_seed_loop_spec vertices old.seeds current queue ho hc hq' hqnil hcap
    as ⟨index, roots, hindex, hw, hr⟩
  subst index
  step with changed_edge_targets_spec vertices roots old.edges.deref current.outgoing.deref hw
      (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hcr)
      (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hoe) hcap
    as ⟨out, hout, ha⟩
  step with changed_edge_targets_spec vertices out current.edges.deref old.outgoing.deref hout
      (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hor)
      (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hce) hcap
    as ⟨final, hf, hb⟩
  refine ⟨hf, fun x => ?_⟩
  rw [hb.exact_mem, ha.exact_mem, hr, or_assoc]
  suffices h : (x.val < vertices ∧ ChangedSeed old.seeds current.seeds x) ↔
      ChangedSeed old.seeds current.seeds x by
    simpa only [Vec.deref, Vec.val, Slice.from_val] using
      (or_congr h (Iff.rfl :
        (ChangedTarget old.edges.deref.val current.outgoing.deref x ∨
          ChangedTarget current.edges.deref.val old.outgoing.deref x) ↔ _))
  exact ⟨And.right, fun h => ⟨changedSeed_within vertices old.seeds current.seeds ho hc x h, h⟩⟩

end RwLogVerified.RevisionClosure
