import RwlogCore.Funs
import RwLog.Optimized.RevisionClosure

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.RevisionClosure

def marked (seen : List Bool) (key : Usize) : Bool :=
  seen[key.val]?.getD false

structure QueueAt (vertices : Nat) (queue : revision_closure.Queue) : Prop where
  size : queue.seen.val.length = vertices
  unique : queue.facts.val.Nodup
  within : ∀ key ∈ queue.facts.val, key.val < vertices
  lookup : ∀ key, marked queue.seen.val key = true ↔ key ∈ queue.facts.val

theorem QueueAt.length_le {vertices : Nat} {queue : revision_closure.Queue}
    (h : QueueAt vertices queue) : queue.facts.val.length ≤ vertices := by
  let keys := queue.facts.val.map (fun k => k.val)
  have hi : Function.Injective (fun k : Usize => k.val) := fun a b e => UScalar.eq_of_val_eq e
  have hn : keys.Nodup := List.Nodup.map hi h.unique
  have hm : keys.toFinset ⊆ Finset.range vertices := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    exact Finset.mem_range.2 (h.within x hx)
  have hc := Finset.card_le_card hm
  rw [List.toFinset_card_of_nodup hn, Finset.card_range] at hc
  simpa [keys] using hc

structure Adds (old : List Usize) (extra : Usize → Prop) (out : List Usize) : Prop where
  order : old <+: out
  exact_mem : ∀ x, x ∈ out ↔ x ∈ old ∨ extra x

theorem Adds.keep {old extra out} (h : Adds old extra out) {x : Usize} (hx : x ∈ old) : x ∈ out :=
  (h.exact_mem x).2 (Or.inl hx)

theorem Adds.none (old : List Usize) : Adds old (fun _ => False) old :=
  ⟨List.prefix_refl _, by simp⟩

theorem Adds.congr {old extra extra' out} (a : Adds old extra out)
    (h : ∀ x, extra x ↔ extra' x) : Adds old extra' out :=
  ⟨a.order, fun x => (a.exact_mem x).trans (or_congr Iff.rfl (h x))⟩

theorem Adds.then {old middle out first second}
    (a : Adds old first middle) (b : Adds middle second out) :
    Adds old (fun x => first x ∨ second x) out :=
  ⟨a.order.trans b.order, fun x => by rw [b.exact_mem, a.exact_mem, or_assoc]⟩

theorem empty_membership_spec (slots : Usize) : finite_closure.empty_membership slots ⦃ out =>
    out.val = List.replicate slots.val false ⦄ := by
  unfold finite_closure.empty_membership finite_closure.empty_membership_loop
  apply loop.spec_decr_nat (fun bits : Vec Bool => slots.val - bits.val.length)
    (fun bits => bits.val.length ≤ slots.val ∧ ∀ b ∈ bits.val, b = false)
  · rintro bits ⟨hbound, hall⟩
    unfold finite_closure.empty_membership_loop.body
    dsimp only
    split
    · rename_i hlt
      have hcap : bits.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec bits false hcap as ⟨more, hmore⟩
      have hlen : more.val.length = bits.val.length + 1 := by simp [hmore]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro bit hbit
      rw [hmore, List.mem_append, List.mem_singleton] at hbit
      exact hbit.elim (hall bit) id
    · rename_i hge
      have hlen : bits.val.length = slots.val := by scalar_tac
      rw [WP.spec_ok, ← hlen]
      exact List.eq_replicate_of_mem hall
  · simp


theorem queue_new_spec (vertices : Usize) : revision_closure.Queue.new vertices ⦃ out =>
    QueueAt vertices.val out ∧ out.facts.val = [] ⦄ := by
  unfold revision_closure.Queue.new
  step with empty_membership_spec vertices as ⟨bits, hbits⟩
  refine ⟨⟨by simp [hbits], by simp, by simp, ?_⟩, rfl⟩
  intro key
  change marked bits.val key = true ↔ key ∈ []
  rw [hbits, marked]
  by_cases h : key.val < vertices.val
  · simp [List.getElem?_eq_getElem (by simpa using h : key.val < (List.replicate vertices.val false).length)]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp

theorem queue_add_spec (vertices : Nat) (queue : revision_closure.Queue) (key : Usize)
    (h : QueueAt vertices queue) (hkey : key.val < vertices) (hcap : vertices < Usize.max) :
    revision_closure.Queue.add queue key ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (· = key) out.facts.val ⦄ := by
  have hpos : key.val < queue.seen.val.length := h.size ▸ hkey
  unfold revision_closure.Queue.add
  simp only [Vec.index_slice_index, Vec.index_mut_slice_index]
  step with Vec.index_usize_spec queue.seen key hpos as ⟨had, hhad⟩
  have hb : marked queue.seen.val key = had := by
    simp [marked, List.getElem?_eq_getElem hpos, ← hhad]
  cases had
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : key ∉ queue.facts.val := by
      rw [← h.lookup, hb]
      decide
    step with Vec.index_mut_usize_spec queue.seen key hpos as ⟨_, write, _, hwrite⟩
    step with Vec.push_spec queue.facts key (h.length_le.trans_lt hcap) as ⟨more, hmore⟩
    have hset : (write true).val = queue.seen.val.set key.val true := by
      rw [hwrite, Vec.set_val_eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [hset, h.size]
    · rw [hmore, List.nodup_append]
      refine ⟨h.unique, by simp, ?_⟩
      intro x hx y hy e
      rw [List.mem_singleton] at hy
      exact hnot ((e.trans hy) ▸ hx)
    · intro x hx
      rw [hmore, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (h.within x) (fun e => e.symm ▸ hkey)
    · intro x
      change marked (write true).val x = true ↔ x ∈ more.val
      rw [hset, hmore, List.mem_append, List.mem_singleton]
      by_cases he : x = key
      · subst x
        simp [marked, List.getElem?_set_self hpos]
      · have hv : x.val ≠ key.val := he ∘ UScalar.eq_of_val_eq
        rw [marked, List.getElem?_set_ne hv.symm]
        simpa only [he, or_false, marked] using h.lookup x
    · refine ⟨⟨[key], hmore.symm⟩, ?_⟩
      intro x; simp [hmore]
  · simp only [↓reduceIte, WP.spec_ok]
    have hmem := (h.lookup key).1 hb
    refine ⟨h, List.prefix_refl _, ?_⟩
    intro x
    exact ⟨Or.inl, fun hx => hx.elim id (fun e => e.symm ▸ hmem)⟩


def Allowed (allowed : Slice Bool) (key : Usize) : Prop :=
  allowed.val = [] ∨ marked allowed.val key = true

private theorem maybe_add_spec (vertices : Nat) (queue : revision_closure.Queue) (key : Usize)
    (allowed : Slice Bool) (hma : allowed.val = [] ∨ allowed.val.length = vertices)
    (h : QueueAt vertices queue) (hkey : key.val < vertices) (hcap : vertices < Usize.max) :
    (do
      let empty ← core.slice.Slice.is_empty allowed
      if empty then revision_closure.Queue.add queue key else do
        let bit ← allowed.index_usize key
        if bit then revision_closure.Queue.add queue key else ok queue) ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x = key ∧ Allowed allowed x) out.facts.val ⦄ := by
  step with core.slice.Slice.is_empty_spec allowed as ⟨empty, hempty⟩
  by_cases he : allowed.val = []
  · have ht : empty = true := by simpa [he] using hempty
    simp only [ht, ↓reduceIte]
    step with queue_add_spec vertices queue key h hkey hcap as ⟨out, hq, ha⟩
    exact ⟨hq, ha.congr fun x => by simp [Allowed, he]⟩
  · have hf : empty = false := by simpa [List.length_eq_zero_iff, he] using hempty
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hb : key.val < allowed.val.length := (hma.resolve_left he) ▸ hkey
    step with Slice.index_usize_spec allowed key hb as ⟨bit, hbit⟩
    have hm : marked allowed.val key = bit := by simp [marked, List.getElem?_eq_getElem hb, ← hbit]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨h, (Adds.none _).congr fun x => by
        simp [Allowed, he]
        intro hx
        subst x
        simp [hm]⟩
    · simp only [↓reduceIte]
      step with queue_add_spec vertices queue key h hkey hcap as ⟨out, hq, ha⟩
      exact ⟨hq, ha.congr fun x => ⟨fun e => ⟨e, e.symm ▸ Or.inr hm⟩, And.left⟩⟩

theorem expand_spec (vertices : Nat) (queue : revision_closure.Queue) (row : Slice Usize)
    (allowed : Slice Bool) (hmask : allowed.val = [] ∨ allowed.val.length = vertices)
    (h : QueueAt vertices queue) (hrow : ∀ key ∈ row.val, key.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.expand queue row allowed ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x ∈ row.val ∧ Allowed allowed x) out.facts.val ⦄ := by
  unfold revision_closure.expand revision_closure.expand_loop
  let initial := queue.facts.val
  apply loop.spec_decr_nat
    (fun (state : revision_closure.Queue × Usize) => row.val.length - state.2.val)
    (fun state => state.2.val ≤ row.val.length ∧ QueueAt vertices state.1 ∧
      Adds initial (fun x => x ∈ row.val.take state.2.val ∧ Allowed allowed x) state.1.facts.val)
  · rintro ⟨queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold revision_closure.expand_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row cursor hbound as ⟨key, hk⟩
      have hmem : key ∈ row.val := by simpa only [← hk] using List.getElem_mem hbound
      rw [← Aeneas.Std.bind_assoc]
      apply WP.spec_bind (maybe_add_spec vertices queue key allowed hmask hq (hrow key hmem) hcap)
      rintro out ⟨hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', (ha.then ha').congr (fun x => ?_), by omega⟩
      rw [hs, List.take_succ_eq_append_getElem hbound, ← hk, List.mem_append, List.mem_singleton, or_and_right]
    · rename_i hge
      have he : cursor.val = row.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hq, by simpa only [he, List.take_length] using ha⟩
  · exact ⟨by simp, h, (Adds.none _).congr (by simp)⟩


def rowAt (rows : Slice (Vec Usize)) (key : Usize) : List Usize :=
  (rows.val[key.val]?.map Vec.val).getD []

theorem rowAt_get {rows : Slice (Vec Usize)} {key : Usize} (h : key.val < rows.val.length) :
    rowAt rows key = rows.val[key.val].val := by
  simp only [rowAt, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

structure RowsAt (vertices : Nat) (rows : Slice (Vec Usize)) : Prop where
  size : rows.val.length = vertices
  targets : ∀ row ∈ rows.val, ∀ key ∈ row.val, key.val < vertices

def Step (primary secondary : Slice (Vec Usize)) (allowed : Slice Bool) (source target : Usize) : Prop :=
  (target ∈ rowAt primary source ∨ target ∈ rowAt secondary source) ∧ Allowed allowed target

inductive Reach (roots : List Usize) (edge : Usize → Usize → Prop) : Usize → Prop where
  | root {x : Usize} : x ∈ roots → Reach roots edge x
  | next {x y : Usize} : Reach roots edge x → edge x y → Reach roots edge y

private theorem expand_row_spec (vertices : Nat) (queue : revision_closure.Queue)
    (rows : Slice (Vec Usize)) (allowed : Slice Bool) (source : Usize)
    (hrows : RowsAt vertices rows) (hmask : allowed.val = [] ∨ allowed.val.length = vertices)
    (hq : QueueAt vertices queue) (hs : source.val < vertices) (hcap : vertices < Usize.max) :
    (do
      let row ← rows.index_usize source
      revision_closure.expand queue row.deref allowed) ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x ∈ rowAt rows source ∧ Allowed allowed x)
        out.facts.val ⦄ := by
  have hb : source.val < rows.val.length := hrows.size ▸ hs
  step with Slice.index_usize_spec rows source hb as ⟨row, hr⟩
  have hmem : row ∈ rows.val := by simpa only [← hr] using List.getElem_mem hb
  step with expand_spec vertices queue row.deref allowed hmask hq (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hrows.targets row hmem) hcap
    as ⟨out, hq', ha⟩
  exact ⟨hq', by simpa only [rowAt_get hb, ← hr, Vec.deref, Vec.val, Slice.from_val] using ha⟩

private theorem expand_optional_spec (vertices : Nat) (queue : revision_closure.Queue)
    (rows : Slice (Vec Usize)) (allowed : Slice Bool) (source : Usize)
    (hrows : rows.val = [] ∨ RowsAt vertices rows)
    (hmask : allowed.val = [] ∨ allowed.val.length = vertices)
    (hq : QueueAt vertices queue) (hs : source.val < vertices) (hcap : vertices < Usize.max) :
    (do
      let empty ← core.slice.Slice.is_empty rows
      if empty then ok queue else do
        let row ← rows.index_usize source
        revision_closure.expand queue row.deref allowed) ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (fun x => x ∈ rowAt rows source ∧ Allowed allowed x)
        out.facts.val ⦄ := by
  step with core.slice.Slice.is_empty_spec rows as ⟨empty, hempty⟩
  by_cases he : rows.val = []
  · have ht : empty = true := by simpa [he] using hempty
    simp only [ht, ↓reduceIte, WP.spec_ok]
    exact ⟨hq, (Adds.none _).congr (by simp [rowAt, he])⟩
  · have hf : empty = false := by simpa [List.length_eq_zero_iff, he] using hempty
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact expand_row_spec vertices queue rows allowed source (hrows.resolve_left he) hmask hq hs hcap

private structure SaturationAt (vertices : Nat) (roots : List Usize) (edge : Usize → Usize → Prop)
    (state : revision_closure.Queue × Usize) : Prop where
  well_formed : QueueAt vertices state.1
  cursor : state.2.val ≤ state.1.facts.val.length
  sound : ∀ x ∈ state.1.facts.val, Reach roots edge x
  roots_present : roots ⊆ state.1.facts.val
  processed : ∀ x ∈ state.1.facts.val.take state.2.val, ∀ y, edge x y → y ∈ state.1.facts.val

private theorem saturate_loop_spec (vertices : Nat) (queue : revision_closure.Queue)
    (primary secondary : Slice (Vec Usize)) (allowed : Slice Bool)
    (hp : RowsAt vertices primary) (hs : secondary.val = [] ∨ RowsAt vertices secondary)
    (hm : allowed.val = [] ∨ allowed.val.length = vertices)
    (hq : QueueAt vertices queue) (hcap : vertices < Usize.max) :
    revision_closure.saturate_indexed_loop queue primary secondary allowed 0#usize ⦃ bits facts =>
      QueueAt vertices ⟨bits, facts⟩ ∧
      ∀ x, x ∈ facts.val ↔ Reach queue.facts.val (Step primary secondary allowed) x ⦄ := by
  unfold revision_closure.saturate_indexed_loop
  let roots := queue.facts.val
  let edge := Step primary secondary allowed
  apply loop.spec_decr_nat
    (fun state : revision_closure.Queue × Usize => vertices - state.2.val)
    (SaturationAt vertices roots edge)
  · rintro ⟨queue, cursor⟩ ⟨hw, hc, hsound, hroots, hprocessed⟩
    unfold revision_closure.saturate_indexed_loop.body
    dsimp only at hw hc hsound hroots hprocessed ⊢
    split
    · rename_i hlt
      have hi : cursor.val < queue.facts.val.length := by scalar_tac
      step with Vec.index_usize_spec queue.facts cursor hi as ⟨vertex, hv⟩
      have hmem : vertex ∈ queue.facts.val := by simpa only [← hv] using List.getElem_mem hi
      have hvin := hw.within vertex hmem
      have hprimary : vertex.val < primary.val.length := hp.size ▸ hvin
      step with Slice.index_usize_spec primary vertex hprimary as ⟨row, hrow⟩
      have hrowmem : row ∈ primary.val := by simpa only [← hrow] using List.getElem_mem hprimary
      step with expand_spec vertices queue row.deref allowed hm hw (by simpa only [Vec.deref, Vec.val, Slice.from_val] using hp.targets row hrowmem) hcap
        as ⟨queue₁, hw₁, ha₁⟩
      rw [← Aeneas.Std.bind_assoc]
      apply WP.spec_bind (expand_optional_spec vertices queue₁ secondary allowed vertex hs hm hw₁ hvin hcap)
      rintro queue₂ ⟨hw₂, ha₂⟩
      have ha : Adds queue.facts.val (edge vertex) queue₂.facts.val := (ha₁.then ha₂).congr fun x => by
        simp only [edge, Step, rowAt_get hprimary, ← hrow, Vec.deref, Vec.val, Slice.from_val, or_and_right]
      have hlength := ha.order.length_le
      have hcarrier := hw.length_le
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨⟨hw₂, by dsimp; omega, ?_, ?_, ?_⟩, by omega⟩
      · intro key hk
        rcases (ha.exact_mem key).1 hk with hk | he
        · exact hsound key hk
        · exact .next (hsound vertex hmem) he
      · intro key hk
        exact ha.keep (hroots hk)
      · intro src hsrc target ht
        have hprefix : queue₂.facts.val.take next.val = queue.facts.val.take next.val := by
          obtain ⟨suffix, hqeq⟩ := ha.order
          rw [← hqeq, List.take_append_of_le_length (by omega)]
        change src ∈ queue₂.facts.val.take next.val at hsrc
        rw [hprefix, hnext, List.take_succ_eq_append_getElem hi, ← hv,
          List.mem_append, List.mem_singleton] at hsrc
        rcases hsrc with hprev | rfl
        · exact ha.keep (hprocessed src hprev target ht)
        · exact (ha.exact_mem target).2 (Or.inr ht)
    · rename_i hge
      have hdone : cursor.val = queue.facts.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hw, fun x => ⟨hsound x, ?_⟩⟩
      intro hreach
      induction hreach with
      | root h => exact hroots h
      | next _ he ih => exact hprocessed _ (by simpa only [hdone, List.take_length] using ih) _ he
  · refine ⟨hq, by simp, fun x hx => .root hx, fun _ h => h, ?_⟩
    simp

/-- Native saturation terminates on the declared finite carrier, visits each
queued vertex once, and computes exactly the vertices reachable through the
chosen rows and target mask. -/
theorem saturate_indexed_spec (vertices : Nat) (queue : revision_closure.Queue)
    (primary secondary : Slice (Vec Usize)) (allowed : Slice Bool)
    (hp : RowsAt vertices primary) (hs : secondary.val = [] ∨ RowsAt vertices secondary)
    (hm : allowed.val = [] ∨ allowed.val.length = vertices)
    (hq : QueueAt vertices queue) (hcap : vertices < Usize.max) :
    revision_closure.saturate_indexed queue primary secondary allowed ⦃ out =>
      QueueAt vertices out ∧
      ∀ x, x ∈ out.facts.val ↔ Reach queue.facts.val (Step primary secondary allowed) x ⦄ := by
  unfold revision_closure.saturate_indexed
  step with saturate_loop_spec vertices queue primary secondary allowed hp hs hm hq hcap
     as ⟨bits, facts, h, hh⟩
  exact ⟨h, hh⟩


private theorem seed_loop_spec (vertices : Nat) (queue : revision_closure.Queue)
    (seeds : Slice Usize) (h : QueueAt vertices queue) (hseeds : ∀ key ∈ seeds.val, key.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.seed_queue_loop seeds queue 0#usize ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (· ∈ seeds.val) out.facts.val ⦄ := by
  unfold revision_closure.seed_queue_loop
  let initial := queue.facts.val
  apply loop.spec_decr_nat
    (fun (state : revision_closure.Queue × Usize) => seeds.val.length - state.2.val)
    (fun state => state.2.val ≤ seeds.val.length ∧ QueueAt vertices state.1 ∧
      Adds initial (· ∈ seeds.val.take state.2.val) state.1.facts.val)
  · rintro ⟨queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold revision_closure.seed_queue_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hbound as ⟨key, hk⟩
      have hmem : key ∈ seeds.val := by simpa only [← hk] using List.getElem_mem hbound
      step with queue_add_spec vertices queue key hq (hseeds key hmem) hcap as ⟨out, hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hs : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', (ha.then ha').congr (fun x => ?_), by omega⟩
      rw [hs, List.take_succ_eq_append_getElem hbound, ← hk, List.mem_append, List.mem_singleton]
    · rename_i hge
      have he : cursor.val = seeds.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hq, by simpa only [he, List.take_length] using ha⟩
  · exact ⟨by simp, h, (Adds.none _).congr (by simp)⟩

theorem seed_queue_spec (vertices : Usize) (seeds : Slice Usize)
    (hseeds : ∀ key ∈ seeds.val, key.val < vertices.val) (hcap : vertices.val < Usize.max) :
    revision_closure.seed_queue vertices seeds ⦃ out =>
      QueueAt vertices.val out ∧ ∀ x, x ∈ out.facts.val ↔ x ∈ seeds.val ⦄ := by
  unfold revision_closure.seed_queue
  step with queue_new_spec vertices as ⟨queue, hq, hempty⟩
  step with seed_loop_spec vertices.val queue seeds hq hseeds hcap as ⟨out, ho, ha⟩
  exact ⟨ho, fun x => by simpa only [hempty, List.not_mem_nil, false_or] using ha.exact_mem x⟩

theorem append_known_spec (vertices : Nat) (queue : revision_closure.Queue) (rebuilt : Slice Usize)
    (h : QueueAt vertices queue) (hrebuilt : ∀ key ∈ rebuilt.val, key.val < vertices)
    (hcap : vertices < Usize.max) :
    revision_closure.append_known queue rebuilt ⦃ out =>
      QueueAt vertices out ∧ Adds queue.facts.val (· ∈ rebuilt.val) out.facts.val ⦄ := by
  change revision_closure.seed_queue_loop rebuilt queue 0#usize ⦃ out =>
    QueueAt vertices out ∧ Adds queue.facts.val (· ∈ rebuilt.val) out.facts.val ⦄
  exact seed_loop_spec vertices queue rebuilt h hrebuilt hcap

theorem reach_equiv {roots : List Usize} {edge : Usize → Usize → Prop}
    {seeds : Finset Usize} {next : Usize → Finset Usize}
    (hseeds : ∀ x, x ∈ roots ↔ x ∈ seeds) (hnext : ∀ x y, edge x y ↔ y ∈ next x)
    (x : Usize) : Reach roots edge x ↔ RwLog.Optimized.SemiNaive.Reach next seeds x := by
  constructor
  · intro hx
    induction hx with
    | root hr => exact .seed ((hseeds _).1 hr)
    | next _ he ih => exact .step ih ((hnext _ _).1 he)
  · intro hx
    induction hx with
    | seed hr => exact .root ((hseeds _).2 hr)
    | step _ he ih => exact .next ih ((hnext _ _).2 he)


open RwLog.Optimized in
/-- The row traversal refines the reference finite unary table, both for a
full snapshot and for a caller-provided restricted region. -/
theorem saturate_table_spec (vertices : Nat) (queue : revision_closure.Queue)
    (primary secondary : Slice (Vec Usize)) (allowed : Slice Bool)
    (hp : RowsAt vertices primary) (hs : secondary.val = [] ∨ RowsAt vertices secondary)
    (hm : allowed.val = [] ∨ allowed.val.length = vertices)
    (hq : QueueAt vertices queue) (hcap : vertices < Usize.max)
    (next : Usize → Finset Usize) (roots carrier : Finset Usize)
    (hroots : ∀ x, x ∈ queue.facts.val ↔ x ∈ roots)
    (hnext : ∀ x y, Step primary secondary allowed x y ↔ y ∈ next x)
    (hclosed : Table.Closed (SemiNaive.unary next) roots carrier) :
    revision_closure.saturate_indexed queue primary secondary allowed ⦃ out =>
      QueueAt vertices out ∧ out.facts.val.toFinset = (Table.saturate (SemiNaive.unary next) roots carrier).known ⦄ := by
  step with saturate_indexed_spec vertices queue primary secondary allowed hp hs hm hq hcap as ⟨out, h, hr⟩
  refine ⟨h, ?_⟩
  ext x
  exact List.mem_toFinset.trans ((hr x).trans ((reach_equiv hroots hnext x).trans
    (SemiNaive.unary_saturate_iff_reach hclosed x).symm))

end RwLogVerified.RevisionClosure
