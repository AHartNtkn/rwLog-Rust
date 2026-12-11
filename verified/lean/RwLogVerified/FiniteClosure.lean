import RwLog.Optimized.Closure
import RwlogCore.Funs
import Init.Data.List.Nat.Count

/-!
# Indexed finite closure

The dense membership table records exactly the worklist contents. The queue
cursor divides published facts into processed and pending generations.
Processing reads the exact adjacency row of the selected fact.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.FiniteClosure

abbrev Fact := Usize × Usize

/-- Both coordinates name vertices in the dense carrier. -/
def Within (vertices : Nat) (p : Fact) : Prop :=
  p.1.val < vertices ∧ p.2.val < vertices

/-- Least right-linear closure of a numeric seed relation. -/
inductive Reach (seeds edges : List Fact) : Fact → Prop where
  | seed {p} : p ∈ seeds → Reach seeds edges p
  | step {x y z} : Reach seeds edges (x, y) → (y, z) ∈ edges → Reach seeds edges (x, z)

theorem reach_within {vertices : Nat} {seeds edges : List Fact}
    (hs : ∀ p ∈ seeds, Within vertices p) (he : ∀ p ∈ edges, Within vertices p)
    {p : Fact} (hp : Reach seeds edges p) : Within vertices p := by
  induction hp with
  | seed h => exact hs _ h
  | step _ hedge ih => exact ⟨ih.1, (he _ hedge).2⟩

def decodeFact (decode : Usize → RwLog.GTerm) (p : Fact) : RwLog.Optimized.Closure.GroundPair :=
  (decode p.1, decode p.2)

/-- Injective decoding of valid vertices transports the entire closure. -/
theorem map_reach_iff {vertices : Nat} {seeds edges : List Fact}
    (decode : Usize → RwLog.GTerm)
    (hinj : ∀ x y, x.val < vertices → y.val < vertices → decode x = decode y → x = y)
    (hs : ∀ p ∈ seeds, Within vertices p) (he : ∀ p ∈ edges, Within vertices p)
    (p : RwLog.Optimized.Closure.GroundPair) :
    (∃ q, Reach seeds edges q ∧ decodeFact decode q = p) ↔
      RwLog.Optimized.Closure.Reach
        {q | q ∈ seeds.map (decodeFact decode)} {q | q ∈ edges.map (decodeFact decode)} p := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction hq with
    | seed h => exact .seed (List.mem_map_of_mem (f := decodeFact decode) h)
    | step _ h ih => exact .step ih (List.mem_map_of_mem (f := decodeFact decode) h)
  · intro h
    induction h with
    | seed h =>
      obtain ⟨q, hq, hdecode⟩ := List.mem_map.mp h
      exact ⟨q, .seed hq, hdecode⟩
    | @step x y z _ hedge ih =>
      obtain ⟨⟨a, b⟩, hreach, hab⟩ := ih
      obtain ⟨⟨c, d⟩, hcd, hdecode⟩ := List.mem_map.mp hedge
      have hb : b = c := hinj _ _ (reach_within hs he hreach).2 (he _ hcd).1
        ((congrArg Prod.snd hab).trans (congrArg Prod.fst hdecode).symm)
      subst c
      have ha := congrArg Prod.fst hab
      have hd := congrArg Prod.snd hdecode
      exact ⟨(a, d), .step hreach hcd, Prod.ext ha hd⟩

private def slot (vertices : Nat) (p : Fact) : Nat :=
  p.1.val * vertices + p.2.val

private theorem slot_bound {vertices : Nat} {p : Fact} (h : Within vertices p) :
    slot vertices p < vertices * vertices := by
  calc
    slot vertices p < p.1.val * vertices + vertices := Nat.add_lt_add_left h.2 _
    _ = (p.1.val + 1) * vertices := by simp [Nat.add_mul]
    _ ≤ vertices * vertices := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.1)

private theorem slot_div {vertices : Nat} {p : Fact} (h : Within vertices p) :
    slot vertices p / vertices = p.1.val := by
  rw [slot, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h.2),
    Nat.div_eq_of_lt h.2, Nat.zero_add]

private theorem slot_inj {vertices : Nat} {p q : Fact}
    (hp : Within vertices p) (hq : Within vertices q)
    (he : slot vertices p = slot vertices q) : p = q := by
  have h := congrArg (· / vertices) he
  rw [slot_div hp, slot_div hq] at h
  apply Prod.ext
  · scalar_tac
  · unfold slot at he
    rw [h] at he
    scalar_tac

private theorem valid_facts_loop_spec (facts : Slice Fact) (vertices index : Usize)
    (hbound : index.val ≤ facts.val.length)
    (hprefix : ∀ p ∈ facts.val.take index.val, Within vertices.val p) :
    finite_closure.valid_facts_loop facts vertices index ⦃ result =>
      result = true ↔ ∀ p ∈ facts.val, Within vertices.val p ⦄ := by
  unfold finite_closure.valid_facts_loop
  apply loop.spec_decr_nat (fun i : Usize => facts.val.length - i.val)
    (fun i => i.val ≤ facts.val.length ∧
      ∀ p ∈ facts.val.take i.val, Within vertices.val p)
  · intro cursor ⟨hc, hprocessed⟩
    unfold finite_closure.valid_facts_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < facts.val.length := by scalar_tac
      step with Slice.index_usize_spec facts cursor hi as ⟨fact, he⟩
      obtain ⟨source, target⟩ := fact
      have hmem : (source, target) ∈ facts.val := by simpa only [← he] using List.getElem_mem hi
      change WP.spec (if source ≥ vertices then ok (done false) else
        if target ≥ vertices then ok (done false) else do
          let next ← cursor + 1#usize
          ok (cont next)) _
      split
      · rename_i hinvalid
        rw [WP.spec_ok]
        refine ⟨by simp, fun hall => ?_⟩
        have hs := (hall _ hmem).1
        scalar_tac
      · rename_i hsource
        split
        · rename_i hinvalid
          rw [WP.spec_ok]
          refine ⟨by simp, fun hall => ?_⟩
          have ht := (hall _ hmem).2
          scalar_tac
        · rename_i htarget
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
            as ⟨next, hnext⟩
          have hn : next.val = cursor.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, by omega⟩
          intro p hp
          rw [hn, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hprocessed _ hp
          · rw [← he]
            exact ⟨by scalar_tac, by scalar_tac⟩
    · rename_i hge
      have he : cursor.val = facts.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [he] using hprocessed
  · exact ⟨hbound, hprefix⟩

private theorem valid_facts_spec (facts : Slice Fact) (vertices : Usize) :
    finite_closure.valid_facts facts vertices ⦃ result =>
      result = true ↔ ∀ p ∈ facts.val, Within vertices.val p ⦄ := by
  unfold finite_closure.valid_facts
  exact valid_facts_loop_spec facts vertices 0#usize (by simp) (by simp)

private theorem fits_capacity_spec (vertices budget : Usize) :
    finite_closure.fits_capacity vertices budget ⦃ result =>
      result = true ↔ vertices.val * vertices.val ≤ budget.val ⦄ := by
  unfold finite_closure.fits_capacity
  split
  · rename_i hz
    subst vertices
    rw [WP.spec_ok]
    simp
  · rename_i hn
    have hnz : vertices.val ≠ 0 := by scalar_tac
    step with Usize.div_spec budget (y := vertices) hnz as ⟨ratio, hratio⟩
    rw [decide_eq_true_eq]
    change vertices.val ≤ ratio.val ↔ _
    rw [hratio]
    exact Nat.le_div_iff_mul_le (Nat.zero_lt_of_ne_zero hnz)

private theorem empty_rows_loop_spec (vertices : Usize) (rows : Vec (Vec Usize))
    (hbound : rows.val.length ≤ vertices.val)
    (hempty : ∀ row ∈ rows.val, row = Vec.new Usize) :
    finite_closure.empty_rows_loop vertices rows ⦃ out =>
      out.val = List.replicate vertices.val (Vec.new Usize) ⦄ := by
  unfold finite_closure.empty_rows_loop
  apply loop.spec_decr_nat (fun state : Vec (Vec Usize) => vertices.val - state.val.length)
    (fun state => state.val.length ≤ vertices.val ∧
      ∀ row ∈ state.val, row = Vec.new Usize)
  · intro rows ⟨hbound, hempty⟩
    unfold finite_closure.empty_rows_loop.body
    dsimp only
    split
    · rename_i hlt
      have hs : rows.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec rows (Vec.new Usize) hs as ⟨more, hmore⟩
      have hlen : more.val.length = rows.val.length + 1 := by
        rw [hmore, List.length_append]
        rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro row hrow
      rw [hmore, List.mem_append, List.mem_singleton] at hrow
      exact hrow.elim (hempty _) id
    · rename_i hge
      rw [WP.spec_ok]
      have hlen : rows.val.length = vertices.val := by scalar_tac
      rw [← hlen]
      exact List.eq_replicate_of_mem hempty
  · exact ⟨hbound, hempty⟩

private theorem empty_rows_spec (vertices : Usize) : finite_closure.empty_rows vertices ⦃
    out => out.val = List.replicate vertices.val (Vec.new Usize) ⦄ := by
  unfold finite_closure.empty_rows
  exact empty_rows_loop_spec vertices (Vec.new (Vec Usize)) (by simp) (by simp)

private theorem empty_membership_loop_spec (slots : Usize) (seen : Vec Bool)
    (hbound : seen.val.length ≤ slots.val)
    (hempty : ∀ b ∈ seen.val, b = false) :
    finite_closure.empty_membership_loop slots seen ⦃ out =>
      out.val = List.replicate slots.val false ⦄ := by
  unfold finite_closure.empty_membership_loop
  apply loop.spec_decr_nat (fun state : Vec Bool => slots.val - state.val.length)
    (fun state => state.val.length ≤ slots.val ∧ ∀ b ∈ state.val, b = false)
  · intro seen ⟨hbound, hempty⟩
    unfold finite_closure.empty_membership_loop.body
    dsimp only
    split
    · rename_i hlt
      have hs : seen.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec seen false hs as ⟨more, hmore⟩
      have hlen : more.val.length = seen.val.length + 1 := by
        rw [hmore, List.length_append]
        rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro b hb
      rw [hmore, List.mem_append, List.mem_singleton] at hb
      exact hb.elim (hempty _) id
    · rename_i hge
      rw [WP.spec_ok]
      have hlen : seen.val.length = slots.val := by scalar_tac
      rw [← hlen]
      exact List.eq_replicate_of_mem hempty
  · exact ⟨hbound, hempty⟩

private theorem empty_membership_spec (slots : Usize) :
    finite_closure.empty_membership slots ⦃ out => out.val = List.replicate slots.val false ⦄ := by
  unfold finite_closure.empty_membership
  exact empty_membership_loop_spec slots (Vec.new Bool) (by simp) (by simp)

private def rowAt (rows : List (Vec Usize)) (i : Nat) : List Usize :=
  (rows[i]?.map Vec.val).getD []

private theorem rowAt_get {rows : List (Vec Usize)} {i : Nat} (hi : i < rows.length) :
    rowAt rows i = rows[i].val := by
  simp only [rowAt, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private structure RowsAt (vertices : Nat) (edges : List Fact) (rows : List (Vec Usize)) : Prop where
  size : rows.length = vertices
  length_le : ∀ i, (rowAt rows i).length ≤ edges.length
  lookup : ∀ x y, y ∈ rowAt rows x.val ↔ (x, y) ∈ edges

private theorem empty_rows_at {vertices : Nat} {rows : List (Vec Usize)}
    (hrows : rows = List.replicate vertices (Vec.new Usize)) : RowsAt vertices [] rows := by
  have hrow (i : Nat) : rowAt rows i = [] := by
    by_cases hi : i < vertices <;> simp [rowAt, hrows, hi]
  exact ⟨by simp [hrows], by simp [hrow], by simp [hrow]⟩

private theorem rows_at_push {vertices : Nat} {edges : List Fact} {rows : List (Vec Usize)}
    (hrows : RowsAt vertices edges rows) {source target : Usize} (hs : source.val < rows.length)
    (more : Vec Usize) (hmore : more.val = rowAt rows source.val ++ [target]) :
    RowsAt vertices (edges ++ [(source, target)]) (rows.set source.val more) := by
  have hself : rowAt (rows.set source.val more) source.val = more.val := by
    simp only [rowAt, List.getElem?_set_self hs, Option.map_some, Option.getD_some]
  have hother (i : Nat) (hi : source.val ≠ i) :
      rowAt (rows.set source.val more) i = rowAt rows i := by
    simp only [rowAt, List.getElem?_set_ne hi]
  constructor
  · simpa only [List.length_set] using hrows.size
  · intro i
    have hlen := hrows.length_le i
    by_cases hi : source.val = i
    · subst i
      rw [hself, hmore, List.length_append, List.length_append]
      simpa using Nat.succ_le_succ hlen
    · rw [hother i hi, List.length_append]
      omega
  · intro x y
    by_cases hx : source.val = x.val
    · have he : x = source := by scalar_tac
      subst x
      simp only [hself, hmore, List.mem_append, List.mem_singleton, hrows.lookup,
        Prod.mk.injEq, true_and]
    · have hneq : x ≠ source := fun h => hx (congrArg UScalar.val h.symm)
      simp only [hother x.val hx, hrows.lookup, List.mem_append, List.mem_singleton,
        Prod.mk.injEq, hneq, false_and, or_false]

private theorem adjacency_loop_spec (vertices : Nat) (edges : Slice Fact)
    (hvalid : ∀ p ∈ edges.val, Within vertices p) (rows : Vec (Vec Usize)) (index : Usize)
    (hbound : index.val ≤ edges.val.length)
    (hrows : RowsAt vertices (edges.val.take index.val) rows.val) :
    finite_closure.adjacency_loop edges rows index ⦃ out => RowsAt vertices edges.val out.val ⦄ := by
  unfold finite_closure.adjacency_loop
  apply loop.spec_decr_nat (fun state : Vec (Vec Usize) × Usize => edges.val.length - state.2.val)
    (fun state => state.2.val ≤ edges.val.length ∧
      RowsAt vertices (edges.val.take state.2.val) state.1.val)
  · rintro ⟨rows, cursor⟩ ⟨hbound, hrows⟩
    unfold finite_closure.adjacency_loop.body
    dsimp only at hbound hrows ⊢
    split
    · rename_i hlt
      have hi : cursor.val < edges.val.length := by scalar_tac
      step with Slice.index_usize_spec edges cursor hi as ⟨fact, he⟩
      obtain ⟨source, target⟩ := fact
      have hp : (source, target) ∈ edges.val := by simpa only [← he] using List.getElem_mem hi
      have hs : source.val < rows.val.length := hrows.size ▸ (hvalid _ hp).1
      change WP.spec (do
        let (row, write) ← rows.index_mut_usize source
        let more ← row.push target
        let next ← cursor + 1#usize
        ok (cont (write more, next))) _
      step with Vec.index_mut_usize_spec rows source hs as ⟨row, write, hrow, hwrite⟩
      have hrowlen := hrows.length_le source.val
      rw [rowAt_get hs, ← hrow, List.length_take] at hrowlen
      have hspace : row.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec row target hspace as ⟨more, hmore⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hi, ← he, hwrite, Vec.set_val_eq]
      exact rows_at_push hrows hs more (by rw [hmore, rowAt_get hs, ← hrow])
    · rename_i hge
      have he : cursor.val = edges.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [he, List.take_length] using hrows
  · exact ⟨hbound, hrows⟩

private theorem adjacency_spec (vertices : Usize) (edges : Slice Fact)
    (hvalid : ∀ p ∈ edges.val, Within vertices.val p) :
    finite_closure.adjacency vertices edges ⦃ out => RowsAt vertices.val edges.val out.val ⦄ := by
  unfold finite_closure.adjacency
  step with empty_rows_spec vertices as ⟨rows, hrows⟩
  exact adjacency_loop_spec vertices.val edges hvalid rows 0#usize (by simp)
    (empty_rows_at hrows)

private def bit (seen : List Bool) (i : Nat) : Bool := seen[i]?.getD false

private theorem bit_get {seen : List Bool} {i : Nat} (hi : i < seen.length) :
    bit seen i = seen[i] := by
  simp only [bit, List.getElem?_eq_getElem hi, Option.getD_some]

private structure WorklistAt (vertices : Nat) (seen : List Bool) (queue : List Fact) : Prop where
  size : seen.length = vertices * vertices
  unique : queue.Nodup
  bounded : ∀ p ∈ queue, Within vertices p
  count : queue.length = seen.countP id
  lookup : ∀ p, Within vertices p → (bit seen (slot vertices p) = true ↔ p ∈ queue)

private structure Adds (initial : List Fact) (published : Fact → Prop) (out : List Fact) : Prop where
  order : initial <+: out
  facts : ∀ p, p ∈ out ↔ p ∈ initial ∨ published p

private theorem initial_worklist {vertices : Nat} {seen : List Bool}
    (hseen : seen = List.replicate (vertices * vertices) false) : WorklistAt vertices seen [] := by
  have hbit (i : Nat) : bit seen i = false := by
    rw [bit, hseen, List.getElem?_replicate]
    split <;> rfl
  exact ⟨by simp [hseen], by simp, by simp, by simp [hseen], by simp [hbit]⟩

private theorem publish_spec (vertices : Usize) (p : Fact) (seen : Slice Bool) (queue : Vec Fact)
    (hq : WorklistAt vertices.val seen.val queue.val) (hp : Within vertices.val p) :
    finite_closure.publish vertices p seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧ Adds queue.val (· = p) out.2.val ⦄ := by
  obtain ⟨x, y⟩ := p
  unfold finite_closure.publish
  have hslot := slot_bound hp
  change x.val * vertices.val + y.val < vertices.val * vertices.val at hslot
  have hsmax : vertices.val * vertices.val ≤ Usize.max := by
    rw [← hq.size]
    scalar_tac
  step with Usize.mul_spec (x := x) (y := vertices) (by omega) as ⟨mul, hmul⟩
  step with Usize.add_spec (x := mul) (y := y) (by omega) as ⟨index, hindex⟩
  have hi : index.val = slot vertices.val (x, y) := by simpa only [slot, hmul] using hindex
  have hbound : index.val < seen.val.length := by rw [hq.size]; omega
  step with Slice.index_usize_spec seen index hbound as ⟨b, hb⟩
  have hbit : bit seen.val (slot vertices.val (x, y)) = b := by
    rw [← hi, bit_get hbound, ← hb]
  cases b with
  | true =>
    have hmem := (hq.lookup _ hp).mp hbit
    rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
    exact ⟨hq, ⟨⟨[], List.append_nil _⟩, fun p =>
      ⟨Or.inl, fun h => h.elim id (fun he => he ▸ hmem)⟩⟩⟩
  | false =>
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
    have hnot : (x, y) ∉ queue.val := by
      intro h
      have ht := (hq.lookup _ hp).mpr h
      rw [hbit] at ht
      contradiction
    step with Slice.update_spec seen index true hbound as ⟨changed, hchanged⟩
    have hset : changed.val = seen.val.set index.val true := by simp [hchanged, Slice.set_val_eq]
    have hcount : changed.val.countP id = seen.val.countP id + 1 := by
      rw [hset, List.countP_set hbound, ← hb]
      simp
    have hlen : changed.val.length = seen.val.length := by simp only [hset, List.length_set]
    have hle : changed.val.countP id ≤ changed.val.length := List.countP_le_length
    have hspace : queue.val.length < Usize.max := by
      have hn := hq.count
      have hv := hq.size
      omega
    step with Vec.push_spec queue (x, y) hspace as ⟨more, hmore⟩
    constructor
    · constructor
      · exact hlen.trans hq.size
      · simpa only [hmore, ← List.concat_eq_append, List.nodup_concat] using And.intro hnot hq.unique
      · intro p hp'
        rw [hmore, List.mem_append, List.mem_singleton] at hp'
        exact hp'.elim (hq.bounded p) (fun he => he ▸ hp)
      · simp only [hmore, List.length_append, List.length_singleton, hcount, hq.count]
      · intro p hp'
        by_cases he : p = (x, y)
        · subst p
          simp [← hi, bit, hset, List.getElem?_set_self hbound, hmore]
        · have hne : index.val ≠ slot vertices.val p :=
            fun hs => he (slot_inj hp' hp (hs.symm.trans hi))
          simp only [hmore, List.mem_append, List.mem_singleton, he, or_false]
          have hsame : bit changed.val (slot vertices.val p) =
              bit seen.val (slot vertices.val p) := by
            simp only [bit, hset, List.getElem?_set_ne hne]
          rw [hsame]
          exact hq.lookup p hp'
    · exact ⟨⟨[(x, y)], hmore.symm⟩, fun p => by simp only [hmore, List.mem_append,
        List.mem_singleton]⟩

private theorem adds_empty (initial : List Fact) : Adds initial (fun _ => False) initial :=
  ⟨⟨[], List.append_nil _⟩, by simp⟩

private theorem adds_step {initial old new : List Fact} {P : Fact → Prop} {item : Fact}
    (prior : Adds initial P old) (added : Adds old (· = item) new) :
    Adds initial (fun p => P p ∨ p = item) new := by
  exact ⟨prior.order.trans added.order, fun p => by
    rw [added.facts, prior.facts, or_assoc]⟩

private theorem publish_seeds_loop_spec (vertices : Usize) (seeds : Slice Fact)
    (hvalid : ∀ p ∈ seeds.val, Within vertices.val p)
    (initial : List Fact) (seen : Slice Bool) (queue : Vec Fact) (index : Usize)
    (hi : index.val ≤ seeds.val.length) (hq : WorklistAt vertices.val seen.val queue.val)
    (ha : Adds initial (· ∈ seeds.val.take index.val) queue.val) :
    finite_closure.publish_seeds_loop vertices seeds seen queue index ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧ Adds initial (· ∈ seeds.val) out.2.val ⦄ := by
  unfold finite_closure.publish_seeds_loop
  apply loop.spec_decr_nat
    (fun state : Slice Bool × Vec Fact × Usize => seeds.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ seeds.val.length ∧
      WorklistAt vertices.val state.1.val state.2.1.val ∧
      Adds initial (· ∈ seeds.val.take state.2.2.val) state.2.1.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold finite_closure.publish_seeds_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hbound as ⟨fact, hfact⟩
      have hmem : fact ∈ seeds.val := by simpa only [← hfact] using List.getElem_mem hbound
      step with publish_spec vertices fact seen queue hq (hvalid _ hmem)
        as ⟨seen', queue', hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hbound, ← hfact]
      simpa only [List.mem_append, List.mem_singleton] using adds_step ha ha'
    · rename_i hge
      have he : cursor.val = seeds.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hq, by simpa only [he, List.take_length] using ha⟩
  · exact ⟨hi, hq, ha⟩

private theorem publish_seeds_spec (vertices : Usize) (seeds : Slice Fact)
    (hvalid : ∀ p ∈ seeds.val, Within vertices.val p) (seen : Slice Bool) (queue : Vec Fact)
    (hq : WorklistAt vertices.val seen.val queue.val) :
    finite_closure.publish_seeds vertices seeds seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧ Adds queue.val (· ∈ seeds.val) out.2.val ⦄ := by
  unfold finite_closure.publish_seeds
  exact publish_seeds_loop_spec vertices seeds hvalid queue.val seen queue 0#usize
    (by simp) hq (by simpa using adds_empty queue.val)

private def RowFact (source : Usize) (row : List Usize) (p : Fact) : Prop :=
  p.1 = source ∧ p.2 ∈ row

private theorem expand_loop_spec (vertices source : Usize) (successors : Slice Usize)
    (hsource : source.val < vertices.val) (hvalid : ∀ x ∈ successors.val, x.val < vertices.val)
    (initial : List Fact) (seen : Slice Bool) (queue : Vec Fact) (index : Usize)
    (hi : index.val ≤ successors.val.length) (hq : WorklistAt vertices.val seen.val queue.val)
    (ha : Adds initial (RowFact source (successors.val.take index.val)) queue.val) :
    finite_closure.expand_loop vertices source successors seen queue index ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
      Adds initial (RowFact source successors.val) out.2.val ⦄ := by
  unfold finite_closure.expand_loop
  apply loop.spec_decr_nat
    (fun state : Slice Bool × Vec Fact × Usize => successors.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ successors.val.length ∧
      WorklistAt vertices.val state.1.val state.2.1.val ∧
      Adds initial (RowFact source (successors.val.take state.2.2.val)) state.2.1.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold finite_closure.expand_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < successors.val.length := by scalar_tac
      step with Slice.index_usize_spec successors cursor hbound as ⟨target, ht⟩
      have hmem : target ∈ successors.val := by simpa only [← ht] using List.getElem_mem hbound
      step with publish_spec vertices (source, target) seen queue hq ⟨hsource, hvalid _ hmem⟩
        as ⟨seen', queue', hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hbound, ← ht]
      have h := adds_step ha ha'
      refine ⟨h.order, fun p => ?_⟩
      rw [h.facts]
      simp only [RowFact, List.mem_append, List.mem_singleton, and_or_left, Prod.ext_iff]
    · rename_i hge
      have he : cursor.val = successors.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hq, by simpa only [he, List.take_length] using ha⟩
  · exact ⟨hi, hq, ha⟩

private theorem expand_spec (vertices source : Usize) (successors : Slice Usize)
    (hsource : source.val < vertices.val) (hvalid : ∀ x ∈ successors.val, x.val < vertices.val)
    (seen : Slice Bool) (queue : Vec Fact) (hq : WorklistAt vertices.val seen.val queue.val) :
    finite_closure.expand vertices source successors seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
      Adds queue.val (RowFact source successors.val) out.2.val ⦄ := by
  unfold finite_closure.expand
  exact expand_loop_spec vertices source successors hsource hvalid queue.val seen queue 0#usize
    (by simp) hq ⟨(adds_empty queue.val).order, by simp [RowFact]⟩

private theorem WorklistAt.length_le {vertices : Nat} {seen : List Bool} {queue : List Fact}
    (h : WorklistAt vertices seen queue) : queue.length ≤ vertices * vertices := by
  rw [h.count, ← h.size]
  exact List.countP_le_length

private def Processed (edges queue : List Fact) (index : Nat) : Prop :=
  ∀ p ∈ queue.take index, ∀ y, (p.2, y) ∈ edges → (p.1, y) ∈ queue

/-- The processed prefix is closed under outgoing edges. Unprocessed facts
remain queued and are never removed when a row contributes more answers. -/
private structure SaturationAt (vertices : Nat) (seeds edges : List Fact)
    (state : Vec Bool × Vec Fact × Usize) : Prop where
  worklist : WorklistAt vertices state.1.val state.2.1.val
  cursor_le : state.2.2.val ≤ state.2.1.val.length
  sound : ∀ p ∈ state.2.1.val, Reach seeds edges p
  seeds_present : ∀ p ∈ seeds, p ∈ state.2.1.val
  processed : Processed edges state.2.1.val state.2.2.val

private theorem saturate_rows_loop_spec (vertices : Usize) (rows : Slice (Vec Usize))
    (seeds edges : List Fact) (hrows : RowsAt vertices.val edges rows.val)
    (he : ∀ p ∈ edges, Within vertices.val p)
    (seen : Vec Bool) (queue : Vec Fact) (index : Usize)
    (h : SaturationAt vertices.val seeds edges (seen, queue, index)) :
    finite_closure.saturate_rows_loop vertices rows seen queue index ⦃ out =>
      out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ Reach seeds edges p ⦄ := by
  unfold finite_closure.saturate_rows_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Vec Fact × Usize => vertices.val * vertices.val - state.2.2.val)
    (SaturationAt vertices.val seeds edges)
  · rintro ⟨seen, queue, cursor⟩ ⟨hwork, hcursor, hsound, hseeds, hprocessed⟩
    unfold finite_closure.saturate_rows_loop.body
    dsimp only at hwork hcursor hsound hseeds hprocessed ⊢
    split
    · rename_i hlt
      have hi : cursor.val < queue.val.length := by scalar_tac
      step with Vec.index_usize_spec queue cursor hi as ⟨source, target, hfact⟩
      have hmem : (source, target) ∈ queue.val := by simpa only [← hfact] using List.getElem_mem hi
      obtain ⟨hsource, htarget⟩ := hwork.bounded _ hmem
      have ht : target.val < rows.val.length := hrows.size ▸ htarget
      simp only [Vec.deref_mut, lift]
      step with Slice.index_usize_spec rows target ht as ⟨row, hrow⟩
      have hlookup (y : Usize) : y ∈ row.deref.val ↔ (target, y) ∈ edges := by
        have hl := hrows.lookup target y
        rw [rowAt_get ht, ← hrow] at hl
        simpa [Vec.deref] using hl
      have hy (y : Usize) (hymem : y ∈ row.deref.val) : y.val < vertices.val :=
        (he _ ((hlookup y).mp hymem)).2
      step with expand_spec vertices source row.deref hsource hy seen.slice queue hwork
        as ⟨seen', queue', hwork', ha⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      have hgrows := ha.order.length_le
      have hcarrier := hwork.length_le
      refine ⟨⟨hwork', ?_, ?_, ?_, ?_⟩, by omega⟩
      · change next.val ≤ queue'.val.length
        omega
      · intro p hp
        rcases (ha.facts p).mp hp with hp | ⟨hx, hz⟩
        · exact hsound p hp
        · obtain ⟨x, z⟩ := p
          change x = source at hx
          subst x
          exact .step (hsound _ hmem) ((hlookup z).mp hz)
      · intro p hp
        exact (ha.facts p).mpr (Or.inl (hseeds p hp))
      · intro p hp y hpy
        have hfront : queue'.val.take next.val = queue.val.take next.val := by
          obtain ⟨suffix, hqeq⟩ := ha.order
          rw [← hqeq, List.take_append_of_le_length (by omega)]
        change p ∈ queue'.val.take next.val at hp
        rw [hfront, hn, List.take_succ_eq_append_getElem hi, ← hfact,
          List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact (ha.facts _).mpr (Or.inl (hprocessed _ hp y hpy))
        · exact (ha.facts _).mpr (Or.inr ⟨rfl, (hlookup y).mpr hpy⟩)
    · rename_i hge
      have hdone : cursor.val = queue.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hwork.unique, fun p => ⟨hsound p, ?_⟩⟩
      intro hr
      induction hr with
      | seed hm => exact hseeds _ hm
      | step _ he ih =>
        exact hprocessed _ (by simpa only [hdone, List.take_length] using ih) _ he
  · exact h

private theorem saturate_rows_spec (vertices slots : Usize) (rows : Slice (Vec Usize))
    (seeds : Slice Fact) (edges : List Fact) (hslots : slots.val = vertices.val * vertices.val)
    (hs : ∀ p ∈ seeds.val, Within vertices.val p) (he : ∀ p ∈ edges, Within vertices.val p)
    (hrows : RowsAt vertices.val edges rows.val) :
    finite_closure.saturate_rows vertices rows seeds slots ⦃ out =>
      out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ Reach seeds.val edges p ⦄ := by
  unfold finite_closure.saturate_rows
  step with empty_membership_spec slots as ⟨seen, hseen⟩
  simp only [Vec.deref_mut, lift]
  have hwork : WorklistAt vertices.val seen.val (Vec.new Fact).val :=
    initial_worklist (hslots ▸ hseen)
  step with publish_seeds_spec vertices seeds hs seen.slice (Vec.new Fact) hwork
    as ⟨seen', queue, hwork', ha⟩
  apply saturate_rows_loop_spec vertices rows seeds.val edges hrows he
  refine ⟨hwork', by simp, ?_, ?_, by simp [Processed]⟩
  · intro p hp
    exact .seed (by simpa using (ha.facts p).mp hp)
  · intro p hp
    exact (ha.facts p).mpr (Or.inr hp)

/-- Maximum number of native pair elements fitting under the signed
address-space bound. -/
def maxPairSlots : Nat :=
  core.num.Isize.MAX.val.toNat / (System.Platform.numBits / 4)

private theorem max_pair_slots_spec :
    finite_closure.MAX_PAIR_SLOTS ⦃ slots => slots.val = maxPairSlots ⦄ := by
  unfold finite_closure.MAX_PAIR_SLOTS
  have hs : 0 ≤ core.num.Isize.MAX.val ∧
      core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    simp only [core.num.Isize.MAX, UScalar.max_USize_eq,
      Isize.max, Isize.numBits, IScalarTy.Isize_numBits_eq,
      Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> norm_num [h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hsigned⟩
  have hbits : core.num.Usize.BITS.val = System.Platform.numBits := by
    simp [core.num.Usize.BITS]
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rw [hbits]
    simp only [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 4#usize) (by scalar_tac) as ⟨bytes, hbytes⟩
  have hb' : bytes.val = System.Platform.numBits / 4 := by
    simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes
  have hnz : bytes.val ≠ 0 := by
    rw [hb']
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := bytes) hnz as ⟨slots, hslots⟩
  have hm : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hsigned
  rw [hslots, hm, hb', maxPairSlots]

/-- The two capacity checks required before allocating the dense table. -/
def HasCapacity (vertices capacity : Nat) : Prop :=
  vertices * vertices ≤ capacity ∧ vertices * vertices ≤ maxPairSlots

/-- A complete answer is duplicate-free and exact. The other outcomes record
which input check rejected a request. -/
def Outcome (vertices capacity : Nat) (seeds edges : List Fact) :
    finite_closure.Completion → Prop
  | .Complete out =>
      HasCapacity vertices capacity ∧
        (∀ p ∈ seeds, Within vertices p) ∧ (∀ p ∈ edges, Within vertices p) ∧
        out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ Reach seeds edges p
  | .InvalidVertex =>
      HasCapacity vertices capacity ∧
        ¬ ((∀ p ∈ seeds, Within vertices p) ∧ (∀ p ∈ edges, Within vertices p))
  | .InsufficientCapacity => ¬ HasCapacity vertices capacity

/-- The extracted Rust saturator terminates for every input. With enough
capacity and in-range facts it returns the exact finite closure. -/
theorem saturate_outcome_spec (vertices : Usize) (seeds edges : Slice Fact) (budget : Usize) :
    finite_closure.saturate vertices seeds edges budget ⦃ out =>
      Outcome vertices.val budget.val seeds.val edges.val out ⦄ := by
  unfold finite_closure.saturate
  step with fits_capacity_spec vertices budget as ⟨fits, hfits⟩
  cases fits with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact fun h => by simpa using hfits.mpr h.1
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hlogical := hfits.mp rfl
    step with Usize.mul_spec (x := vertices) (y := vertices) (by scalar_tac)
      as ⟨slots, hslots⟩
    step with max_pair_slots_spec as ⟨limit, hlimit⟩
    split
    · rename_i hlarge
      rw [WP.spec_ok]
      intro h
      have hb := h.2
      rw [← hslots, ← hlimit] at hb
      scalar_tac
    · rename_i hsmall
      have hcapacity : HasCapacity vertices.val budget.val := by
        refine ⟨hlogical, ?_⟩
        rw [← hslots, ← hlimit]
        scalar_tac
      step with valid_facts_spec seeds vertices as ⟨seedOK, hseed⟩
      cases seedOK with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hcapacity, fun h => by simpa using hseed.mpr h.1⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        have hs := hseed.mp rfl
        step with valid_facts_spec edges vertices as ⟨edgeOK, hedge⟩
        cases edgeOK with
        | false =>
          rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
          exact ⟨hcapacity, fun h => by simpa using hedge.mpr h.2⟩
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true)]
          have he := hedge.mp rfl
          step with adjacency_spec vertices edges he as ⟨rows, hrows⟩
          have hrows' : RowsAt vertices.val edges.val rows.deref.val := by
            simpa [Vec.deref] using hrows
          step with saturate_rows_spec vertices slots rows.deref seeds edges.val hslots hs he hrows'
            as ⟨out, hnodup, hclosure⟩
          exact ⟨hcapacity, hs, he, hnodup, hclosure⟩

/-- Every completed Rust result is duplicate-free and semantically exact. -/
theorem saturate_spec (vertices : Usize) (seeds edges : Slice Fact) (budget : Usize) :
    finite_closure.saturate vertices seeds edges budget ⦃ out =>
      match out with
      | .Complete facts => facts.val.Nodup ∧ ∀ p, p ∈ facts.val ↔ Reach seeds.val edges.val p
      | .InvalidVertex | .InsufficientCapacity => True ⦄ := by
  refine WP.spec_mono (saturate_outcome_spec vertices seeds edges budget) ?_
  intro out h
  cases out with
  | Complete facts => exact h.2.2.2
  | InvalidVertex | InsufficientCapacity => trivial

/-- A recognized source call may use the completed Rust worklist as its
entire ground-pair denotation. -/
theorem saturate_call_spec (vertices : Usize) (seeds edges : Slice Fact) (budget : Usize)
    (decode : Usize → RwLog.GTerm)
    (hinj : ∀ x y, x.val < vertices.val → y.val < vertices.val → decode x = decode y → x = y)
    {P : RwLog.Program} {queryName : RwLog.Name} {seed edge : RwLog.Rel}
    (hbody : P.body queryName = .or seed (.seq (.call queryName) edge))
    (hseed : seed.CallFree) (hedge : edge.CallFree)
    (hs : P.pairs seed = {p | p ∈ seeds.val.map (decodeFact decode)})
    (he : P.pairs edge = {p | p ∈ edges.val.map (decodeFact decode)}) :
    finite_closure.saturate vertices seeds edges budget ⦃ out =>
      match out with
      | .Complete facts => P.pairs (.call queryName) = {p | p ∈ facts.val.map (decodeFact decode)}
      | .InvalidVertex | .InsufficientCapacity => True ⦄ := by
  refine WP.spec_mono (saturate_outcome_spec vertices seeds edges budget) ?_
  intro out hout
  cases out with
  | Complete facts =>
    obtain ⟨_, hvalidSeed, hvalidEdge, _, hreach⟩ := hout
    change P.pairs (.call queryName) = _
    rw [RwLog.Optimized.Closure.pairs_call_eq_reach hbody hseed hedge, hs, he]
    ext p
    exact (map_reach_iff decode hinj hvalidSeed hvalidEdge p).symm.trans (by
      simp only [Set.mem_ofPred_eq, List.mem_map, hreach])
  | InvalidVertex | InsufficientCapacity => trivial


private structure MarksAt (vertices : Nat) (facts : List Fact) (seen : List Bool) : Prop where
  size : seen.length = vertices * vertices
  lookup : ∀ p, Within vertices p → (bit seen (slot vertices p) = true ↔ p ∈ facts)

private theorem marks_empty {vertices : Nat} {seen : List Bool}
    (hseen : seen = List.replicate (vertices * vertices) false) : MarksAt vertices [] seen :=
  ⟨(initial_worklist hseen).size, (initial_worklist hseen).lookup⟩

private theorem marks_write {vertices : Nat} {facts : List Fact} {seen : List Bool}
    (h : MarksAt vertices facts seen) {p : Fact} (hp : Within vertices p) :
    MarksAt vertices (facts ++ [p]) (seen.set (slot vertices p) true) := by
  refine ⟨by simpa using h.size, fun q hq => ?_⟩
  have hbound : slot vertices p < seen.length := h.size ▸ slot_bound hp
  by_cases he : q = p
  · subst q
    simp [bit, List.getElem?_set_self hbound]
  · have hne : slot vertices p ≠ slot vertices q := fun hs => he (slot_inj hq hp hs.symm)
    simpa only [bit, List.getElem?_set_ne hne, List.mem_append, List.mem_singleton, he, or_false]
      using h.lookup q hq

private theorem mark_closing_facts_loop_spec (vertices : Usize) (facts : Slice Fact)
    (hvalid : ∀ p ∈ facts.val, Within vertices.val p) (seen : Slice Bool) (index : Usize)
    (hbound : index.val ≤ facts.val.length)
    (hmarks : MarksAt vertices.val (facts.val.take index.val) seen.val) :
    finite_closure.mark_closing_facts_loop vertices facts seen index ⦃ out =>
      MarksAt vertices.val facts.val out.val ⦄ := by
  unfold finite_closure.mark_closing_facts_loop
  apply loop.spec_decr_nat (fun state : Slice Bool × Usize => facts.val.length - state.2.val)
    (fun state => state.2.val ≤ facts.val.length ∧
      MarksAt vertices.val (facts.val.take state.2.val) state.1.val)
  · rintro ⟨seen, cursor⟩ ⟨hbound, hmarks⟩
    unfold finite_closure.mark_closing_facts_loop.body
    dsimp only at hbound hmarks ⊢
    split
    · rename_i hlt
      have hi : cursor.val < facts.val.length := by scalar_tac
      step with Slice.index_usize_spec facts cursor hi as ⟨fact, he⟩
      obtain ⟨x, z⟩ := fact
      have hp : (x, z) ∈ facts.val := by simpa only [← he] using List.getElem_mem hi
      have hv := hvalid _ hp
      have hslot := slot_bound hv
      change x.val * vertices.val + z.val < vertices.val * vertices.val at hslot
      have hsmax : vertices.val * vertices.val ≤ Usize.max := by
        rw [← hmarks.size]
        scalar_tac
      step with Usize.mul_spec (x := x) (y := vertices) (by omega) as ⟨mul, hmul⟩
      step with Usize.add_spec (x := mul) (y := z) (by omega) as ⟨offset, hoffset⟩
      have hd : offset.val = slot vertices.val (x, z) := by simpa only [slot, hmul] using hoffset
      have hb : offset.val < seen.val.length := by rw [hmarks.size]; omega
      step with Slice.update_spec seen offset true hb as ⟨changed, hchanged⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hi, ← he, hchanged, Slice.set_val_eq, hd]
      exact marks_write hmarks hv
    · rename_i hge
      have he : cursor.val = facts.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [he, List.take_length] using hmarks
  · exact ⟨hbound, hmarks⟩

private theorem mark_closing_facts_spec (vertices : Usize) (facts : Slice Fact)
    (hvalid : ∀ p ∈ facts.val, Within vertices.val p) (seen : Slice Bool)
    (hseen : seen.val = List.replicate (vertices.val * vertices.val) false) :
    finite_closure.mark_closing_facts vertices facts seen ⦃ out =>
      MarksAt vertices.val facts.val out.val ⦄ := by
  unfold finite_closure.mark_closing_facts
  exact mark_closing_facts_loop_spec vertices facts hvalid seen 0#usize (by simp)
    (marks_empty hseen)

private def BoundOutputs (x key : Usize) (choices : List Usize) (closing : List Fact)
    (p : Fact) : Prop :=
  p.1 = x ∧ p.2 ∈ choices ∧ (key, p.2) ∈ closing

private theorem boundOutputs_snoc (x key z : Usize) (choices : List Usize)
    (closing : List Fact) (p : Fact) :
    BoundOutputs x key (choices ++ [z]) closing p ↔
      BoundOutputs x key choices closing p ∨ (p = (x, z) ∧ (key, z) ∈ closing) := by
  obtain ⟨px, pz⟩ := p
  simp only [BoundOutputs, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h | rfl, hc⟩
    · exact Or.inl ⟨rfl, h, hc⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, hc⟩
  · rintro (⟨rfl, h, hc⟩ | ⟨⟨rfl, rfl⟩, hc⟩)
    · exact ⟨rfl, Or.inl h, hc⟩
    · exact ⟨rfl, Or.inr rfl, hc⟩

private theorem triangle_candidates_loop_spec (vertices x key : Usize) (choices : Slice Usize)
    (hx : x.val < vertices.val) (hk : key.val < vertices.val)
    (hvalid : ∀ z ∈ choices.val, z.val < vertices.val)
    (closing : Slice Bool) (facts : List Fact) (hclosing : MarksAt vertices.val facts closing.val)
    (initial : List Fact) (seen : Slice Bool) (queue : Vec Fact) (index : Usize)
    (hi : index.val ≤ choices.val.length) (hq : WorklistAt vertices.val seen.val queue.val)
    (ha : Adds initial (BoundOutputs x key (choices.val.take index.val) facts) queue.val) :
    finite_closure.triangle_candidates_loop vertices x key choices closing seen queue index ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
        Adds initial (BoundOutputs x key choices.val facts) out.2.val ⦄ := by
  unfold finite_closure.triangle_candidates_loop
  apply loop.spec_decr_nat
    (fun state : Slice Bool × Vec Fact × Usize => choices.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ choices.val.length ∧
      WorklistAt vertices.val state.1.val state.2.1.val ∧
      Adds initial (BoundOutputs x key (choices.val.take state.2.2.val) facts) state.2.1.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold finite_closure.triangle_candidates_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < choices.val.length := by scalar_tac
      step with Slice.index_usize_spec choices cursor hbound as ⟨z, hz⟩
      have hmem : z ∈ choices.val := by simpa only [← hz] using List.getElem_mem hbound
      have hv := hvalid _ hmem
      have hslot := slot_bound (p := (key, z)) ⟨hk, hv⟩
      change key.val * vertices.val + z.val < vertices.val * vertices.val at hslot
      have hsmax : vertices.val * vertices.val ≤ Usize.max := by
        rw [← hclosing.size]
        scalar_tac
      step with Usize.mul_spec (x := key) (y := vertices) (by omega) as ⟨mul, hmul⟩
      step with Usize.add_spec (x := mul) (y := z) (by omega) as ⟨offset, hoffset⟩
      have hd : offset.val = slot vertices.val (key, z) := by simpa only [slot, hmul] using hoffset
      have hb : offset.val < closing.val.length := by rw [hclosing.size]; omega
      step with Slice.index_usize_spec closing offset hb as ⟨b, hb'⟩
      have hbit : b = true ↔ (key, z) ∈ facts := by
        rw [hb', ← bit_get hb, hd]
        exact hclosing.lookup _ ⟨hk, hv⟩
      have hbranch : (if b then finite_closure.publish vertices (x, z) seen queue
          else ok (seen, queue)) ⦃ out =>
          WorklistAt vertices.val out.1.val out.2.val ∧
          Adds initial (BoundOutputs x key (choices.val.take cursor.val ++ [z]) facts) out.2.val ⦄ := by
        cases b with
        | false =>
          rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
          have hnot : (key, z) ∉ facts := fun hm => by simpa using hbit.mpr hm
          exact ⟨hq, ⟨ha.order, fun p => by rw [ha.facts, boundOutputs_snoc]; simp [hnot]⟩⟩
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true)]
          refine WP.spec_mono (publish_spec vertices (x, z) seen queue hq ⟨hx, hv⟩) ?_
          rintro ⟨seen', queue'⟩ ⟨hq', ha'⟩
          have ha'' := adds_step ha ha'
          exact ⟨hq', ⟨ha''.order, fun p => by
            rw [ha''.facts, boundOutputs_snoc]
            simp [hbit.mp rfl]⟩⟩
      step with hbranch as ⟨seen', queue', hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hbound, ← hz]
      exact ha'
    · rename_i hge
      have he : cursor.val = choices.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hq, by simpa only [he, List.take_length] using ha⟩
  · exact ⟨hi, hq, ha⟩

private theorem triangle_candidates_spec (vertices x key : Usize) (choices : Slice Usize)
    (hx : x.val < vertices.val) (hk : key.val < vertices.val)
    (hvalid : ∀ z ∈ choices.val, z.val < vertices.val)
    (closing : Slice Bool) (facts : List Fact) (hclosing : MarksAt vertices.val facts closing.val)
    (seen : Slice Bool) (queue : Vec Fact) (hq : WorklistAt vertices.val seen.val queue.val) :
    finite_closure.triangle_candidates vertices x key choices closing seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
        Adds queue.val (BoundOutputs x key choices.val facts) out.2.val ⦄ := by
  unfold finite_closure.triangle_candidates
  exact triangle_candidates_loop_spec vertices x key choices hx hk hvalid closing facts hclosing
    queue.val seen queue 0#usize (by simp) hq ⟨(adds_empty queue.val).order, by simp [BoundOutputs]⟩

/-- The output of `(AB ; BC) ∩ AC` existentially projects away `B`. -/
def TriangleProjected (ab bc ac : List Fact) (p : Fact) : Prop :=
  ∃ y, (p.1, y) ∈ ab ∧ (y, p.2) ∈ bc ∧ p ∈ ac

theorem triangle_within {vertices : Nat} {ab bc ac : List Fact}
    (hac : ∀ p ∈ ac, Within vertices p) {p : Fact}
    (h : TriangleProjected ab bc ac p) : Within vertices p :=
  hac p h.choose_spec.2.2

private def FromAB (bc ac : List Fact) (x y : Usize) (p : Fact) : Prop :=
  p.1 = x ∧ (y, p.2) ∈ bc ∧ (x, p.2) ∈ ac

private theorem triangleProjected_snoc (ab bc ac : List Fact) (x y : Usize) (p : Fact) :
    TriangleProjected (ab ++ [(x, y)]) bc ac p ↔
      TriangleProjected ab bc ac p ∨ FromAB bc ac x y p := by
  obtain ⟨px, pz⟩ := p
  simp only [TriangleProjected, FromAB, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨k, h | ⟨rfl, rfl⟩, hbc, hac⟩
    · exact Or.inl ⟨k, h, hbc, hac⟩
    · exact Or.inr ⟨rfl, hbc, hac⟩
  · rintro (⟨k, h, hbc, hac⟩ | ⟨rfl, hbc, hac⟩)
    · exact ⟨k, Or.inl h, hbc, hac⟩
    · exact ⟨y, Or.inr ⟨rfl, rfl⟩, hbc, hac⟩

private theorem adds_merge {initial old new : List Fact} {P Q : Fact → Prop}
    (prior : Adds initial P old) (added : Adds old Q new) :
    Adds initial (fun p => P p ∨ Q p) new :=
  ⟨prior.order.trans added.order, fun p => by rw [added.facts, prior.facts, or_assoc]⟩

private theorem adds_equiv {initial out : List Fact} {P Q : Fact → Prop}
    (h : Adds initial P out) (he : ∀ p, P p ↔ Q p) : Adds initial Q out :=
  ⟨h.order, fun p => by rw [h.facts, he]⟩

private theorem triangle_rows_loop_spec (vertices : Usize) (ab : Slice Fact)
    (bcRows acRows : Slice (Vec Usize)) (bcContains acContains : Slice Bool)
    (bc ac : List Fact) (hab : ∀ p ∈ ab.val, Within vertices.val p)
    (hbc : ∀ p ∈ bc, Within vertices.val p) (hac : ∀ p ∈ ac, Within vertices.val p)
    (hbcRows : RowsAt vertices.val bc bcRows.val) (hacRows : RowsAt vertices.val ac acRows.val)
    (hbcContains : MarksAt vertices.val bc bcContains.val)
    (hacContains : MarksAt vertices.val ac acContains.val)
    (seen : Vec Bool) (queue : Vec Fact) (index : Usize)
    (hi : index.val ≤ ab.val.length) (hq : WorklistAt vertices.val seen.val queue.val)
    (ha : Adds [] (TriangleProjected (ab.val.take index.val) bc ac) queue.val) :
    finite_closure.triangle_rows_loop vertices ab bcRows acRows bcContains acContains
      seen queue index ⦃ out => out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ TriangleProjected ab.val bc ac p ⦄ := by
  unfold finite_closure.triangle_rows_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Vec Fact × Usize => ab.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ ab.val.length ∧
      WorklistAt vertices.val state.1.val state.2.1.val ∧
      Adds [] (TriangleProjected (ab.val.take state.2.2.val) bc ac) state.2.1.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, hq, ha⟩
    unfold finite_closure.triangle_rows_loop.body
    dsimp only at hi hq ha ⊢
    split
    · rename_i hlt
      have hbound : cursor.val < ab.val.length := by scalar_tac
      step with Slice.index_usize_spec ab cursor hbound as ⟨fact, hf⟩
      obtain ⟨x, y⟩ := fact
      have hmem : (x, y) ∈ ab.val := by simpa only [← hf] using List.getElem_mem hbound
      obtain ⟨hx, hy⟩ := hab _ hmem
      have hy' : y.val < bcRows.val.length := hbcRows.size ▸ hy
      have hx' : x.val < acRows.val.length := hacRows.size ▸ hx
      step with Slice.index_usize_spec bcRows y hy' as ⟨fromY, hfromY⟩
      step with Slice.index_usize_spec acRows x hx' as ⟨fromX, hfromX⟩
      have hbclook (z : Usize) : z ∈ fromY.deref.val ↔ (y, z) ∈ bc := by
        have hl := hbcRows.lookup y z
        rw [rowAt_get hy', ← hfromY] at hl
        simpa [Vec.deref] using hl
      have haclook (z : Usize) : z ∈ fromX.deref.val ↔ (x, z) ∈ ac := by
        have hl := hacRows.lookup x z
        rw [rowAt_get hx', ← hfromX] at hl
        simpa [Vec.deref] using hl
      have hyCandidates (z : Usize) (hz : z ∈ fromY.deref.val) : z.val < vertices.val :=
        (hbc _ ((hbclook z).mp hz)).2
      have hxCandidates (z : Usize) (hz : z ∈ fromX.deref.val) : z.val < vertices.val :=
        (hac _ ((haclook z).mp hz)).2
      have hbranch :
          (if fromY.len <= fromX.len then do
            let (s, write) ← lift (Vec.deref_mut seen)
            let (s', q') ← finite_closure.triangle_candidates vertices x x fromY.deref acContains s queue
            ok (write s', q')
          else do
            let (s, write) ← lift (Vec.deref_mut seen)
            let (s', q') ← finite_closure.triangle_candidates vertices x y fromX.deref bcContains s queue
            ok (write s', q')) ⦃ out =>
            WorklistAt vertices.val out.1.val out.2.val ∧
            Adds queue.val (FromAB bc ac x y) out.2.val ⦄ := by
        split
        · simp only [Vec.deref_mut, lift]
          step with triangle_candidates_spec vertices x x fromY.deref hx hx hyCandidates
            acContains ac hacContains seen.slice queue hq as ⟨seen', queue', hq', ha'⟩
          exact ⟨hq', adds_equiv ha' (by intro p; simp only [BoundOutputs, FromAB, hbclook])⟩
        · simp only [Vec.deref_mut, lift]
          step with triangle_candidates_spec vertices x y fromX.deref hx hy hxCandidates
            bcContains bc hbcContains seen.slice queue hq as ⟨seen', queue', hq', ha'⟩
          exact ⟨hq', adds_equiv ha' (by
            intro p
            simp only [BoundOutputs, FromAB, haclook]
            exact and_congr_right fun _ => and_comm)⟩
      step with hbranch as ⟨seen', queue', hq', ha'⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, hq', ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hbound, ← hf]
      exact adds_equiv (adds_merge ha ha') (fun p => (triangleProjected_snoc _ bc ac x y p).symm)
    · rename_i hge
      have he : cursor.val = ab.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hq.unique, ?_⟩
      intro p
      simpa only [he, List.take_length, List.not_mem_nil, false_or] using ha.facts p
  · exact ⟨hi, hq, ha⟩

private theorem triangle_rows_spec (vertices slots : Usize) (ab : Slice Fact)
    (bcRows acRows : Slice (Vec Usize)) (bcContains acContains : Slice Bool)
    (bc ac : List Fact) (hslots : slots.val = vertices.val * vertices.val)
    (hab : ∀ p ∈ ab.val, Within vertices.val p)
    (hbc : ∀ p ∈ bc, Within vertices.val p) (hac : ∀ p ∈ ac, Within vertices.val p)
    (hbcRows : RowsAt vertices.val bc bcRows.val) (hacRows : RowsAt vertices.val ac acRows.val)
    (hbcContains : MarksAt vertices.val bc bcContains.val)
    (hacContains : MarksAt vertices.val ac acContains.val) :
    finite_closure.triangle_rows vertices ab bcRows acRows bcContains acContains slots ⦃ out =>
      out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ TriangleProjected ab.val bc ac p ⦄ := by
  unfold finite_closure.triangle_rows
  step with empty_membership_spec slots as ⟨seen, hseen⟩
  exact triangle_rows_loop_spec vertices ab bcRows acRows bcContains acContains bc ac hab hbc hac
    hbcRows hacRows hbcContains hacContains seen (Vec.new Fact) 0#usize (by simp)
    (initial_worklist (hslots ▸ hseen)) ⟨(adds_empty []).order, by simp [TriangleProjected]⟩

private def InCarrier (vertices : Nat) (ab bc ac : List Fact) : Prop :=
  (∀ p ∈ ab, Within vertices p) ∧
  (∀ p ∈ bc, Within vertices p) ∧
  (∀ p ∈ ac, Within vertices p)

/-- Successful native triangle output is the exact duplicate-free projection.
The two refusals identify an unsupported carrier or allocation bound. -/
def TriangleOutcome (vertices capacity : Nat) (ab bc ac : List Fact) :
    finite_closure.Completion → Prop
  | .Complete out =>
      HasCapacity vertices capacity ∧ InCarrier vertices ab bc ac ∧
        out.val.Nodup ∧ ∀ p, p ∈ out.val ↔ TriangleProjected ab bc ac p
  | .InvalidVertex => HasCapacity vertices capacity ∧ ¬ InCarrier vertices ab bc ac
  | .InsufficientCapacity => ¬ HasCapacity vertices capacity

/-- The extracted bound-row triangle kernel returns the exact projected
finite relation on completion and checks all three input carriers. -/
theorem triangle_outcome_spec (vertices : Usize) (ab bc ac : Slice Fact) (budget : Usize) :
    finite_closure.triangle vertices ab bc ac budget ⦃ out =>
      TriangleOutcome vertices.val budget.val ab.val bc.val ac.val out ⦄ := by
  unfold finite_closure.triangle
  step with fits_capacity_spec vertices budget as ⟨fits, hfits⟩
  cases fits with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact fun h => by simpa using hfits.mpr h.1
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hlogical := hfits.mp rfl
    step with Usize.mul_spec (x := vertices) (y := vertices) (by scalar_tac)
      as ⟨slots, hslots⟩
    step with max_pair_slots_spec as ⟨limit, hlimit⟩
    split
    · rename_i hlarge
      rw [WP.spec_ok]
      intro h
      have hb := h.2
      rw [← hslots, ← hlimit] at hb
      scalar_tac
    · rename_i hsmall
      have hcapacity : HasCapacity vertices.val budget.val := by
        refine ⟨hlogical, ?_⟩
        rw [← hslots, ← hlimit]
        scalar_tac
      step with valid_facts_spec ab vertices as ⟨abOK, hab⟩
      cases abOK with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hcapacity, fun h => by simpa using hab.mpr h.1⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        have hab' := hab.mp rfl
        step with valid_facts_spec bc vertices as ⟨bcOK, hbc⟩
        cases bcOK with
        | false =>
          rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
          exact ⟨hcapacity, fun h => by simpa using hbc.mpr h.2.1⟩
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true)]
          have hbc' := hbc.mp rfl
          step with valid_facts_spec ac vertices as ⟨acOK, hac⟩
          cases acOK with
          | false =>
            rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
            exact ⟨hcapacity, fun h => by simpa using hac.mpr h.2.2⟩
          | true =>
            rw [ite_eq_left (rfl : (true : Bool) = true)]
            have hac' := hac.mp rfl
            step with adjacency_spec vertices bc hbc' as ⟨bcRows, hbcRows⟩
            step with adjacency_spec vertices ac hac' as ⟨acRows, hacRows⟩
            step with empty_membership_spec slots as ⟨blank, hblank⟩
            simp only [Vec.deref_mut, lift]
            have hseen : blank.slice.val = List.replicate (vertices.val * vertices.val) false :=
              hslots ▸ hblank
            step with mark_closing_facts_spec vertices bc hbc' blank.slice hseen
              as ⟨bcContains, hbcContains⟩
            step with mark_closing_facts_spec vertices ac hac' blank.slice hseen
              as ⟨acContains, hacContains⟩
            have hbcRows' : RowsAt vertices.val bc.val bcRows.deref.val := by
              simpa [Vec.deref] using hbcRows
            have hacRows' : RowsAt vertices.val ac.val acRows.deref.val := by
              simpa [Vec.deref] using hacRows
            let bcGrid := ({ slice := bcContains } : Vec Bool).deref
            let acGrid := ({ slice := acContains } : Vec Bool).deref
            have hbcGrid : MarksAt vertices.val bc.val bcGrid.val := by
              simpa [bcGrid, Vec.deref, Vec.val] using hbcContains
            have hacGrid : MarksAt vertices.val ac.val acGrid.val := by
              simpa [acGrid, Vec.deref, Vec.val] using hacContains
            step with triangle_rows_spec vertices slots ab bcRows.deref acRows.deref
              bcGrid acGrid bc.val ac.val hslots hab' hbc' hac'
              hbcRows' hacRows' hbcGrid hacGrid as ⟨out, hn, he⟩
            exact ⟨hcapacity, ⟨hab', hbc', hac'⟩, hn, he⟩

/-- Injective carrier decoding transports both equality joins and projection. -/
theorem map_triangle_iff {vertices : Nat} {ab bc ac : List Fact}
    (decode : Usize → RwLog.GTerm)
    (hinj : ∀ x y, x.val < vertices → y.val < vertices → decode x = decode y → x = y)
    (hab : ∀ p ∈ ab, Within vertices p) (hbc : ∀ p ∈ bc, Within vertices p)
    (hac : ∀ p ∈ ac, Within vertices p) (p : RwLog.Optimized.Closure.GroundPair) :
    (∃ q, TriangleProjected ab bc ac q ∧ decodeFact decode q = p) ↔
      p ∈ RwLog.PRel.comp {q | q ∈ ab.map (decodeFact decode)} {q | q ∈ bc.map (decodeFact decode)} ∩
        {q | q ∈ ac.map (decodeFact decode)} := by
  obtain ⟨src, dst⟩ := p
  change (∃ q, TriangleProjected ab bc ac q ∧ decodeFact decode q = (src, dst)) ↔
    (∃ mid, (src, mid) ∈ ab.map (decodeFact decode) ∧
      (mid, dst) ∈ bc.map (decodeFact decode)) ∧ (src, dst) ∈ ac.map (decodeFact decode)
  constructor
  · rintro ⟨⟨x, z⟩, ⟨y, hp, hq, hr⟩, he⟩
    change (decode x, decode z) = (src, dst) at he
    have hx := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    dsimp at hx hz
    subst src
    subst dst
    exact ⟨⟨decode y, List.mem_map_of_mem hp, List.mem_map_of_mem hq⟩, List.mem_map_of_mem hr⟩
  · rintro ⟨⟨mid, hp, hq⟩, hr⟩
    obtain ⟨⟨x, y⟩, hxy, hdxy⟩ := List.mem_map.mp hp
    obtain ⟨⟨y', z⟩, hyz, hdyz⟩ := List.mem_map.mp hq
    obtain ⟨⟨x', z'⟩, hxz, hdxz⟩ := List.mem_map.mp hr
    have hm : y = y' := hinj _ _ (hab _ hxy).2 (hbc _ hyz).1
      ((congrArg Prod.snd hdxy).trans (congrArg Prod.fst hdyz).symm)
    have hx : x = x' := hinj _ _ (hab _ hxy).1 (hac _ hxz).1
      ((congrArg Prod.fst hdxy).trans (congrArg Prod.fst hdxz).symm)
    have hz : z = z' := hinj _ _ (hbc _ hyz).2 (hac _ hxz).2
      ((congrArg Prod.snd hdyz).trans (congrArg Prod.snd hdxz).symm)
    subst y'
    subst x'
    subst z'
    exact ⟨(x, z), ⟨y, hxy, hyz, hxz⟩, hdxz⟩

/-- Completed output denotes the actual source triangle when each closed
input relation was encoded exactly using the common finite carrier. -/
theorem triangle_source_spec (vertices : Usize) (ab bc ac : Slice Fact) (budget : Usize)
    (decode : Usize → RwLog.GTerm)
    (hinj : ∀ x y, x.val < vertices.val → y.val < vertices.val → decode x = decode y → x = y)
    {P : RwLog.Program} {a b c : RwLog.Rel}
    (ha : P.pairs a = {p | p ∈ ab.val.map (decodeFact decode)})
    (hb : P.pairs b = {p | p ∈ bc.val.map (decodeFact decode)})
    (hc : P.pairs c = {p | p ∈ ac.val.map (decodeFact decode)}) :
    finite_closure.triangle vertices ab bc ac budget ⦃ out =>
      match out with
      | .Complete facts => P.pairs (.and (.seq a b) c) = {p | p ∈ facts.val.map (decodeFact decode)}
      | .InvalidVertex | .InsufficientCapacity => True ⦄ := by
  refine WP.spec_mono (triangle_outcome_spec vertices ab bc ac budget) ?_
  intro out hout
  cases out with
  | Complete facts =>
    obtain ⟨_, ⟨hva, hvb, hvc⟩, _, he⟩ := hout
    change (P.pairs a).comp (P.pairs b) ∩ P.pairs c = _
    rw [ha, hb, hc]
    ext p
    exact (map_triangle_iff decode hinj hva hvb hvc p).symm.trans (by
      simp only [Set.mem_ofPred_eq, List.mem_map, he])
  | InvalidVertex | InsufficientCapacity => trivial


end RwLogVerified.FiniteClosure
