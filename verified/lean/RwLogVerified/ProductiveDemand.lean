import RwLogVerified.FiniteClosure

/-!
# Rectangular native demand propagation

The worklist stores definition keys paired with ground-pair IDs. A cursor
can stop inside a consumer row and preserves every published fact.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.ProductiveDemand

open FiniteClosure (Fact RowsAt rowAt rowAt_get)

def Fits (definitions pairs : Nat) (fact : Fact) : Prop :=
  fact.1.val < definitions ∧ fact.2.val < pairs

def slot (pairs : Nat) (fact : Fact) : Nat := fact.1.val * pairs + fact.2.val

private theorem slot_bound {definitions pairs : Nat} {fact : Fact} (h : Fits definitions pairs fact) :
    slot pairs fact < definitions * pairs := by
  calc
    slot pairs fact < fact.1.val * pairs + pairs := Nat.add_lt_add_left h.2 _
    _ = (fact.1.val + 1) * pairs := by simp [Nat.add_mul]
    _ ≤ definitions * pairs := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.1)

private theorem slot_div {definitions pairs : Nat} {fact : Fact} (h : Fits definitions pairs fact) :
    slot pairs fact / pairs = fact.1.val := by
  rw [slot, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h.2),
    Nat.div_eq_of_lt h.2, Nat.zero_add]

private theorem slot_injective {definitions pairs : Nat} {a b : Fact}
    (ha : Fits definitions pairs a) (hb : Fits definitions pairs b)
    (eq : slot pairs a = slot pairs b) : a = b := by
  have hx := congrArg (· / pairs) eq
  rw [slot_div ha, slot_div hb] at hx
  apply Prod.ext
  · scalar_tac
  · unfold slot at eq
    rw [hx] at eq
    scalar_tac

structure IndexAt (definitions pairs : Nat) (seen : List Bool) (queue : List Fact) : Prop where
  slots : seen.length = definitions * pairs
  unique : queue.Nodup
  bounded : ∀ fact ∈ queue, Fits definitions pairs fact
  count : queue.length = seen.countP id
  lookup : ∀ fact, Fits definitions pairs fact →
    (seen[slot pairs fact]? = some true ↔ fact ∈ queue)

theorem IndexAt.length_le {definitions pairs : Nat} {seen : List Bool} {queue : List Fact}
    (h : IndexAt definitions pairs seen queue) : queue.length ≤ definitions * pairs := by
  rw [h.count, ← h.slots]
  exact List.countP_le_length

private theorem empty_index {definitions pairs : Nat} {seen : List Bool}
    (hseen : seen = List.replicate (definitions * pairs) false) : IndexAt definitions pairs seen [] := by
  refine ⟨by simp [hseen], by simp, by simp, by simp [hseen], ?_⟩
  intro fact hf
  have hb := slot_bound hf
  simp [hseen, hb]

private structure Adds (before : List Fact) (inserted : Fact → Prop) (after : List Fact) : Prop where
  order : before <+: after
  keys : ∀ fact, fact ∈ after ↔ fact ∈ before ∨ inserted fact

private theorem publish_spec (definitions : Nat) (pairs : Usize) (fact : Fact)
    (seen : Slice Bool) (queue : Vec Fact) (h : IndexAt definitions pairs.val seen.val queue.val)
    (hf : Fits definitions pairs.val fact) :
    productive_demand.publish pairs fact seen queue ⦃ pair =>
      IndexAt definitions pairs.val pair.1.val pair.2.val ∧ Adds queue.val (· = fact) pair.2.val ⦄ := by
  obtain ⟨key, pair⟩ := fact
  unfold productive_demand.publish
  have hs := slot_bound hf
  change key.val * pairs.val + pair.val < definitions * pairs.val at hs
  have hmax : definitions * pairs.val ≤ Usize.max := by
    rw [← h.slots]
    scalar_tac
  step with Usize.mul_spec (x := key) (y := pairs) (by omega) as ⟨base, hbase⟩
  step with Usize.add_spec (x := base) (y := pair) (by omega) as ⟨offset, hoffset⟩
  have ho : offset.val = slot pairs.val (key, pair) := by simpa only [slot, hbase] using hoffset
  have hb : offset.val < seen.val.length := by
    rw [h.slots, ho]
    exact slot_bound hf
  step with Slice.index_usize_spec seen offset hb as ⟨entry, hentry⟩
  have hbit : seen.val[slot pairs.val (key, pair)]? = some entry := by
    rw [← ho, List.getElem?_eq_getElem hb, ← hentry]
  cases entry with
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
    have hm := (h.lookup _ hf).mp hbit
    exact ⟨h, ⟨⟨[], List.append_nil _⟩, fun f =>
      ⟨Or.inl, fun he => he.elim id (fun heq => heq ▸ hm)⟩⟩⟩
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
    have fresh : (key, pair) ∉ queue.val := by
      intro hm
      have ht := (h.lookup _ hf).mpr hm
      rw [hbit] at ht
      contradiction
    step with Slice.update_spec seen offset true hb as ⟨changed, hchanged⟩
    have hset : changed.val = seen.val.set offset.val true := by simp [hchanged, Slice.set_val_eq]
    have hcount : changed.val.countP id = seen.val.countP id + 1 := by
      rw [hset, List.countP_set hb, ← hentry]
      simp
    have hSize : changed.val.length = definitions * pairs.val := by rw [hset, List.length_set, h.slots]
    have hspace : queue.val.length < Usize.max := by
      have hc := h.count
      have bound : changed.val.countP id ≤ changed.val.length := List.countP_le_length
      omega
    step with Vec.push_spec queue (key, pair) hspace as ⟨later, hlater⟩
    refine ⟨⟨hSize, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [hlater, ← List.concat_eq_append, List.nodup_concat] using And.intro fresh h.unique
    · intro f hm
      rw [hlater, List.mem_append, List.mem_singleton] at hm
      exact hm.elim (h.bounded f) (fun he => he ▸ hf)
    · simp only [hlater, hcount, h.count, List.length_append, List.length_singleton]
    · intro f hf'
      by_cases he : f = (key, pair)
      · subst f
        simp [← ho, hset, List.getElem?_set_self hb, hlater]
      · have hn : offset.val ≠ slot pairs.val f :=
          fun heq => he (slot_injective hf' hf (heq.symm.trans ho))
        simpa only [hset, List.getElem?_set_ne hn, hlater, List.mem_append, List.mem_singleton,
          he, or_false] using h.lookup f hf'
    · exact ⟨⟨[(key, pair)], hlater.symm⟩, fun f => by
        rw [hlater, List.mem_append, List.mem_singleton]⟩

/-- The least relation induced by the supplied call edges and seed tags. -/
inductive Reach (edges seeds : List Fact) : Fact → Prop where
  | seed {fact} : fact ∈ seeds → Reach edges seeds fact
  | deliver {key user pair} :
      Reach edges seeds (key, pair) → (key, user) ∈ edges → Reach edges seeds (user, pair)

private def Processed (edges queue : List Fact) (cursor : Nat) : Prop :=
  ∀ fact ∈ queue.take cursor, ∀ user, (fact.1, user) ∈ edges → (user, fact.2) ∈ queue

private def Current (rows : List (Vec Usize)) (queue : List Fact) (cursor offset : Nat) : Prop :=
  match queue[cursor]? with
  | none => offset = 0
  | some fact =>
    let row := rowAt rows fact.1.val
    offset ≤ row.length ∧ ∀ user ∈ row.take offset, (user, fact.2) ∈ queue

structure TableAt (definitions pairs : Nat) (edges seeds : List Fact) (t : productive_demand.Table) : Prop where
  graph : RowsAt definitions edges t.consumers.val
  edgesBounded : ∀ edge ∈ edges, FiniteClosure.Within definitions edge
  width : t.pair_count.val = pairs
  index : IndexAt definitions pairs t.seen.val t.queue.val
  cursor : t.fact_at.val ≤ t.queue.val.length
  sound : ∀ fact ∈ t.queue.val, Reach edges seeds fact
  seeded : ∀ fact ∈ seeds, fact ∈ t.queue.val
  processed : Processed edges t.queue.val t.fact_at.val
  current : Current t.consumers.val t.queue.val t.fact_at.val t.consumer_at.val

/-- Measure the consumer prefix already visited, including a partial row. -/
def charged (t : productive_demand.Table) : Nat :=
  ((t.queue.val.take t.fact_at.val).map (fun f => (rowAt t.consumers.val f.1.val).length)).sum +
    t.consumer_at.val

theorem TableAt.complete {definitions pairs : Nat} {edges seeds : List Fact} {t : productive_demand.Table}
    (h : TableAt definitions pairs edges seeds t) (done : t.fact_at.val = t.queue.val.length) (fact : Fact) :
    fact ∈ t.queue.val ↔ Reach edges seeds fact := by
  refine ⟨h.sound fact, ?_⟩
  intro reach
  induction reach with
  | seed hm => exact h.seeded _ hm
  | deliver _ he ih =>
    exact h.processed _ (by simpa only [done, List.take_length] using ih) _ he

private theorem take_prefix {α : Type} {before after : List α} (h : before <+: after)
    (index : Nat) (hindex : index ≤ before.length) : after.take index = before.take index := by
  obtain ⟨suffix, he⟩ := h
  rw [← he, List.take_append_of_le_length hindex]

private theorem get_prefix {α : Type} {before after : List α} (h : before <+: after)
    (index : Nat) (hindex : index < before.length) : after[index]? = before[index]? := by
  obtain ⟨suffix, he⟩ := h
  rw [← he, List.getElem?_append_left hindex]

private theorem valid_seeds_loop_spec (seeds : Slice Fact) (definitions pairs offset : Usize)
    (hbound : offset.val ≤ seeds.val.length)
    (hprefix : ∀ f ∈ seeds.val.take offset.val, Fits definitions.val pairs.val f) :
    productive_demand.valid_seeds_loop seeds definitions pairs offset ⦃ result =>
      result = true ↔ ∀ f ∈ seeds.val, Fits definitions.val pairs.val f ⦄ := by
  unfold productive_demand.valid_seeds_loop
  apply loop.spec_decr_nat (fun i : Usize => seeds.val.length - i.val)
    (fun i => i.val ≤ seeds.val.length ∧
      ∀ f ∈ seeds.val.take i.val, Fits definitions.val pairs.val f)
  · intro cursor ⟨hc, hprocessed⟩
    unfold productive_demand.valid_seeds_loop.body
    dsimp only
    split
    · have hi : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hi as ⟨fact, he⟩
      obtain ⟨key, pair⟩ := fact
      have hmem : (key, pair) ∈ seeds.val :=
        by simpa only [← he] using List.getElem_mem hi
      change WP.spec (if key ≥ definitions then ok (done false) else
        if pair ≥ pairs then ok (done false) else do
          let next ← cursor + 1#usize
          ok (cont next)) _
      split
      · rename_i hbad
        rw [WP.spec_ok]
        refine ⟨by simp, fun all => ?_⟩
        have hgood := (all _ hmem).1
        scalar_tac
      · rename_i hkey
        split
        · rename_i hbad
          rw [WP.spec_ok]
          refine ⟨by simp, fun all => ?_⟩
          have hgood := (all _ hmem).2
          scalar_tac
        · rename_i hpair
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
            as ⟨next, hnext⟩
          have hn : next.val = cursor.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, by omega⟩
          intro f hf
          rw [hn, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hf
          rcases hf with prior | rfl
          · exact hprocessed _ prior
          · rw [← he]
            exact ⟨by scalar_tac, by scalar_tac⟩
    · have he : cursor.val = seeds.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [he] using hprocessed
  · exact ⟨hbound, hprefix⟩

theorem valid_seeds_spec (seeds : Slice Fact) (definitions pairs : Usize) :
    productive_demand.valid_seeds seeds definitions pairs ⦃ result =>
      result = true ↔ ∀ f ∈ seeds.val, Fits definitions.val pairs.val f ⦄ := by
  unfold productive_demand.valid_seeds
  exact valid_seeds_loop_spec seeds definitions pairs 0#usize (by simp) (by simp)

private theorem initialize_loop_spec (definitions : Nat) (pairs : Usize) (seeds : Slice Fact)
    (hValid : ∀ f ∈ seeds.val, Fits definitions pairs.val f)
    (seen : Vec Bool) (queue : Vec Fact) (offset : Usize) (hoffset : offset.val ≤ seeds.val.length)
    (hIndex : IndexAt definitions pairs.val seen.val queue.val)
    (hKeys : ∀ f, f ∈ queue.val ↔ f ∈ seeds.val.take offset.val) :
    productive_demand.initialize_loop pairs seeds seen queue offset ⦃ out =>
      IndexAt definitions pairs.val out.1.val out.2.val ∧
        ∀ f, f ∈ out.2.val ↔ f ∈ seeds.val ⦄ := by
  unfold productive_demand.initialize_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Vec Fact × Usize => seeds.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ seeds.val.length ∧
      IndexAt definitions pairs.val state.1.val state.2.1.val ∧
      ∀ f, f ∈ state.2.1.val ↔ f ∈ seeds.val.take state.2.2.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, h, hkeys⟩
    unfold productive_demand.initialize_loop.body
    dsimp only at hi h hkeys ⊢
    split
    · have hbound : cursor.val < seeds.val.length := by scalar_tac
      step with Slice.index_usize_spec seeds cursor hbound as ⟨fact, hfact⟩
      have hmem : fact ∈ seeds.val := by simpa only [← hfact] using List.getElem_mem hbound
      simp only [Vec.deref_mut, lift]
      step with publish_spec definitions pairs fact seen.slice queue h (hValid _ hmem)
        as ⟨seen', queue', h', hAdded⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, h', ?_, by omega⟩
      intro f
      rw [hn, List.take_succ_eq_append_getElem hbound, ← hfact, List.mem_append, List.mem_singleton]
      rw [hAdded.keys, hkeys]
    · have he : cursor.val = seeds.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨h, by simpa only [he, List.take_length] using hkeys⟩
  · exact ⟨hoffset, hIndex, hKeys⟩

private theorem initialize_spec (definitions : Nat) (pairs slots : Usize)
    (consumers : Vec (Vec Usize)) (seeds : Slice Fact) (edges : List Fact)
    (hslots : slots.val = definitions * pairs.val)
    (hRows : RowsAt definitions edges consumers.val)
    (hEdges : ∀ edge ∈ edges, FiniteClosure.Within definitions edge)
    (hValid : ∀ f ∈ seeds.val, Fits definitions pairs.val f) :
    productive_demand.initialize pairs slots consumers seeds ⦃ table =>
      TableAt definitions pairs.val edges seeds.val table ∧
        table.fact_at.val = 0 ∧ table.consumer_at.val = 0 ⦄ := by
  unfold productive_demand.initialize
  step with FiniteClosure.empty_membership_spec slots as ⟨seen, hseen⟩
  have hi : IndexAt definitions pairs.val seen.val (Vec.new Fact).val := empty_index (hslots ▸ hseen)
  step with initialize_loop_spec definitions pairs seeds hValid seen (Vec.new Fact) 0#usize
    (by simp) hi (by simp) as ⟨seen', queue, hIndex, hKeys⟩
  refine ⟨⟨hRows, hEdges, rfl, hIndex, by simp, ?_, fun f => (hKeys f).mpr, by simp [Processed], ?_⟩, rfl, rfl⟩
  · intro f hf
    exact .seed ((hKeys f).mp hf)
  · change Current consumers.val queue.val 0 0
    unfold Current
    split <;> simp

def Capacity (definitions pairs definitionCap pairCap : Nat) : Prop :=
  definitions ≤ definitionCap ∧ definitions * pairs ≤ pairCap ∧
    definitions * pairs ≤ FiniteClosure.maxPairSlots

def StartAt (definitions pairs definitionCap pairCap : Nat) (edges seeds : List Fact) :
    productive_demand.Start → Prop
  | .Ready table => Capacity definitions pairs definitionCap pairCap ∧
    TableAt definitions pairs edges seeds table ∧ table.fact_at.val = 0 ∧ table.consumer_at.val = 0
  | .CapacityLimit => ¬ Capacity definitions pairs definitionCap pairCap
  | .InvalidKey => Capacity definitions pairs definitionCap pairCap ∧
    ¬ ((∀ e ∈ edges, FiniteClosure.Within definitions e) ∧ ∀ f ∈ seeds, Fits definitions pairs f)

private theorem start_fitting_spec (definitions pairs definitionCap pairCap : Usize)
    (edges seeds : Slice Fact) (hdef : definitions.val ≤ definitionCap.val)
    (hsize : definitions.val * pairs.val ≤ pairCap.val) :
    (do
      let slots ← definitions * pairs
      let maxSlots ← finite_closure.MAX_PAIR_SLOTS
      if slots > maxSlots then ok productive_demand.Start.CapacityLimit else
        let valid ← finite_closure.valid_facts edges definitions
        if valid then
          let validSeeds ← productive_demand.valid_seeds seeds definitions pairs
          if validSeeds then
            let consumers ← finite_closure.adjacency definitions edges
            let t ← productive_demand.initialize pairs slots consumers seeds
            ok (productive_demand.Start.Ready t)
          else ok productive_demand.Start.InvalidKey
        else ok productive_demand.Start.InvalidKey) ⦃
      StartAt definitions.val pairs.val definitionCap.val pairCap.val edges.val seeds.val ⦄ := by
  step with Usize.mul_spec (x := definitions) (y := pairs) (by scalar_tac) as ⟨slots, hslots⟩
  have he : slots.val = definitions.val * pairs.val := by scalar_tac
  step with FiniteClosure.max_pair_slots_spec as ⟨maxSlots, hmax⟩
  split
  · rename_i hlarge
    have hlt : maxSlots.val < slots.val := by scalar_tac
    rw [he, hmax] at hlt
    rw [WP.spec_ok]
    exact fun hc => (Nat.not_lt_of_ge hc.2.2) hlt
  · rename_i hsmall
    have hle : slots.val ≤ maxSlots.val := by scalar_tac
    have hc : Capacity definitions.val pairs.val definitionCap.val pairCap.val :=
      ⟨hdef, hsize, by simpa only [he, hmax] using hle⟩
    step with FiniteClosure.valid_facts_spec edges definitions as ⟨valid, hvalid⟩
    cases valid with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨hc, fun hall => Bool.false_ne_true (hvalid.mpr hall.1)⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      step with valid_seeds_spec seeds definitions pairs as ⟨sValid, hsValid⟩
      cases sValid with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨hc, fun hall => Bool.false_ne_true (hsValid.mpr hall.2)⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        step with FiniteClosure.adjacency_spec definitions edges (hvalid.mp rfl) as ⟨rows, hRows⟩
        step with initialize_spec definitions.val pairs slots rows seeds edges.val he hRows (hvalid.mp rfl) (hsValid.mp rfl)
          as ⟨table, hTable, hFact, hConsumer⟩
        exact ⟨hc, hTable, hFact, hConsumer⟩

theorem start_spec (definitions pairs definitionCap pairCap : Usize) (edges seeds : Slice Fact) :
    productive_demand.Table.start definitions pairs edges seeds definitionCap pairCap ⦃
      StartAt definitions.val pairs.val definitionCap.val pairCap.val edges.val seeds.val ⦄ := by
  unfold productive_demand.Table.start
  split
  · rename_i hlarge
    have hlt : definitionCap.val < definitions.val := by scalar_tac
    rw [WP.spec_ok]
    exact fun hc => (Nat.not_lt_of_ge hc.1) hlt
  · rename_i hsmall
    have hdef : definitions.val ≤ definitionCap.val := by scalar_tac
    split
    · rename_i hnz
      have hpos : 0 < definitions.val := by scalar_tac
      step with Usize.div_spec pairCap (y := definitions) (by omega) as ⟨q, hq⟩
      split
      · rename_i hlarge
        have hlt : q.val < pairs.val := by scalar_tac
        rw [WP.spec_ok]
        intro hc
        apply (Nat.not_lt_of_ge ?_) hlt
        rw [hq]
        apply (Nat.le_div_iff_mul_le hpos).mpr
        simpa only [Nat.mul_comm] using hc.2.1
      · rename_i hsmall'
        have hle : pairs.val ≤ q.val := by scalar_tac
        rw [hq] at hle
        have hc := (Nat.le_div_iff_mul_le hpos).mp hle
        exact start_fitting_spec definitions pairs definitionCap pairCap edges seeds hdef
          (by simpa only [Nat.mul_comm] using hc)
    · rename_i hz
      have hzero : definitions.val = 0 := by scalar_tac
      exact start_fitting_spec definitions pairs definitionCap pairCap edges seeds hdef (by simp [hzero])

private theorem finish_row {definitions pairs : Nat} {edges seeds : List Fact}
    {before : productive_demand.Table} (h : TableAt definitions pairs edges seeds before)
    (fact : Fact) (found : before.queue.val[before.fact_at.val]? = some fact)
    (atEnd : before.consumer_at.val = (rowAt before.consumers.val fact.1.val).length)
    (next : Usize) (hn : next.val = before.fact_at.val + 1) :
    let after := { before with fact_at := next, consumer_at := 0#usize }
    TableAt definitions pairs edges seeds after ∧ charged after = charged before := by
  obtain ⟨hb, hfact⟩ := List.getElem?_eq_some_iff.mp found
  have htake : before.queue.val.take next.val =
      before.queue.val.take before.fact_at.val ++ [fact] := by
    rw [hn, List.take_succ_eq_append_getElem hb, hfact]
  have hrow := h.current
  simp only [Current, found, atEnd, List.take_length] at hrow
  refine ⟨⟨h.graph, h.edgesBounded, h.width, h.index, by dsimp only; omega, h.sound, h.seeded, ?_, ?_⟩, ?_⟩
  · intro f hf user he
    change f ∈ before.queue.val.take next.val at hf
    rw [htake, List.mem_append, List.mem_singleton] at hf
    rcases hf with earlier | rfl
    · exact h.processed f earlier user he
    · exact hrow.2 user ((h.graph.lookup _ _).mpr he)
  · change Current before.consumers.val before.queue.val next.val 0
    unfold Current
    split <;> simp
  · simp [charged, htake, atEnd]

private theorem visit_row {definitions pairs : Nat} {edges seeds : List Fact}
    {before : productive_demand.Table} (h : TableAt definitions pairs edges seeds before)
    (fact : Fact) (found : before.queue.val[before.fact_at.val]? = some fact)
    (user : Usize)
    (huser : (rowAt before.consumers.val fact.1.val)[before.consumer_at.val]? = some user)
    (seen : Vec Bool) (queue : Vec Fact) (next : Usize)
    (hn : next.val = before.consumer_at.val + 1)
    (hi : IndexAt definitions pairs seen.val queue.val)
    (ha : Adds before.queue.val (· = (user, fact.2)) queue.val) :
    let after := { before with seen, queue, consumer_at := next }
    TableAt definitions pairs edges seeds after ∧ charged after = charged before + 1 := by
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨ho, hUser⟩ := List.getElem?_eq_some_iff.mp huser
  have stable := get_prefix ha.order _ hb
  rw [found] at stable
  have preserved := take_prefix ha.order before.fact_at.val h.cursor
  have hgrows := ha.order.length_le
  have hrow := h.current
  rw [Current, found] at hrow
  have hnext : next.val ≤ (rowAt before.consumers.val fact.1.val).length := by omega
  have hfact : fact ∈ before.queue.val := List.mem_of_getElem? found
  have hEdge := (h.graph.lookup _ _).mp (List.mem_of_getElem? huser)
  refine ⟨⟨h.graph, h.edgesBounded, h.width, hi, h.cursor.trans hgrows, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    rcases (ha.keys f).mp hf with earlier | rfl
    · exact h.sound f earlier
    · obtain ⟨key, pair⟩ := fact
      exact .deliver (h.sound (key, pair) hfact) hEdge
  · intro f hf
    exact (ha.keys f).mpr (Or.inl (h.seeded f hf))
  · intro f hf user hEdge
    change f ∈ queue.val.take before.fact_at.val at hf
    rw [preserved] at hf
    exact (ha.keys _).mpr (Or.inl (h.processed f hf user hEdge))
  · change Current before.consumers.val queue.val before.fact_at.val next.val
    rw [Current, stable]
    refine ⟨hnext, ?_⟩
    intro recipient hr
    rw [hn, List.take_succ_eq_append_getElem ho, hUser, List.mem_append, List.mem_singleton] at hr
    rcases hr with earlier | rfl
    · exact (ha.keys _).mpr (Or.inl (hrow.2 recipient earlier))
    · exact (ha.keys _).mpr (Or.inr rfl)
  · simp only [charged, preserved, hn]
    omega

private abbrev CursorState := Vec Bool × Vec Fact × Usize × Usize × Usize

private def view (before : productive_demand.Table) (state : CursorState) : productive_demand.Table :=
  { before with
    seen := state.1
    queue := state.2.1
    fact_at := state.2.2.1
    consumer_at := state.2.2.2.1 }

private def visited (state : CursorState) : Nat := state.2.2.2.2.val

private structure LoopAt (definitions : Nat) (edges seeds : List Fact) (limit : Nat)
    (before : productive_demand.Table) (state : CursorState) : Prop where
  table : TableAt definitions before.pair_count.val edges seeds (view before state)
  queuePrefix : before.queue.val <+: state.2.1.val
  cursor : before.fact_at.val ≤ state.2.2.1.val
  bound : visited state ≤ limit
  cost : charged (view before state) = charged before + visited state

private theorem advance_loop_spec (definitions : Nat) (edges seeds : List Fact) (edgeLimit : Usize)
    (before : productive_demand.Table) (h : TableAt definitions before.pair_count.val edges seeds before) :
    productive_demand.Table.advance_loop edgeLimit before.consumers before.pair_count before.seen before.queue
      before.fact_at before.consumer_at 0#usize ⦃ out =>
        LoopAt definitions edges seeds edgeLimit.val before out ∧
          (out.2.2.1.val = out.2.1.val.length ∨ visited out = edgeLimit.val) ⦄ := by
  unfold productive_demand.Table.advance_loop
  apply loop.spec_decr_nat
    (fun state : CursorState => definitions * before.pair_count.val - state.2.2.1.val +
      (edgeLimit.val - visited state))
    (LoopAt definitions edges seeds edgeLimit.val before)
  · rintro ⟨seen, queue, cursor, offset, count⟩ ⟨ht, hprefix, hcurs, hcount, hcost⟩
    unfold productive_demand.Table.advance_loop.body
    dsimp only [view, visited] at ht hprefix hcurs hcount hcost ⊢
    split
    · have hidx : cursor.val < queue.val.length := by scalar_tac
      step with Vec.index_usize_spec queue cursor hidx as ⟨key, pair, hkey⟩
      have hfound : queue.val[cursor.val]? = some (key, pair) := by
        rw [List.getElem?_eq_getElem hidx, ← hkey]
      have hmem := List.mem_of_getElem? hfound
      have hfit : Fits definitions before.pair_count.val (key, pair) := ht.index.bounded _ hmem
      have hkeyRow : key.val < before.consumers.val.length := by rw [ht.graph.size]; exact hfit.1
      step with Vec.index_usize_spec before.consumers key hkeyRow as ⟨row, hrow⟩
      have hlookup : rowAt before.consumers.val key.val = row.val := by
        rw [rowAt_get hkeyRow, ← hrow]
      have hcurrent := ht.current
      change Current before.consumers.val queue.val cursor.val offset.val at hcurrent
      simp only [Current, hfound, hlookup] at hcurrent
      have htableBound : queue.val.length ≤ definitions * before.pair_count.val := ht.index.length_le
      split
      · rename_i hfinish
        have hoff : offset.val = row.val.length := by scalar_tac
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = cursor.val + 1 := by scalar_tac
        have hDone := finish_row ht (key, pair) hfound (hoff.trans (congrArg List.length hlookup.symm)) next hn
        obtain ⟨ht', hcost'⟩ := hDone
        have hcurs' : before.fact_at.val ≤ next.val := by omega
        refine ⟨⟨ht', hprefix, hcurs', hcount, ?_⟩, ?_⟩
        · exact hcost'.trans hcost
        · omega
      · rename_i hopen
        split
        · rename_i hspent
          have heq : count.val = edgeLimit.val := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨⟨ht, hprefix, hcurs, hcount, hcost⟩, Or.inr heq⟩
        · rename_i hwork
          have hRoom : count.val < edgeLimit.val := by scalar_tac
          have hlt : offset.val < row.val.length := by scalar_tac
          step with Vec.index_usize_spec row offset hlt as ⟨user, huser⟩
          have hget : (rowAt before.consumers.val key.val)[offset.val]? = some user := by
            rw [hlookup, List.getElem?_eq_getElem hlt, ← huser]
          have hEdge := (ht.graph.lookup key user).mp (List.mem_of_getElem? hget)
          have hfit' : Fits definitions before.pair_count.val (user, pair) :=
            ⟨(ht.edgesBounded _ hEdge).2, hfit.2⟩
          simp only [Vec.deref_mut, lift]
          step with publish_spec definitions before.pair_count (user, pair) seen.slice queue ht.index hfit'
            as ⟨seen', queue', hNew, hAdded⟩
          step with Usize.add_spec (x := offset) (y := 1#usize) (by scalar_tac) as ⟨nextOffset, hOffset⟩
          step with Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨nextCount, hCount⟩
          have hoffset : nextOffset.val = offset.val + 1 := by scalar_tac
          have hcount' : nextCount.val = count.val + 1 := by scalar_tac
          obtain ⟨ht', hcost'⟩ := visit_row ht (key, pair) hfound user hget
            ({ slice := seen' } : Vec Bool) queue' nextOffset hoffset hNew hAdded
          refine ⟨⟨ht', hprefix.trans hAdded.order, hcurs, by change nextCount.val ≤ edgeLimit.val; omega, ?_⟩, ?_⟩
          · dsimp only [view, visited] at hcost' ⊢
            rw [hcost', hcost, hcount']
            omega
          · omega
    · rename_i hstop
      have hend : cursor.val = queue.val.length := by
        have hc := ht.cursor
        scalar_tac
      rw [WP.spec_ok]
      exact ⟨⟨ht, hprefix, hcurs, hcount, hcost⟩, Or.inl hend⟩
  · exact ⟨h, ⟨[], List.append_nil _⟩, le_rfl, by simp [visited], by simp [visited, view]⟩

structure ProgressAt (definitions pairs : Nat) (edges seeds : List Fact) (limit : Nat)
    (before : productive_demand.Table) (out : productive_demand.Progress) : Prop where
  table : TableAt definitions pairs edges seeds out.table
  sameRows : out.table.consumers = before.consumers
  sameWidth : out.table.pair_count = before.pair_count
  published : before.queue.val <+: out.table.queue.val
  visitedBound : out.edge_visits.val ≤ limit
  visitsExact : charged out.table = charged before + out.edge_visits.val
  recordsExact : out.table.fact_at.val = before.fact_at.val + out.facts_processed.val
  complete : out.complete = true ↔ out.table.fact_at.val = out.table.queue.val.length
  paused : out.complete = false → out.edge_visits.val = limit
  exactFacts : out.complete = true → ∀ fact, fact ∈ out.table.queue.val ↔ Reach edges seeds fact

theorem advance_spec (definitions pairs : Nat) (edges seeds : List Fact)
    (before : productive_demand.Table) (edgeLimit : Usize) (h : TableAt definitions pairs edges seeds before) :
    before.advance edgeLimit ⦃ ProgressAt definitions pairs edges seeds edgeLimit.val before ⦄ := by
  have hwidth := h.width
  subst pairs
  unfold productive_demand.Table.advance
  step with advance_loop_spec definitions edges seeds edgeLimit before h
    as ⟨seen, queue, cursor, offset, count, hrun, hstop⟩
  have hcursor : before.fact_at.val ≤ cursor.val := hrun.cursor
  step with Usize.sub_spec (x := cursor) (y := before.fact_at) (by scalar_tac)
    as ⟨advances, ha⟩
  have hcount : cursor.val = before.fact_at.val + advances.val := by scalar_tac
  have hlen : queue.len.val = queue.val.length := by scalar_tac
  have complete : (decide (cursor = queue.len)) = true ↔ cursor.val = queue.val.length := by
    rw [decide_eq_true_eq, ← hlen]
    constructor
    · intro eq
      exact congrArg (fun i : Usize => i.val) eq
    · intro eq
      apply UScalar.eq_of_val_eq
      exact eq
  refine ⟨hrun.table, rfl, rfl, hrun.queuePrefix, hrun.bound, hrun.cost, hcount, complete, ?_, ?_⟩
  · intro openRound
    change decide (cursor = queue.len) = false at openRound
    rcases hstop with closed | atLimit
    · have yes := complete.mpr closed
      rw [openRound] at yes
      contradiction
    · exact atLimit
  · intro yes f
    exact hrun.table.complete (complete.mp yes) f

theorem published_spec (t : productive_demand.Table) :
    t.published ⦃ facts => facts.val = t.queue.val ⦄ := by
  rw [productive_demand.Table.published, WP.spec_ok]
  simp [Vec.deref]

end RwLogVerified.ProductiveDemand
