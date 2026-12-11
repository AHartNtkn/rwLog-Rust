import RwLogVerified.ProductiveSourceRender

/-! Source discovery and checked capture for the productive demand table. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.ProductiveSource

structure IndexAt (size : Nat) (seen : List Bool) (keys : List Usize) : Prop where
  length : seen.length = size
  unique : keys.Nodup
  bounded : ∀ key ∈ keys, key.val < size
  count : keys.length = seen.countP id
  lookup : ∀ key : Usize, key.val < size → (seen[key.val]? = some true ↔ key ∈ keys)

theorem IndexAt.length_le {size : Nat} {seen : List Bool} {keys : List Usize}
    (h : IndexAt size seen keys) : keys.length ≤ size := by
  rw [h.count, ← h.length]
  exact List.countP_le_length

theorem initial_index {size : Nat} {seen : List Bool}
    (hseen : seen = List.replicate size false) : IndexAt size seen [] := by
  refine ⟨by simp [hseen], by simp, by simp, by simp [hseen], ?_⟩
  intro key hkey
  simp [hseen, hkey]

structure Adds {α : Type} (initial : List α) (visited : α → Prop) (out : List α) : Prop where
  order : initial <+: out
  exact_keys : ∀ key, key ∈ out ↔ key ∈ initial ∨ visited key

theorem Adds.none {α : Type} (keys : List α) : Adds keys (fun _ => False) keys :=
  ⟨⟨[], List.append_nil _⟩, by simp⟩

theorem Adds.merge {α : Type} {initial mid out : List α} {p q : α → Prop}
    (left : Adds initial p mid) (right : Adds mid q out) :
    Adds initial (fun key => p key ∨ q key) out :=
  ⟨left.order.trans right.order, fun key => by rw [right.exact_keys, left.exact_keys, or_assoc]⟩

theorem demand_spec (size : Nat) (walk : productive_source.Reader) (key : Usize)
    (h : IndexAt size walk.seen.val walk.keys.val) (hkey : key.val < size) :
    productive_source.demand walk key ⦃ next =>
      IndexAt size next.seen.val next.keys.val ∧ Adds walk.keys.val (· = key) next.keys.val ∧
        next = { walk with keys := next.keys, seen := next.seen } ⦄ := by
  rw [productive_source.demand]
  have hi : key.val < walk.seen.val.length := by rwa [h.length]
  step with Vec.index_usize_spec walk.seen key hi as ⟨entry, hentry⟩
  have hbit : walk.seen.val[key.val]? = some entry := by
    rw [List.getElem?_eq_getElem hi, ← hentry]
  cases entry with
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
    have hmem := (h.lookup key hkey).mp hbit
    exact ⟨h, ⟨⟨[], List.append_nil _⟩, fun k =>
      ⟨Or.inl, fun hm => hm.elim id (fun he => he ▸ hmem)⟩⟩, rfl⟩
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
    have hfresh : key ∉ walk.keys.val := by
      intro hm
      have ht := (h.lookup key hkey).mpr hm
      rw [hbit] at ht
      contradiction
    step with Vec.index_mut_usize_spec walk.seen key hi as ⟨old, put, _, hput⟩
    have hset : (put true).val = walk.seen.val.set key.val true := by rw [hput, Vec.set_val_eq]
    have hcount : (put true).val.countP id = walk.seen.val.countP id + 1 := by
      rw [hset, List.countP_set hi, ← hentry]
      simp
    have hlen : (put true).val.length = size := by rw [hset, List.length_set, h.length]
    have hbound : (put true).val.countP id ≤ (put true).val.length := List.countP_le_length
    have hroom : walk.keys.val.length < Usize.max := by
      have he := h.count
      scalar_tac
    step with Vec.push_spec walk.keys key hroom as ⟨keys, hkeys⟩
    refine ⟨⟨hlen, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [hkeys, ← List.concat_eq_append, List.nodup_concat] using And.intro hfresh h.unique
    · intro k hk
      rw [hkeys, List.mem_append, List.mem_singleton] at hk
      exact hk.elim (h.bounded k) (fun he => he ▸ hkey)
    · simp only [hkeys, List.length_append, List.length_singleton, hcount, h.count]
    · intro k hk
      by_cases he : k = key
      · subst k
        simp [hset, List.getElem?_set_self hi, hkeys]
      · have hv : k.val ≠ key.val := by
          intro hval
          apply he
          scalar_tac
        simpa only [hset, List.getElem?_set_ne hv.symm, hkeys, List.mem_append,
          List.mem_singleton, he, or_false] using h.lookup k hk
    · exact ⟨⟨[key], hkeys.symm⟩, fun k => by rw [hkeys, List.mem_append, List.mem_singleton]⟩

open FiniteClosure (Fact Within decodeFact)
open FinitePlan (VerticesAt FactsAt FactAt facts_decode decode GroundMemo readFactsBudget readFactsSlots)
open Optimized.FiniteJoinPlan (GroundPair readRows)

theorem PairInserted.adds {before after : List Fact} {pair : Fact}
    (h : PairInserted before pair after) : Adds before (· = pair) after := by
  rcases h with ⟨rfl, hm⟩ | ⟨rfl, _⟩
  · exact ⟨⟨[], List.append_nil _⟩, by
      intro fact
      exact ⟨Or.inl, fun hf => hf.elim id (· ▸ hm)⟩⟩
  · exact ⟨⟨[pair], rfl⟩, by simp⟩

theorem Adds.length_le {α : Type} {initial out : List α} (h : initial <+: out) :
    initial.length ≤ out.length := by
  obtain ⟨_, rfl⟩ := h
  simp

theorem PairInserted.length_le {before after : List Fact} {pair : Fact}
    (h : PairInserted before pair after) : after.length ≤ before.length + 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem pair_id_ground_spec {terms : List GTerm} {ground : List GroundPair}
    (pairs : Vec Fact) (raw : Fact) (pair : GroundPair) (hr : pairs.val.length < Usize.max)
    (hp : FactsAt terms pairs.val ground) (hOn : FactAt terms raw pair) :
    productive_source.pair_id pairs raw ⦃ out =>
      ∃ ground', FactsAt terms out.2.val ground' ∧ ground <+: ground' ∧
        out.2.val.length ≤ pairs.val.length + 1 ∧ ground'[out.1.val]? = some pair ⦄ := by
  step with pair_id_spec pairs raw hr as ⟨out, hnew, hidx⟩
  obtain ⟨key, next⟩ := out
  have hSize := hnew.length_le
  have hOne : FactsAt terms [raw] [pair] := List.Forall₂.cons hOn FactsAt.nil
  rcases hnew with ⟨he, _⟩ | ⟨he, hnot⟩
  · refine ⟨ground, he.symm ▸ hp, ⟨[], List.append_nil _⟩, hSize, ?_⟩
    rw [← facts_decode hp, List.getElem?_map, ← he, hidx, Option.map_some]
    exact congrArg some (List.cons.inj (facts_decode hOne)).1
  · have hi : key.val = ground.length := by
      have hl : key.val < next.val.length := (List.getElem?_eq_some_iff.mp hidx).1
      have hli : pairs.val.length ≤ key.val := by
        by_contra! hb
        have helem := hidx
        rw [he, List.getElem?_append_left hb, List.getElem?_eq_getElem hb,
          Option.some.injEq] at helem
        exact hnot (helem ▸ List.getElem_mem hb)
      rw [he, List.length_append, List.length_singleton] at hl
      have hlen := hp.length_eq
      omega
    refine ⟨ground ++ [pair], he.symm ▸ hp.append hOne,
      ⟨[pair], rfl⟩, hSize, ?_⟩
    simp [hi]

open Optimized.DemandUnion (read Row)
open Optimized.DemandScc (Key)

def nameAt (names : List Name) (idx : Nat) : Name :=
  names[idx]?.getD ""

theorem nameAt_get (names : List Name) (key : Key names.length) :
    nameAt names key.val = names.get key := by
  simp [nameAt]

abbrev Seed := Usize × GroundPair

def seedRows (reader : productive_source.Reader) (ground : List GroundPair) : List Seed :=
  reader.seeds.val.map fun tag => (tag.1, decodedPair ground tag.2)

theorem decodedPair_ext {before after : List GroundPair} (h : before <+: after) {id : Usize}
    (hi : id.val < before.length) : decodedPair before id = decodedPair after id := by
  obtain ⟨_, rfl⟩ := h
  simp only [decodedPair, List.getElem?_append_left hi]

structure ReaderAt (nm : Option Nat → Sym) (s : store.Store) (size : Nat)
    (reader : productive_source.Reader) (terms : List GTerm) (ground : List GroundPair) : Prop where
  inv : Inv s
  memo : GroundMemo nm s
  vertices : VerticesAt nm s.nodes.val reader.vertices.val terms
  dictionary : FactsAt terms reader.pairs.val ground
  keys : IndexAt size reader.seen.val reader.keys.val
  edgesBound : ∀ edge ∈ reader.reverse_edges.val, Within size edge
  seedsBound : ∀ seed ∈ reader.seeds.val, ProductiveDemand.Fits size reader.pairs.val.length seed
  edgeSlots : reader.reverse_edges.val.length ≤ reader.inspected.val
  seedSlots : reader.seeds.val.length ≤ reader.inspected.val
  pairSlots : reader.pairs.val.length ≤ reader.inspected.val

structure ScanPost (nm : Option Nat → Sym) (names : List Name) (s : store.Store)
    (owner fuel : Usize) (body : Rel) (before : productive_source.Reader)
    (ground : List GroundPair)
    (out : productive_source.Scan × store.Store × productive_source.Reader) : Prop where
  nodes : out.2.1.nodes.val = s.nodes.val
  beforeCount : before.inspected.val ≤ out.2.2.inspected.val
  fuelBound : out.2.2.inspected.val ≤ fuel.val
  spent : out.2.1.ticks.val ≤ s.ticks.val +
    (out.2.2.inspected.val - before.inspected.val) * (3 + 10 * s.nodes.val.length)
  model : ∃ terms' ground', ReaderAt nm out.2.1 names.length out.2.2 terms' ground' ∧
    match out.1 with
    | .Ready => ∃ row, read names body = some row ∧
        Adds before.keys.val (fun key => ∃ call ∈ row.calls, key.val = call.val) out.2.2.keys.val ∧
        Adds before.reverse_edges.val
          (fun edge => edge.2 = owner ∧ ∃ call ∈ row.calls, edge.1.val = call.val) out.2.2.reverse_edges.val ∧
        Adds (seedRows before ground) (fun seed => seed.1 = owner ∧ seed.2 ∈ row.seeds)
          (seedRows out.2.2 ground')
    | .Unsupported => True
    | .WorkLimit => out.2.2.inspected.val = fuel.val

private theorem lookup_at (names : List Name) (h : names.Nodup) (key : Key names.length) :
    names.finIdxOf? (nameAt names key.val) = some key := by
  rw [nameAt_get]
  refine List.finIdxOf?_eq_some_iff.mpr ⟨rfl, ?_⟩
  intro j hlt he
  exact (Nat.ne_of_lt hlt) (h.getElem_inj_iff.mp he)

private theorem prefix_seedRows {reader : productive_source.Reader} {old next : List GroundPair}
    (hg : old <+: next) (hbound : ∀ seed ∈ reader.seeds.val, seed.2.val < old.length) :
    seedRows reader old = seedRows reader next := by
  apply List.map_congr_left
  intro seed hs
  rw [decodedPair_ext hg (hbound seed hs)]

private theorem ScanPost.stop {nm : Option Nat → Sym} {names : List Name} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    {owner fuel : Usize} {body : Rel} (h : ReaderAt nm s names.length reader terms ground)
    (he : reader.inspected = fuel) :
    ScanPost nm names s owner fuel body reader ground (.WorkLimit, s, reader) := by
  refine ⟨rfl, le_rfl, by simp [he], by simp, ⟨terms, ground, h, ?_⟩⟩
  simp [he]

private theorem ReaderAt.with_count {nm : Option Nat → Sym} {s : store.Store} {size : Nat}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair} {next : Usize}
    (h : ReaderAt nm s size reader terms ground) (hi : reader.inspected.val ≤ next.val) :
    ReaderAt nm s size { reader with inspected := next } terms ground :=
  ⟨h.inv, h.memo, h.vertices, h.dictionary, h.keys, h.edgesBound, h.seedsBound,
    h.edgeSlots.trans hi, h.seedSlots.trans hi, h.pairSlots.trans hi⟩

private theorem ScanPost.unsupported {nm : Option Nat → Sym} {names : List Name} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    {owner fuel next : Usize} {body : Rel} (h : ReaderAt nm s names.length reader terms ground)
    (hi : reader.inspected.val ≤ next.val) (hf : next.val ≤ fuel.val) :
    ScanPost nm names s owner fuel body reader ground
      (.Unsupported, s, { reader with inspected := next }) :=
  ⟨rfl, hi, hf, Nat.le_add_right .., ⟨terms, ground, h.with_count hi, trivial⟩⟩

private theorem ScanPost.zero {nm : Option Nat → Sym} {names : List Name} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    {owner fuel next : Usize} (h : ReaderAt nm s names.length reader terms ground)
    (hi : reader.inspected.val ≤ next.val) (hf : next.val ≤ fuel.val) :
    ScanPost nm names s owner fuel .zero reader ground (.Ready, s, { reader with inspected := next }) := by
  refine ⟨rfl, hi, hf, Nat.le_add_right .., ⟨terms, ground, h.with_count hi, ?_⟩⟩
  refine ⟨⟨[], []⟩, rfl, ⟨⟨[], List.append_nil _⟩, ?_⟩, ⟨⟨[], List.append_nil _⟩, ?_⟩,
    ⟨⟨[], List.append_nil _⟩, ?_⟩⟩ <;> simp [seedRows]

private theorem scan_call_spec {nm : Option Nat → Sym} {names : List Name} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    {owner fuel next target : Usize} (hNames : names.Nodup)
    (h : ReaderAt nm s names.length reader terms ground) (hOwner : owner.val < names.length)
    (hi : next.val = reader.inspected.val + 1) (hf : next.val ≤ fuel.val) :
    (if target >= reader.seen.len then ok (productive_source.Scan.Unsupported, s, { reader with inspected := next })
    else do
      let edges ← productive_source.add_edge reader.reverse_edges target owner
      let after ← productive_source.demand { reader with inspected := next, reverse_edges := edges } target
      ok (productive_source.Scan.Ready, s, after)) ⦃ ScanPost nm names s owner fuel (.call (nameAt names target.val)) reader ground ⦄ := by
  split
  · rw [WP.spec_ok]
    exact ScanPost.unsupported h (by omega) hf
  · have hTarget : target.val < names.length := by
      have he := h.keys.length
      scalar_tac
    have hroom : reader.reverse_edges.val.length < Usize.max := by
      have he := h.edgeSlots
      scalar_tac
    unfold productive_source.add_edge
    step with pair_id_spec reader.reverse_edges (target, owner) hroom as ⟨edgeResult, he, _⟩
    obtain ⟨_, edges⟩ := edgeResult
    step with demand_spec names.length { reader with inspected := next, reverse_edges := edges } target
      h.keys hTarget as ⟨after, hIdx, hAdd, hAfter⟩
    let key : Key names.length := ⟨target.val, hTarget⟩
    have hn : names.finIdxOf? (nameAt names target.val) = some key := lookup_at names hNames key
    have hFields : after.inspected = next ∧ after.reverse_edges = edges ∧ after.pairs = reader.pairs ∧
        after.vertices = reader.vertices ∧ after.seeds = reader.seeds := by
      exact ⟨by simpa only using congrArg productive_source.Reader.inspected hAfter,
        by simpa only using congrArg productive_source.Reader.reverse_edges hAfter,
        by simpa only using congrArg productive_source.Reader.pairs hAfter,
        by simpa only using congrArg productive_source.Reader.vertices hAfter,
        by simpa only using congrArg productive_source.Reader.seeds hAfter⟩
    obtain ⟨hCount, hEdges, hPairs, hVertices, hSeeds⟩ := hFields
    have hBound (edge : Fact) (hMem : edge ∈ after.reverse_edges.val) : Within names.length edge := by
      rw [hEdges] at hMem
      rcases (he.adds.exact_keys edge).mp hMem with old | rfl
      · exact h.edgesBound edge old
      · exact ⟨hTarget, hOwner⟩
    have hReader : ReaderAt nm s names.length after terms ground :=
      ⟨h.inv, h.memo, by rw [hVertices]; exact h.vertices, by rw [hPairs]; exact h.dictionary,
        hIdx, hBound, by rw [hPairs, hSeeds]; exact h.seedsBound,
        by rw [hCount, hEdges]; exact he.length_le.trans (by have := h.edgeSlots; omega),
        by rw [hCount, hSeeds]; have := h.seedSlots; omega,
        by rw [hCount, hPairs]; have := h.pairSlots; omega⟩
    refine ⟨rfl, by rw [hCount]; omega, by rwa [hCount], Nat.le_add_right ..,
      ⟨terms, ground, hReader, ⟨⟨[], [key]⟩, ?_, ?_, ?_, ?_⟩⟩⟩
    · simp [Optimized.DemandUnion.read, hn]
    · refine ⟨hAdd.order, fun k => ?_⟩
      rw [hAdd.exact_keys]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · exact fun hk => hk.elim Or.inl (fun heq => Or.inr (congrArg UScalar.val heq))
      · exact fun hk => hk.elim Or.inl (fun heq => Or.inr (UScalar.eq_of_val_eq heq))
    · rw [hEdges]
      refine ⟨he.adds.order, fun e => ?_⟩
      rw [he.adds.exact_keys]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · exact fun hd => hd.elim Or.inl (fun hd' => Or.inr
          ⟨congrArg Prod.snd hd', congrArg (fun e : Fact => e.1.val) hd'⟩)
      · exact fun hd => hd.elim Or.inl (fun hd' => Or.inr
          (Prod.ext (UScalar.eq_of_val_eq hd'.2) hd'.1))
    · simp only [seedRows, hSeeds]
      exact ⟨⟨[], List.append_nil _⟩, by simp⟩

private theorem scan_span_spec {nm : Option Nat → Sym} {names : List Name} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    {owner fuel next : Usize} {sp : span.Span} {src : Span} (hNm : Function.Injective nm)
    (h : ReaderAt nm s names.length reader terms ground) (hOwner : owner.val < names.length)
    (hi : next.val = reader.inspected.val + 1) (hf : next.val ≤ fuel.val)
    (hSpan : ExprAt nm (nameAt names) s (.Span sp) (.span src))
    (hRoom : Room s (3 + 10 * s.nodes.val.length)) :
    (do
      let (b, arena, vertices, facts) ← finite_plan.read_facts s reader.vertices (Vec.new Fact) (.Span sp)
      if b then
        if facts.len != 1#usize then
          ok (productive_source.Scan.Unsupported, arena, { reader with vertices, inspected := next })
        else
          let pair ← Vec.index_usize facts 0#usize
          let (id, pairs) ← productive_source.pair_id reader.pairs pair
          let seeds ← Vec.push reader.seeds (owner, id)
          ok (productive_source.Scan.Ready, arena, { reader with seeds, vertices, pairs, inspected := next })
      else
        ok (productive_source.Scan.Unsupported, arena, { reader with vertices, inspected := next })) ⦃
      ScanPost nm names s owner fuel (.span src) reader ground ⦄ := by
  have hBudget : readFactsBudget s.nodes.val.length (.span src) = 3 + 10 * s.nodes.val.length := by
    simp [readFactsBudget, readFactsSlots]
  have hCap : (Vec.new Fact).val.length + readFactsSlots (.span src) ≤ Usize.max := by
    simp [readFactsSlots]
    exact (by decide : 1 ≤ 4294967295).trans usize_max_ge
  step with FinitePlan.read_facts_spec (names := nameAt names) s reader.vertices (Vec.new Fact)
    (.Span sp) hNm h.inv hSpan h.memo h.vertices (prior := []) FactsAt.nil (hBudget ▸ hRoom) hCap
    as ⟨supported, arena, vertices, facts, terms', added, hRead⟩
  have hSpent : arena.ticks.val ≤ s.ticks.val +
      (next.val - reader.inspected.val) * (3 + 10 * s.nodes.val.length) := by
    simpa [hi, hBudget] using hRead.cost
  obtain ⟨extended, hExt⟩ := hRead.vertex_ext
  have hFacts : FactsAt terms' reader.pairs.val ground := hExt.symm ▸ h.dictionary.grow extended
  have hInc : reader.inspected.val ≤ next.val := by omega
  have hUnsupported : ScanPost nm names s owner fuel (.span src) reader ground
      (.Unsupported, arena, { reader with vertices, inspected := next }) :=
    ⟨hRead.nodes, hInc, hf, hSpent, ⟨terms', ground, ⟨hRead.inv, hRead.memo, hRead.vertices,
      hFacts, h.keys, h.edgesBound, h.seedsBound, h.edgeSlots.trans hInc,
      h.seedSlots.trans hInc, h.pairSlots.trans hInc⟩, trivial⟩⟩
  cases hSupp : supported with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact hUnsupported
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    split
    · rw [WP.spec_ok]
      exact hUnsupported
    · rename_i hLen
      have hOne : facts.val.length = 1 := by simpa using hLen
      have hId : (0#usize : Usize).val < facts.val.length := by scalar_tac
      step with Vec.index_usize_spec facts 0#usize hId as ⟨raw, hRaw⟩
      have hRawAt : facts.val[0]? = some raw := by
        rw [List.getElem?_eq_getElem (by omega : 0 < facts.val.length)]
        exact congrArg some hRaw.symm
      have hAdded : added.length = 1 := by
        have hl := hRead.factsAt.length_eq
        simp at hl
        omega
      obtain ⟨pair, hPair⟩ := List.length_eq_one_iff.mp hAdded
      have hAt : FactAt terms' raw pair := by
        apply FactsAt.at_index (by simpa only [List.nil_append] using hRead.factsAt) 0 raw pair hRawAt
        simp [hPair]
      have hPairRoom : reader.pairs.val.length < Usize.max := by
        have := h.pairSlots
        scalar_tac
      step with pair_id_ground_spec reader.pairs raw pair hPairRoom hFacts hAt
        as ⟨pairId, pairs, newGround, hDict, hGrows, hCount, hFind⟩
      have hSeedRoom : reader.seeds.val.length < Usize.max := by
        have := h.seedSlots
        scalar_tac
      step with Vec.push_spec reader.seeds (owner, pairId) hSeedRoom as ⟨seeds, hSeeds⟩
      have hIdNew : pairId.val < pairs.val.length := (hDict.length_eq).symm ▸ (List.getElem?_eq_some_iff.mp hFind).1
      have hPrefix (tag : Fact) (ht : tag ∈ reader.seeds.val) : tag.2.val < ground.length :=
        hFacts.length_eq ▸ (h.seedsBound tag ht).2
      have hNewBound (tag : Fact) (ht : tag ∈ seeds.val) :
          ProductiveDemand.Fits names.length pairs.val.length tag := by
        rw [hSeeds, List.mem_append] at ht
        rcases ht with hold | hone
        · have hB := h.seedsBound tag hold
          have hExtend := Adds.length_le hGrows
          exact ⟨hB.1, by have := hPrefix tag hold; have := hDict.length_eq; omega⟩
        · obtain rfl := List.mem_singleton.mp hone
          exact ⟨hOwner, hIdNew⟩
      have hOld := prefix_seedRows hGrows hPrefix
      have hPairVal : decodedPair newGround pairId = pair := by simp [decodedPair, hFind]
      have hSeed : seedRows { reader with seeds, vertices, pairs, inspected := next } newGround =
          seedRows reader ground ++ [(owner, pair)] := by
        unfold seedRows
        simp only [hSeeds, List.map_append, List.map_cons, List.map_nil, hPairVal]
        exact congrArg (· ++ [(owner, pair)]) hOld.symm
      have hSeedCnt : seeds.val.length ≤ next.val := by simp [hSeeds]; have := h.seedSlots; omega
      have hPairCnt : pairs.val.length ≤ next.val := by have := h.pairSlots; omega
      refine ⟨hRead.nodes, hInc, hf, hSpent, ⟨terms', newGround, ⟨hRead.inv, hRead.memo,
          hRead.vertices, hDict, h.keys, h.edgesBound, hNewBound, h.edgeSlots.trans hInc,
          hSeedCnt, hPairCnt⟩,
          ⟨⟨[pair], []⟩, ?_, ?_, ?_, ?_⟩⟩⟩
      · simp [Optimized.DemandUnion.read, hRead.shape hSupp, hPair]
      · exact ⟨⟨[], List.append_nil _⟩, by simp⟩
      · exact ⟨⟨[], List.append_nil _⟩, by simp⟩
      · rw [hSeed]
        refine ⟨⟨[(owner, pair)], rfl⟩, ?_⟩
        intro tag
        simp [Prod.ext_iff]

def remaining (s : store.Store) (fuel : Usize) (reader : productive_source.Reader) : Nat :=
  (fuel.val - reader.inspected.val) * (3 + 10 * s.nodes.val.length)

theorem ScanPost.room {nm : Option Nat → Sym} {names : List Name}
    {s : store.Store} {owner fuel : Usize} {body : Rel} {before : productive_source.Reader}
    {ground : List GroundPair} {out : productive_source.Scan × store.Store × productive_source.Reader}
    (h : ScanPost nm names s owner fuel body before ground out) (hr : Room s (remaining s fuel before)) :
    Room out.2.1 (remaining out.2.1 fuel out.2.2) := by
  unfold Room remaining at *
  rw [h.nodes]
  have hEq : fuel.val - before.inspected.val =
      (out.2.2.inspected.val - before.inspected.val) + (fuel.val - out.2.2.inspected.val) := by
    have := h.beforeCount
    have := h.fuelBound
    omega
  rw [hEq, Nat.add_mul] at hr
  have := h.spent
  omega

private theorem ScanPost.startNode {nm : Option Nat → Sym} {names : List Name}
    {s : store.Store} {owner fuel next : Usize} {body : Rel} {before : productive_source.Reader}
    {ground : List GroundPair} {out : productive_source.Scan × store.Store × productive_source.Reader}
    (h : ScanPost nm names s owner fuel body { before with inspected := next } ground out)
    (hi : before.inspected.val ≤ next.val) :
    ScanPost nm names s owner fuel body before ground out := by
  refine ⟨h.nodes, hi.trans h.beforeCount, h.fuelBound, ?_, h.model⟩
  exact h.spent.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hi _)) _)

private theorem ScanPost.leftStopped {nm : Option Nat → Sym} {names : List Name}
    {s : store.Store} {owner fuel : Usize} {left right : Rel} {before : productive_source.Reader}
    {ground : List GroundPair} {out : productive_source.Scan × store.Store × productive_source.Reader}
    (h : ScanPost nm names s owner fuel left before ground out) (stopped : out.1 ≠ .Ready) :
    ScanPost nm names s owner fuel (.or left right) before ground out := by
  obtain ⟨terms, ground', hReader, hModel⟩ := h.model
  refine ⟨h.nodes, h.beforeCount, h.fuelBound, h.spent, ⟨terms, ground', hReader, ?_⟩⟩
  cases he : out.1 with
  | Unsupported => trivial
  | WorkLimit => simpa only [he] using hModel
  | Ready => exact (stopped he).elim

private theorem ScanPost.finishOr {nm : Option Nat → Sym} {names : List Name}
    {s s' : store.Store} {owner fuel : Usize} {left right : Rel} {before mid : productive_source.Reader}
    {ground ground' : List GroundPair} {out : productive_source.Scan × store.Store × productive_source.Reader}
    (hl : ScanPost nm names s owner fuel left before ground (.Ready, s', mid))
    (leftRow : Row names.length) (hLeft : read names left = some leftRow)
    (hKeys : Adds before.keys.val (fun key => ∃ call ∈ leftRow.calls, key.val = call.val) mid.keys.val)
    (hEdges : Adds before.reverse_edges.val
      (fun edge => edge.2 = owner ∧ ∃ call ∈ leftRow.calls, edge.1.val = call.val) mid.reverse_edges.val)
    (hSeeds : Adds (seedRows before ground) (fun seed => seed.1 = owner ∧ seed.2 ∈ leftRow.seeds)
      (seedRows mid ground'))
    (hr : ScanPost nm names s' owner fuel right mid ground' out) :
    ScanPost nm names s owner fuel (.or left right) before ground out := by
  have hNodes := hl.nodes
  have hAfter := hr.nodes
  have hSpent := hl.spent
  have hSpent' := hr.spent
  have hCount := hl.beforeCount
  have hCount' := hr.beforeCount
  dsimp only at hNodes hSpent hCount
  rw [hNodes] at hSpent'
  have hDiff : out.2.2.inspected.val - before.inspected.val =
      (mid.inspected.val - before.inspected.val) + (out.2.2.inspected.val - mid.inspected.val) := by omega
  obtain ⟨terms, nextGround, hReader, hRight⟩ := hr.model
  refine ⟨hAfter.trans hNodes, hCount.trans hCount', hr.fuelBound, ?_, ⟨terms, nextGround, hReader, ?_⟩⟩
  · rw [hDiff, Nat.add_mul]
    omega
  · cases hs : out.1 with
    | Unsupported => trivial
    | WorkLimit => simpa only [hs] using hRight
    | Ready =>
      rw [hs] at hRight
      obtain ⟨rightRow, hRight, keys, edges, seeds⟩ := hRight
      refine ⟨⟨leftRow.seeds ++ rightRow.seeds, leftRow.calls ++ rightRow.calls⟩,
        by simp [Optimized.DemandUnion.read, hLeft, hRight], ?_, ?_, ?_⟩
      · have hk := hKeys.merge keys
        refine ⟨hk.order, fun k => ?_⟩
        rw [hk.exact_keys]
        simp only [List.mem_append, or_and_right, exists_or]
      · have he := hEdges.merge edges
        refine ⟨he.order, fun e => ?_⟩
        rw [he.exact_keys]
        simp only [List.mem_append, or_and_right, exists_or, and_or_left]
      · have hb := hSeeds.merge seeds
        refine ⟨hb.order, fun seed => ?_⟩
        rw [hb.exact_keys]
        simp only [List.mem_append, and_or_left]

theorem scan_spec {nm : Option Nat → Sym} {names : List Name}
    {s : store.Store} {reader : productive_source.Reader} {terms : List GTerm}
    {ground : List GroundPair} {owner fuel : Usize} {expr : eval.Expr} {body : Rel}
    (hNm : Function.Injective nm) (hNames : names.Nodup) (hOwner : owner.val < names.length)
    (he : ExprAt nm (nameAt names) s expr body)
    (h : ReaderAt nm s names.length reader terms ground)
    (hfuel : reader.inspected.val ≤ fuel.val) (hRoom : Room s (remaining s fuel reader)) :
    productive_source.scan s reader owner expr fuel ⦃ ScanPost nm names s owner fuel body reader ground ⦄ := by
  induction expr generalizing s reader terms ground body
  all_goals
    rw [productive_source.scan.eq_def]
    split
  all_goals try solve
    | rw [WP.spec_ok]
      exact ScanPost.stop h (by assumption)
  all_goals
    have hlt : reader.inspected.val < fuel.val := by scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := reader.inspected) (y := 1#usize) (by scalar_tac))
    intro i hAdd
    have hi : i.val = reader.inspected.val + 1 := by scalar_tac
    have hif : i.val ≤ fuel.val := by omega
    cases he
    dsimp only
  case Zero.isFalse.zero =>
    rw [WP.spec_ok]
    exact ScanPost.zero h (by omega) hif
  case Span.isFalse.span ht =>
    apply scan_span_spec hNm h hOwner hi hif (.span ht)
    apply hRoom.mono
    exact Nat.le_mul_of_pos_left _ (by omega)
  case Call.isFalse.call => exact scan_call_spec hNames h hOwner hi hif
  case Seq.isFalse.seq | And.isFalse.and | Conv.isFalse.conv =>
    rw [WP.spec_ok]
    exact ScanPost.unsupported h (by omega) hif
  case Or.isFalse.or _ _ il ir _ l r hl hr =>
    have hInc : reader.inspected.val ≤ i.val := by omega
    have hRoomInc : Room s (remaining s fuel { reader with inspected := i }) :=
      hRoom.mono (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hInc _))
    apply WP.spec_bind (il hl (h.with_count hInc) hif hRoomInc)
    rintro ⟨status, s', mid⟩ hMiddle
    cases status with
    | Unsupported =>
      exact (WP.spec_ok _).2 ((hMiddle.leftStopped (right := r) (by intro he; cases he)).startNode hInc)
    | WorkLimit =>
      exact (WP.spec_ok _).2 ((hMiddle.leftStopped (right := r) (by intro he; cases he)).startNode hInc)
    | Ready =>
      obtain ⟨terms', ground', hReader, row, hRow, hKeys, hEdges, hSeeds⟩ := hMiddle.model
      have hExt : Extends s s' := ⟨[], by simpa using hMiddle.nodes⟩
      refine WP.spec_mono (ir (hr.extends hExt) hReader hMiddle.fuelBound (hMiddle.room hRoomInc)) ?_
      intro out hOut
      exact (hMiddle.finishOr row hRow hKeys hEdges hSeeds hOut).startNode hInc

end RwLogVerified.ProductiveSource
