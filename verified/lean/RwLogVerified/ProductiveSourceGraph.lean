import RwLogVerified.ProductiveSourceCapture

/-! Recursive source discovery and the final native capture certificate. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog
open RwLog.Optimized.DemandUnion (Row Graph GraphAt bodyAt callsOf callEdges)
open RwLog.Optimized.DemandScc (Key Edge)
open RwLog.Optimized.FiniteJoinPlan (GroundPair)

namespace RwLogVerified.ProductiveSource

open FiniteClosure (Fact Within)
open FinitePlan (VerticesAt FactsAt GroundMemo groundMemo_empty)

def keyOf {size : Nat} (root : Key size) (key : Usize) : Key size :=
  if hb : key.val < size then ⟨key.val, hb⟩ else root

theorem keyOf_val {size : Nat} {root : Key size} {key : Usize} (hb : key.val < size) :
    (keyOf root key).val = key.val := by simp [keyOf, hb]

theorem keyOf_injective {size : Nat} (root : Key size) (key other : Usize)
    (hk : key.val < size) (ho : other.val < size) (h : keyOf root key = keyOf root other) : key = other :=
  UScalar.eq_of_val_eq (by simpa [keyOf_val hk, keyOf_val ho] using congrArg Fin.val h)

abbrev EdgePresent {size : Nat} (root : Key size) (edges : List Fact) (key user : Key size) : Prop :=
  ∃ edge ∈ edges, keyOf root edge.1 = key ∧ keyOf root edge.2 = user

abbrev SeedPresent {size : Nat} (root : Key size) (seeds : List Seed)
    (user : Key size) (pair : GroundPair) : Prop :=
  ∃ seed ∈ seeds, keyOf root seed.1 = user ∧ seed.2 = pair

abbrev processed {size : Nat} (root : Key size) (keys : List Usize) (count : Nat) : List (Key size) :=
  (keys.take count).map (keyOf root)

structure WalkAt (nm : Option Nat → Sym) (P : Program) (names : List Name)
    (root : Key names.length) (s : store.Store) (reader : productive_source.Reader)
    (terms : List GTerm) (ground : List GroundPair) (cursor : Nat) : Prop where
  readerAt : ReaderAt nm s names.length reader terms ground
  cursorBound : cursor ≤ reader.keys.val.length
  rootDemanded : root ∈ reader.keys.val.map (keyOf root)
  reachable : ∀ key ∈ reader.keys.val.map (keyOf root),
    Relation.ReflTransGen (Edge (callEdges P names)) root key
  bodies : ∀ owner ∈ processed root reader.keys.val cursor, (bodyAt P names owner).isSome
  discovered : ∀ edge ∈ reader.reverse_edges.val, edge.1 ∈ reader.keys.val
  edges : ∀ key owner, EdgePresent root reader.reverse_edges.val key owner ↔
    owner ∈ processed root reader.keys.val cursor ∧ key ∈ callsOf (bodyAt P names owner)
  seeds : ∀ owner pair, SeedPresent root (seedRows reader ground) owner pair ↔
    owner ∈ processed root reader.keys.val cursor ∧
      pair ∈ ((bodyAt P names owner).map Row.seeds).getD []

private theorem processed_append {size : Nat} {root : Key size} {keys next : List Usize}
    {cursor : Nat} (h : keys <+: next) (hi : cursor < keys.length) :
    processed root next (cursor + 1) = processed root keys cursor ++ [keyOf root keys[cursor]] := by
  obtain ⟨suffix, rfl⟩ := h
  unfold processed
  rw [List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_cons, List.map_nil]

private theorem newlyDiscovered {P : Program} {names : List Name} {root : Key names.length}
    {before next : List Usize} {owner : Usize} {row : Row names.length}
    (hOwner : keyOf root owner ∈ before.map (keyOf root))
    (hRead : bodyAt P names (keyOf root owner) = some row)
    (hKeys : Adds before (fun k => ∃ dep ∈ row.calls, k.val = dep.val) next)
    (hBound : ∀ k ∈ next, k.val < names.length)
    (hFrom : ∀ key ∈ before.map (keyOf root), Relation.ReflTransGen (Edge (callEdges P names)) root key) :
    ∀ key ∈ next.map (keyOf root), Relation.ReflTransGen (Edge (callEdges P names)) root key := by
  intro key hm
  obtain ⟨raw, hRaw, rfl⟩ := List.mem_map.mp hm
  rcases (hKeys.exact_keys raw).mp hRaw with old | ⟨dep, hDep, hEq⟩
  · exact hFrom _ (List.mem_map.mpr ⟨raw, old, rfl⟩)
  · have he : keyOf root raw = dep := Fin.ext ((keyOf_val (hBound raw hRaw)).trans hEq)
    rw [he]
    apply (hFrom _ hOwner).tail
    simp [Edge, callEdges, callsOf, hRead, hDep]

private theorem Adds.exists_iff {α : Type} {before after : List α} {p : α → Prop}
    (h : Adds before p after) (q : α → Prop) :
    (∃ a ∈ after, q a) ↔ (∃ a ∈ before, q a) ∨ (∃ a ∈ after, p a ∧ q a) := by
  constructor
  · rintro ⟨a, ha, hq⟩
    exact ((h.exact_keys a).mp ha).elim (fun hold => Or.inl ⟨a, hold, hq⟩)
      (fun hp => Or.inr ⟨a, ha, hp, hq⟩)
  · rintro (⟨a, ha, hq⟩ | ⟨a, ha, _, hq⟩)
    · exact ⟨a, (h.exact_keys a).mpr (Or.inl ha), hq⟩
    · exact ⟨a, ha, hq⟩

private theorem WalkAt.next {nm : Option Nat → Sym} {P : Program} {names : List Name}
    {root : Key names.length} {s s' : store.Store} {reader after : productive_source.Reader}
    {terms terms' : List GTerm} {ground ground' : List GroundPair} {cursor : Nat}
    (h : WalkAt nm P names root s reader terms ground cursor)
    (hIdx : cursor < reader.keys.val.length) (row : Row names.length)
    (hRow : bodyAt P names (keyOf root reader.keys.val[cursor]) = some row)
    (hReader : ReaderAt nm s' names.length after terms' ground')
    (hKeys : Adds reader.keys.val (fun key => ∃ call ∈ row.calls, key.val = call.val) after.keys.val)
    (hEdges : Adds reader.reverse_edges.val
      (fun edge => edge.2 = reader.keys.val[cursor] ∧ ∃ call ∈ row.calls, edge.1.val = call.val) after.reverse_edges.val)
    (hSeeds : Adds (seedRows reader ground) (fun seed => seed.1 = reader.keys.val[cursor] ∧ seed.2 ∈ row.seeds)
      (seedRows after ground')) :
    WalkAt nm P names root s' after terms' ground' (cursor + 1) := by
  let owner := reader.keys.val[cursor]
  have hOwner : keyOf root owner ∈ reader.keys.val.map (keyOf root) :=
    List.mem_map.mpr ⟨owner, List.getElem_mem hIdx, rfl⟩
  have hOld : ∀ a ∈ reader.keys.val.map (keyOf root), a ∈ after.keys.val.map (keyOf root) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨k, (hKeys.exact_keys k).mpr (Or.inl hk), rfl⟩
  have hp := processed_append (root := root) hKeys.order hIdx
  have hCalls : callsOf (bodyAt P names (keyOf root owner)) = row.calls := by simp [owner, hRow, callsOf]
  have hPairs : ((bodyAt P names (keyOf root owner)).map Row.seeds).getD [] = row.seeds := by simp [owner, hRow]
  refine ⟨hReader, hIdx.trans_le (Adds.length_le hKeys.order), hOld _ h.rootDemanded,
    newlyDiscovered hOwner hRow hKeys hReader.keys.bounded h.reachable, ?_, ?_, ?_, ?_⟩
  · intro key hk
    rw [hp, List.mem_append, List.mem_singleton] at hk
    rcases hk with old | rfl
    · exact h.bodies key old
    · simp [hRow]
  · intro edge he
    rcases (hEdges.exact_keys edge).mp he with old | ⟨_, dep, hDep, hEq⟩
    · exact (hKeys.exact_keys _).mpr (Or.inl (h.discovered edge old))
    · exact (hKeys.exact_keys _).mpr (Or.inr ⟨dep, hDep, hEq⟩)
  · intro key user
    have hAdd : (∃ edge ∈ after.reverse_edges.val, (edge.2 = owner ∧
        ∃ call ∈ row.calls, edge.1.val = call.val) ∧ keyOf root edge.1 = key ∧ keyOf root edge.2 = user) ↔
        user = keyOf root owner ∧ key ∈ row.calls := by
      constructor
      · rintro ⟨edge, he, ⟨hUser, dep, hDep, hVal⟩, hKey, hu⟩
        have hBnd := hReader.edgesBound edge he
        have hEq : keyOf root edge.1 = dep := Fin.ext ((keyOf_val hBnd.1).trans hVal)
        exact ⟨hu.symm.trans (congrArg (keyOf root) hUser), (hEq.symm.trans hKey) ▸ hDep⟩
      · rintro ⟨rfl, hk⟩
        have hCap : after.seen.val.length ≤ UScalar.max .Usize := by scalar_tac
        have hSize := hReader.keys.length
        have hb : key.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalar.max] at hCap
          have := key.isLt
          omega
        let native := (Usize.ofNatCore key.val hb, owner)
        have hNative : native.1.val = key.val := Usize.ofNatCore_val_eq hb
        refine ⟨native, (hEdges.exact_keys native).mpr (Or.inr ⟨rfl, key, hk, hNative⟩),
          ⟨rfl, key, hk, hNative⟩, Fin.ext ((keyOf_val ?_).trans hNative), rfl⟩
        rw [hNative]
        exact key.isLt
    have hChange := hEdges.exists_iff (fun edge => keyOf root edge.1 = key ∧ keyOf root edge.2 = user)
    rw [hAdd] at hChange
    calc
      _ ↔ EdgePresent root reader.reverse_edges.val key user ∨
          (user = keyOf root owner ∧ key ∈ row.calls) := hChange
      _ ↔ _ := by
        rw [h.edges key user, hp, List.mem_append, List.mem_singleton]
        by_cases hu : user = keyOf root owner
        · simp [owner, hu, hCalls]
        · simp [owner, hu]
  · intro user pair
    have hAdd : (∃ seed ∈ seedRows after ground', (seed.1 = owner ∧ seed.2 ∈ row.seeds) ∧
        keyOf root seed.1 = user ∧ seed.2 = pair) ↔ user = keyOf root owner ∧ pair ∈ row.seeds := by
      constructor
      · rintro ⟨seed, _, ⟨he, hm⟩, ho, hPair⟩
        exact ⟨ho.symm.trans (congrArg (keyOf root) he), hPair ▸ hm⟩
      · rintro ⟨rfl, hm⟩
        exact ⟨(owner, pair), (hSeeds.exact_keys _).mpr (Or.inr ⟨rfl, hm⟩), ⟨rfl, hm⟩, rfl, rfl⟩
    have hChange := hSeeds.exists_iff (fun seed => keyOf root seed.1 = user ∧ seed.2 = pair)
    rw [hAdd] at hChange
    calc
      _ ↔ SeedPresent root (seedRows reader ground) user pair ∨
          (user = keyOf root owner ∧ pair ∈ row.seeds) := hChange
      _ ↔ _ := by
        rw [h.seeds user pair, hp, List.mem_append, List.mem_singleton]
        by_cases hu : user = keyOf root owner
        · simp [owner, hu, hPairs]
        · simp [owner, hu]

structure WalkReport (nm : Option Nat → Sym) (names : List Name) (P : Program)
    (root : Key names.length) (fuel : Usize) (s : store.Store) (reader : productive_source.Reader)
    (out : productive_source.Scan × store.Store × productive_source.Reader) : Prop where
  nodes : out.2.1.nodes.val = s.nodes.val
  spent : out.2.1.ticks.val ≤ s.ticks.val +
    (out.2.2.inspected.val - reader.inspected.val) * (3 + 10 * s.nodes.val.length)
  room : Room out.2.1 (remaining out.2.1 fuel out.2.2)
  count : reader.inspected.val ≤ out.2.2.inspected.val
  fuelBound : out.2.2.inspected.val ≤ fuel.val
  outcome : ∃ terms ground, ReaderAt nm out.2.1 names.length out.2.2 terms ground ∧
    match out.1 with
    | .Ready => WalkAt nm P names root out.2.1 out.2.2 terms ground out.2.2.keys.val.length
    | .Unsupported => True
    | .WorkLimit => out.2.2.inspected.val = fuel.val

private structure WalkInv (nm : Option Nat → Sym) (names : List Name) (P : Program)
    (root : Key names.length) (fuel : Usize) (s : store.Store) (reader : productive_source.Reader)
    (state : store.Store × productive_source.Reader × Usize) : Prop where
  nodes : state.1.nodes.val = s.nodes.val
  spent : state.1.ticks.val ≤ s.ticks.val +
    (state.2.1.inspected.val - reader.inspected.val) * (3 + 10 * s.nodes.val.length)
  room : Room state.1 (remaining state.1 fuel state.2.1)
  count : reader.inspected.val ≤ state.2.1.inspected.val
  fuelBound : state.2.1.inspected.val ≤ fuel.val
  walk : ∃ terms ground, WalkAt nm P names root state.1 state.2.1 terms ground state.2.2.val

private theorem WalkInv.afterScan {nm : Option Nat → Sym} {names : List Name} {P : Program}
    {root : Key names.length} {fuel owner i : Usize} {s s' : store.Store}
    {initial current : productive_source.Reader} {ground : List GroundPair} {body : Rel}
    {out : productive_source.Scan × store.Store × productive_source.Reader}
    (h : WalkInv nm names P root fuel s initial (s', current, i))
    (hs : ScanPost nm names s' owner fuel body current ground out) :
    out.2.1.nodes.val = s.nodes.val ∧ out.2.1.ticks.val ≤ s.ticks.val +
      (out.2.2.inspected.val - initial.inspected.val) * (3 + 10 * s.nodes.val.length) := by
  have hNodes : s'.nodes.val = s.nodes.val := h.nodes
  have hl := h.spent
  have hr := hs.spent
  have hc : initial.inspected.val ≤ current.inspected.val := h.count
  have hc' := hs.beforeCount
  dsimp only at hl
  rw [hNodes] at hr
  refine ⟨hs.nodes.trans hNodes, ?_⟩
  have hDiff : out.2.2.inspected.val - initial.inspected.val =
      (current.inspected.val - initial.inspected.val) + (out.2.2.inspected.val - current.inspected.val) := by omega
  rw [hDiff, Nat.add_mul]
  omega

/-- The source scanner only reads occupied definition slots. -/
def ReadProgramAt (nm : Option Nat → Sym) (names : List Name) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) : Prop :=
  ∀ i expr, defs.val[i]? = some expr → ExprAt nm (nameAt names) arena expr (P.body (nameAt names i))

theorem ReadProgramAt.of_total {nm : Option Nat → Sym} {names : List Name} {arena : store.Store}
    {defs : Slice eval.Expr} {P : Program} (h : ProgramAt nm (nameAt names) arena defs P) :
    ReadProgramAt nm names arena defs P := by
  intro i expr he
  simpa only [he] using h i

theorem ReadProgramAt.extends {nm : Option Nat → Sym} {names : List Name} {arena out : store.Store}
    {defs : Slice eval.Expr} {P : Program} (h : ReadProgramAt nm names arena defs P)
    (he : Extends arena out) : ReadProgramAt nm names out defs P :=
  fun i expr hget => (h i expr hget).extends he

theorem scan_reachable_loop_bounded_spec {nm : Option Nat → Sym} {names : List Name} {P : Program}
    {root : Key names.length} {defs : Slice eval.Expr} {fuel index : Usize} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    (hNm : Function.Injective nm) (hNames : names.Nodup) (hSize : defs.val.length = names.length)
    (hP : ReadProgramAt nm names s defs P)
    (hFuel : reader.inspected.val ≤ fuel.val) (hRoom : Room s (remaining s fuel reader))
    (hWalk : WalkAt nm P names root s reader terms ground index.val) :
    productive_source.scan_reachable_loop s defs reader fuel index ⦃
      WalkReport nm names P root fuel s reader ⦄ := by
  unfold productive_source.scan_reachable_loop
  apply loop.spec_decr_nat (fun state : store.Store × productive_source.Reader × Usize =>
    names.length - state.2.2.val) (WalkInv nm names P root fuel s reader)
  · rintro ⟨arena, current, i⟩ hInv
    unfold productive_source.scan_reachable_loop.body
    dsimp only
    obtain ⟨terms', ground', hCurrent⟩ := hInv.walk
    split
    · have hib : i.val < current.keys.val.length := by scalar_tac
      step with Vec.index_usize_spec current.keys i hib as ⟨key, hKey⟩
      have hk : key.val < names.length := hCurrent.readerAt.keys.bounded _ (hKey.symm ▸ List.getElem_mem hib)
      have hk' : key.val < defs.val.length := hSize.symm ▸ hk
      step with Slice.index_usize_spec defs key hk' as ⟨expr, hExpr⟩
      have hExt : Extends s arena := ⟨[], by simpa using hInv.nodes⟩
      have hExprAt := (hP.extends hExt) key.val expr
        (by rw [List.getElem?_eq_getElem hk', ← hExpr])
      step with scan_spec hNm hNames hk hExprAt hCurrent.readerAt hInv.fuelBound hInv.room
        as ⟨status, newArena, after, hScan⟩
      obtain ⟨nodes, spent⟩ := hInv.afterScan hScan
      have count := hInv.count.trans hScan.beforeCount
      have room := hScan.room hInv.room
      obtain ⟨terms'', ground'', hReader, hOutcome⟩ := hScan.model
      cases status with
      | Unsupported =>
        exact (WP.spec_ok _).2 ⟨nodes, spent, room, count, hScan.fuelBound, ⟨terms'', ground'', hReader, trivial⟩⟩
      | WorkLimit =>
        exact (WP.spec_ok _).2 ⟨nodes, spent, room, count, hScan.fuelBound, ⟨terms'', ground'', hReader, hOutcome⟩⟩
      | Ready =>
        obtain ⟨row, hRow, keys, edges, seeds⟩ := hOutcome
        have hSource : bodyAt P names (keyOf root key) = some row := by
          unfold bodyAt
          rw [← nameAt_get, keyOf_val hk]
          exact hRow
        have hNext : WalkAt nm P names root newArena after terms'' ground'' (i.val + 1) :=
          hCurrent.next hib row (hKey ▸ hSource) hReader keys (hKey ▸ edges) (hKey ▸ seeds)
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨j, hj⟩
        have hj' : j.val = i.val + 1 := by scalar_tac
        refine ⟨⟨nodes, spent, room, count, hScan.fuelBound, ⟨terms'', ground'', hj'.symm ▸ hNext⟩⟩, ?_⟩
        have hlen : current.keys.val.length ≤ names.length := hCurrent.readerAt.keys.length_le
        omega
    · have he : i.val = current.keys.val.length := by
        have := hCurrent.cursorBound
        scalar_tac
      rw [WP.spec_ok]
      exact ⟨hInv.nodes, hInv.spent, hInv.room, hInv.count, hInv.fuelBound,
        ⟨terms', ground', hCurrent.readerAt, he ▸ hCurrent⟩⟩
  · exact ⟨rfl, by simp, hRoom, le_rfl, hFuel, ⟨terms, ground, hWalk⟩⟩

theorem scan_reachable_loop_spec {nm : Option Nat → Sym} {names : List Name} {P : Program}
    {root : Key names.length} {defs : Slice eval.Expr} {fuel index : Usize} {s : store.Store}
    {reader : productive_source.Reader} {terms : List GTerm} {ground : List GroundPair}
    (hNm : Function.Injective nm) (hNames : names.Nodup) (hSize : defs.val.length = names.length)
    (hP : ProgramAt nm (nameAt names) s defs P)
    (hFuel : reader.inspected.val ≤ fuel.val) (hRoom : Room s (remaining s fuel reader))
    (hWalk : WalkAt nm P names root s reader terms ground index.val) :
    productive_source.scan_reachable_loop s defs reader fuel index ⦃
      WalkReport nm names P root fuel s reader ⦄ :=
  scan_reachable_loop_bounded_spec hNm hNames hSize (.of_total hP) hFuel hRoom hWalk

private def nativeConsumers {size : Nat} (root : Key size) (edges : List Fact) (key : Key size) :
    Finset (Key size) :=
  (edges.filterMap fun edge =>
    if keyOf root edge.1 = key then some (keyOf root edge.2) else none).toFinset

def retainedGraph (P : Program) (names : List Name) (root : Key names.length)
    (reader : productive_source.Reader) : Graph names.length :=
  let active := (reader.keys.val.map (keyOf root)).toFinset
  let bodies := Vector.ofFn fun key => if key ∈ active then bodyAt P names key else none
  let consumers := Vector.ofFn (nativeConsumers root reader.reverse_edges.val)
  ⟨root, active, bodies, consumers⟩

private theorem retained_active (P : Program) (names : List Name) (root : Key names.length)
    (reader : productive_source.Reader) (key : Key names.length) :
    key ∈ (retainedGraph P names root reader).active ↔ key ∈ reader.keys.val.map (keyOf root) :=
  List.mem_toFinset

private theorem retained_body (P : Program) (names : List Name) (root : Key names.length)
    (reader : productive_source.Reader) {key : Key names.length}
    (ha : key ∈ (retainedGraph P names root reader).active) :
    (retainedGraph P names root reader).bodies[key] = bodyAt P names key := by
  change (Vector.ofFn
      (fun k => if k ∈ (retainedGraph P names root reader).active then bodyAt P names k else none))[key.val] = _
  rw [Vector.getElem_ofFn]
  exact ite_eq_left ha

private theorem retained_consumers (P : Program) (names : List Name) (root : Key names.length)
    (reader : productive_source.Reader) (key user : Key names.length) :
    user ∈ (retainedGraph P names root reader).consumers[key] ↔
      EdgePresent root reader.reverse_edges.val key user := by
  have hRow : (retainedGraph P names root reader).consumers[key] =
      nativeConsumers root reader.reverse_edges.val key :=
    Vector.getElem_ofFn (f := nativeConsumers root reader.reverse_edges.val) key.isLt
  rw [hRow, nativeConsumers, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨edge, he, hSelected⟩
    split at hSelected
    · rename_i hk
      exact ⟨edge, he, hk, Option.some.inj hSelected⟩
    · contradiction
  · rintro ⟨edge, he, hk, hu⟩
    exact ⟨edge, he, by simp [hk, hu]⟩

theorem WalkAt.graphAt {nm : Option Nat → Sym} {P : Program} {names : List Name}
    {root : Key names.length} {s : store.Store} {reader : productive_source.Reader} {terms : List GTerm}
    {ground : List GroundPair} (hNames : names.Nodup)
    (h : WalkAt nm P names root s reader terms ground reader.keys.val.length) :
    GraphAt P names (retainedGraph P names root reader) := by
  refine ⟨hNames, (retained_active ..).mpr h.rootDemanded, ?_, ?_, ?_⟩
  · intro owner ho
    have hh := h.bodies owner (by simpa only [processed, List.take_length] using (retained_active ..).mp ho)
    obtain ⟨row, eq⟩ := Option.isSome_iff_exists.mp hh
    exact ⟨row, (retained_body P names root reader ho).trans eq, eq⟩
  · intro owner ho key hk
    have hr := (retained_body P names root reader ho)
    rw [hr] at hk
    have hEdge := (h.edges key owner).mpr
      ⟨by simpa only [processed, List.take_length] using (retained_active ..).mp ho, hk⟩
    obtain ⟨edge, he, hKey, _⟩ := hEdge
    exact (retained_active ..).mpr (List.mem_map.mpr ⟨edge.1, h.discovered edge he, hKey⟩)
  · intro key owner
    rw [retained_consumers, h.edges, retained_active, processed, List.take_length]
    by_cases active : owner ∈ reader.keys.val.map (keyOf root)
    · have hb := retained_body P names root reader ((retained_active ..).mpr active)
      rw [hb]
    · simp [active]

theorem WalkAt.reachable_exact {nm : Option Nat → Sym} {P : Program} {names : List Name}
    {root : Key names.length} {s : store.Store} {reader : productive_source.Reader} {terms : List GTerm}
    {ground : List GroundPair} (hNames : names.Nodup)
    (h : WalkAt nm P names root s reader terms ground reader.keys.val.length)
    (key : Key names.length) :
    key ∈ (retainedGraph P names root reader).active ↔
      Relation.ReflTransGen (Edge (callEdges P names)) root key := by
  constructor
  · exact fun hk => h.reachable key ((retained_active ..).mp hk)
  · intro hk
    have hGraph := h.graphAt hNames
    induction hk with
    | refl => exact hGraph.root
    | @tail parent child _ step ih =>
      obtain ⟨row, hr, hs⟩ := hGraph.rows parent ih
      apply hGraph.closed parent ih child
      rw [hr, ← hs]
      exact List.mem_toFinset.mp step

theorem WalkAt.encoding {nm : Option Nat → Sym} {P : Program} {names : List Name}
    {root : Key names.length} {s : store.Store} {reader : productive_source.Reader} {terms : List GTerm}
    {ground : List GroundPair}
    (h : WalkAt nm P names root s reader terms ground reader.keys.val.length) :
    ProductiveDemand.Encodes (retainedGraph P names root reader) names.length (keyOf root)
      (decodedPair ground) reader.reverse_edges.val reader.seeds.val := by
  refine ⟨keyOf_injective root, ?_, ?_⟩
  · rintro ⟨user, pair⟩
    have hRep := h.seeds user pair
    have hLocal : (user, pair) ∈ (retainedGraph P names root reader).seeds ↔
        SeedPresent root (seedRows reader ground) user pair := by
      rw [Graph.mem_seeds, hRep, retained_active, processed, List.take_length]
      by_cases active : user ∈ reader.keys.val.map (keyOf root)
      · rw [Graph.localSeeds, retained_body P names root reader ((retained_active ..).mpr active)]
      · simp [active]
    rw [hLocal]
    constructor
    · rintro ⟨seed, hs, hk, hp⟩
      obtain ⟨tag, ht, he⟩ := List.mem_map.mp hs
      rw [← he] at hk hp
      exact ⟨tag, ht, Prod.ext hk hp⟩
    · rintro ⟨tag, ht, he⟩
      exact ⟨(tag.1, decodedPair ground tag.2), List.mem_map.mpr ⟨tag, ht, rfl⟩,
        congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro key hk user
    rw [retained_consumers]
    constructor
    · rintro ⟨edge, he, hKey, hUser⟩
      have heq := keyOf_injective root edge.1 key (h.readerAt.edgesBound edge he).1 hk hKey
      exact ⟨edge.2, heq ▸ he, hUser⟩
    · rintro ⟨native, he, hUser⟩
      exact ⟨(key, native), he, rfl, hUser⟩

private theorem initial_walk {nm : Option Nat → Sym} {P : Program} {names : List Name}
    {s : store.Store} {reader : productive_source.Reader} {root : Usize} (hroot : root.val < names.length)
    (hi : Inv s) (hm : GroundMemo nm s) (hKeys : IndexAt names.length reader.seen.val reader.keys.val)
    (hKey : reader.keys.val = [root]) (hEdges : reader.reverse_edges.val = [])
    (hSeeds : reader.seeds.val = []) (hPairs : reader.pairs.val = []) (hTerms : reader.vertices.val = []) :
    WalkAt nm P names (⟨root.val, hroot⟩ : Key names.length) s reader [] [] 0 := by
  refine ⟨⟨hi, hm, hTerms.symm ▸ VerticesAt.empty, hPairs.symm ▸ FactsAt.nil, hKeys,
      by simp [hEdges], by simp [hSeeds], by simp [hEdges], by simp [hSeeds], by simp [hPairs]⟩,
    Nat.zero_le _, ?_, ?_, by simp [processed], by simp [hEdges], by simp [EdgePresent, processed, hEdges],
    by simp [SeedPresent, processed, seedRows, hSeeds]⟩
  · simp [hKey, keyOf, hroot]
  · intro key hk
    simp [hKey, keyOf, hroot] at hk
    subst key
    exact .refl

def prepareBudget (s : store.Store) (limits : productive_source.Limits) : Nat :=
  1 + limits.body_nodes.val * (3 + 10 * s.nodes.val.length)

structure PreparedAt (nm : Option Nat → Sym) (P : Program) (names : List Name) (q : Rel)
    (initial : store.Store) (limits : productive_source.Limits) (out : productive_source.Prepare) : Prop where
  outcome : match out with
    | .Ready captured => ∃ description : Description names,
        CapturedAt nm P names q description captured ∧
        captured.inspected.val ≤ limits.body_nodes.val ∧
        ProductiveDemand.Capacity names.length captured.pairs.val.length
          limits.definitions.val limits.pairs.val ∧
        captured.table.fact_at.val = 0 ∧ captured.table.consumer_at.val = 0 ∧
        captured.arena.nodes.val = initial.nodes.val ∧
        captured.arena.ticks.val ≤ initial.ticks.val + prepareBudget initial limits ∧
        Room captured.arena 1 ∧
        (∀ key, key ∈ captured.keys.val.map description.keys ↔
          Relation.ReflTransGen (Edge (callEdges P names)) description.graph.root key)
    | .Unsupported arena | .WorkLimit arena =>
        Inv arena ∧ arena.nodes.val = initial.nodes.val ∧
          arena.ticks.val ≤ initial.ticks.val + prepareBudget initial limits
    | .CapacityLimit arena =>
        Inv arena ∧ arena.nodes.val = initial.nodes.val ∧
          arena.ticks.val ≤ initial.ticks.val + prepareBudget initial limits ∧
          ∃ pairs, ¬ ProductiveDemand.Capacity names.length pairs limits.definitions.val limits.pairs.val

theorem prepare_bounded_spec {nm : Option Nat → Sym} {names : List Name} {P : Program} {q : Rel}
    (arena : store.Store) (defs : Slice eval.Expr) (query : eval.Expr) (limits : productive_source.Limits)
    (hNm : Function.Injective nm) (hNames : names.Nodup) (hSize : defs.val.length = names.length)
    (hI : Inv arena) (hP : ReadProgramAt nm names arena defs P)
    (hQuery : ExprAt nm (nameAt names) arena query q) (hr : Room arena (prepareBudget arena limits + 1)) :
    productive_source.prepare arena defs query limits ⦃ PreparedAt nm P names q arena limits ⦄ := by
  cases hQuery
  all_goals dsimp only [productive_source.prepare]
  all_goals try solve
    | rw [WP.spec_ok]
      exact ⟨hI, rfl, Nat.le_add_right ..⟩
  case call raw =>
    split
    · rw [WP.spec_ok]
      exact ⟨hI, rfl, Nat.le_add_right ..⟩
    · have hRoot : raw.val < names.length := by scalar_tac
      let root : Key names.length := ⟨raw.val, hRoot⟩
      split
      · rename_i large
        have hTooLarge : limits.definitions.val < names.length := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨hI, rfl, Nat.le_add_right .., 0, fun hc => (Nat.not_lt_of_ge hc.1) hTooLarge⟩
      · step with FiniteClosure.empty_membership_spec defs.len as ⟨seen, hSeen⟩
        let empty : productive_source.Reader := ⟨Vec.new Usize, seen, Vec.new Fact, Vec.new Fact,
          Vec.new store.TermId, Vec.new Fact, 0#usize⟩
        have hIndex : IndexAt names.length empty.seen.val empty.keys.val := by
          apply initial_index
          simpa [empty, Slice.len, hSize] using hSeen
        step with demand_spec names.length empty raw hIndex hRoot as ⟨reader, hIndex', hAdds, hState⟩
        have hOnlyRoot : reader.keys.val = [raw] := by
          have hm : ∀ key, key ∈ reader.keys.val ↔ key = raw := by
            intro key
            simpa [empty] using hAdds.exact_keys key
          have hEq : reader.keys.val.toFinset = ({raw} : Finset Usize) := by ext key; simp [hm]
          have hCard := List.toFinset_card_of_nodup hIndex'.unique
          rw [hEq, Finset.card_singleton] at hCard
          obtain ⟨first, hFirst⟩ := List.length_eq_one_iff.mp hCard.symm
          have he := (hm first).mp (by simp [hFirst])
          simpa [he] using hFirst
        have hData : reader.reverse_edges.val = [] ∧ reader.seeds.val = [] ∧ reader.pairs.val = [] ∧
            reader.vertices.val = [] ∧ reader.inspected = 0#usize := by
          exact ⟨by simpa [empty] using congrArg (fun r : productive_source.Reader => r.reverse_edges.val) hState,
            by simpa [empty] using congrArg (fun r : productive_source.Reader => r.seeds.val) hState,
            by simpa [empty] using congrArg (fun r : productive_source.Reader => r.pairs.val) hState,
            by simpa [empty] using congrArg (fun r : productive_source.Reader => r.vertices.val) hState,
            by simpa [empty] using congrArg productive_source.Reader.inspected hState⟩
        obtain ⟨hEdges, hSeeds, hPairs, hVertices, hCount⟩ := hData
        step with clear_spec arena .A hI (hr.mono (by omega)) as ⟨store, hNodes, hTick, hStore, hClear, _⟩
        have hWalk : WalkAt nm P names root store reader [] [] 0 :=
          initial_walk hRoot hStore (groundMemo_empty hClear) hIndex' hOnlyRoot hEdges hSeeds hPairs hVertices
        have hr' : Room store (remaining store limits.body_nodes reader) := by
          unfold Room at *
          rw [remaining, hNodes, hTick, hCount]
          simp [prepareBudget] at hr ⊢
          omega
        unfold productive_source.scan_reachable
        step with scan_reachable_loop_bounded_spec (root := root) (index := 0#usize) hNm hNames hSize (hP.extends ⟨[], by simpa using hNodes⟩)
          (by simp [hCount]) hr' hWalk as ⟨status, finalStore, after, hScan⟩
        have hSpent : finalStore.ticks.val ≤ arena.ticks.val + prepareBudget arena limits := by
          have hMono := Nat.mul_le_mul_right (3 + 10 * arena.nodes.val.length)
            ((Nat.sub_le after.inspected.val reader.inspected.val).trans hScan.fuelBound)
          have ht := hScan.spent
          dsimp only at ht
          rw [hNodes] at ht
          unfold prepareBudget
          omega
        obtain ⟨terms, ground, hReader, result⟩ := hScan.outcome
        cases status with
        | Unsupported =>
          apply (WP.spec_ok _).2
          exact ⟨hReader.inv, hScan.nodes.trans hNodes, hSpent⟩
        | WorkLimit =>
          apply (WP.spec_ok _).2
          exact ⟨hReader.inv, hScan.nodes.trans hNodes, hSpent⟩
        | Ready =>
          step with ProductiveDemand.start_spec defs.len after.pairs.len limits.definitions limits.pairs
            after.reverse_edges.deref after.seeds.deref as ⟨start, hStart⟩
          cases start with
          | InvalidKey =>
            exact (hStart.2 ⟨by simpa [Slice.len, hSize, Vec.deref] using hReader.edgesBound,
              by simpa [Slice.len, hSize, Vec.len, Vec.deref] using hReader.seedsBound⟩).elim
          | CapacityLimit =>
            apply (WP.spec_ok _).2
            exact ⟨hReader.inv, hScan.nodes.trans hNodes, hSpent,
              after.pairs.val.length, by simpa [ProductiveDemand.StartAt, Slice.len, hSize, Vec.len] using hStart⟩
          | Ready table =>
            obtain ⟨hCap, hTable, hFactAt, hConsumerAt⟩ := hStart
            let description : Description names := ⟨retainedGraph P names root after, names.length,
              after.reverse_edges.val, after.seeds.val, keyOf root, terms, ground⟩
            have hSelf : keyOf root raw = root := by simp [keyOf, hRoot, root]
            apply (WP.spec_ok _).2
            refine ⟨description, ⟨result.graphAt hNames, hReader.inv, hReader.vertices, hReader.dictionary,
              by simpa [description, Slice.len, hSize, Vec.len, Vec.deref] using hTable, result.encoding,
              hRoot, ?_, ?_⟩, hScan.fuelBound, by simpa [Slice.len, hSize, Vec.len] using hCap,
              hFactAt, hConsumerAt, hScan.nodes.trans hNodes, hSpent, ?_, ?_⟩
            · exact show keyOf root raw ∈ (retainedGraph P names root after).active from by
                rw [hSelf, retained_active]
                exact result.rootDemanded
            · simpa only [description, hSelf] using congrArg (fun n => (.call n : Rel)) (nameAt_get names root)
            · exact show Room finalStore 1 from by
                unfold Room at hr ⊢
                omega
            · intro key
              exact (retained_active P names root after key).symm.trans (result.reachable_exact hNames key)

theorem prepare_spec {nm : Option Nat → Sym} {names : List Name} {P : Program} {q : Rel}
    (arena : store.Store) (defs : Slice eval.Expr) (query : eval.Expr) (limits : productive_source.Limits)
    (hNm : Function.Injective nm) (hNames : names.Nodup) (hSize : defs.val.length = names.length)
    (hI : Inv arena) (hP : ProgramAt nm (nameAt names) arena defs P)
    (hQuery : ExprAt nm (nameAt names) arena query q) (hr : Room arena (prepareBudget arena limits + 1)) :
    productive_source.prepare arena defs query limits ⦃ PreparedAt nm P names q arena limits ⦄ :=
  prepare_bounded_spec arena defs query limits hNm hNames hSize hI (.of_total hP) hQuery hr

end RwLogVerified.ProductiveSource
