import RwLog.Optimized.DemandScc
import RwLog.Optimized.FiniteJoinPlan
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive finite demand groups

A captured body contains ground seed pairs and calls to actual definition
keys. The reverse graph sends newly published pairs to their callers.
-/

namespace RwLog.Optimized.DemandUnion

open scoped BigOperators

open DemandScc (Key)
open FiniteJoinPlan (GroundPair GroundRows readRows readRows_denote rowPairs)

structure Row (size : Nat) where
  seeds : GroundRows
  calls : List (Key size)

/-- Keep the source order of union leaves and retain duplicate calls in the
captured bodies. The reverse graph deduplicates subscriptions. -/
def read (names : List Name) : Rel → Option (Row names.length)
  | .zero => some ⟨[], []⟩
  | .span sp => do
    let ground ← readRows (.span sp)
    pure ⟨ground, []⟩
  | .call name => do
    let key ← names.finIdxOf? name
    pure ⟨[], [key]⟩
  | .or left right => do
    let a ← read names left
    let b ← read names right
    pure ⟨a.seeds ++ b.seeds, a.calls ++ b.calls⟩
  | _ => none

theorem read_denote {names : List Name} {query : Rel} {row : Row names.length}
    (h : read names query = some row) (M : Interp) (env : Name → PRel) (pair : GroundPair) :
    pair ∈ denoteAt M env query ↔
      pair ∈ row.seeds ∨ ∃ key ∈ row.calls, pair ∈ env (names.get key) := by
  induction query generalizing row with
  | zero =>
    obtain rfl : (⟨[], []⟩ : Row names.length) = row := Option.some.inj h
    simp [denoteAt]
  | span sp =>
    cases found : readRows (.span sp) with
    | none => simp [read, found] at h
    | some seeds =>
      have hr : (⟨seeds, []⟩ : Row names.length) = row := by simpa [read, found] using h
      subst row
      rw [readRows_denote found]
      simp [rowPairs]
  | call name =>
    cases found : names.finIdxOf? name with
    | none => simp [read, found] at h
    | some key =>
      have hr : (⟨[], [key]⟩ : Row names.length) = row := by simpa [read, found] using h
      subst row
      have named := (List.finIdxOf?_eq_some_iff.mp found).1
      subst name
      simp [denoteAt]
  | or left right ihLeft ihRight =>
    cases hleft : read names left with
    | none => simp [read, hleft] at h
    | some a =>
      cases hright : read names right with
      | none => simp [read, hleft, hright] at h
      | some b =>
        have hr : (⟨a.seeds ++ b.seeds, a.calls ++ b.calls⟩ : Row names.length) = row := by
          simpa [read, hleft, hright] using h
        subst row
        simp only [denoteAt, Set.mem_union, ihLeft hleft, ihRight hright, List.mem_append]
        grind
  | seq _ _ _ _ | and _ _ _ _ | conv _ _ => contradiction

def bodyAt (P : Program) (names : List Name) (key : Key names.length) : Option (Row names.length) :=
  read names (P.body (names.get key))

def callsOf {n : Nat} (row : Option (Row n)) : List (Key n) :=
  (row.map Row.calls).getD []

def callEdges (P : Program) (names : List Name) : DemandScc.Edges names.length :=
  fun key => (callsOf (bodyAt P names key)).toFinset

private def subscribe {n : Nat} (caller : Key n) :
    List (Key n) → Vector (Finset (Key n)) n → Vector (Finset (Key n)) n
  | [], incoming => incoming
  | key :: more, incoming => subscribe caller more (incoming.set key (insert caller incoming[key]))

private theorem subscribe_exact {n : Nat} (caller : Key n) (calls : List (Key n))
    (incoming : Vector (Finset (Key n)) n) (key user : Key n) :
    user ∈ (subscribe caller calls incoming)[key] ↔
      user ∈ incoming[key] ∨ (user = caller ∧ key ∈ calls) := by
  induction calls generalizing incoming with
  | nil => simp [subscribe]
  | cons current more ih =>
    rw [subscribe, ih]
    by_cases h : key = current
    · subst current
      simp [List.mem_cons]
      tauto
    · have hv : current.val ≠ key.val := fun he => h (Fin.ext he.symm)
      simp [hv, h]

private def buildConsumers {n : Nat} (bodies : Vector (Option (Row n)) n) :
    List (Key n) → Vector (Finset (Key n)) n → Vector (Finset (Key n)) n
  | [], incoming => incoming
  | caller :: more, incoming =>
    buildConsumers bodies more (subscribe caller (callsOf bodies[caller]) incoming)

private theorem buildConsumers_exact {n : Nat} (bodies : Vector (Option (Row n)) n)
    (callers : List (Key n)) (incoming : Vector (Finset (Key n)) n) (key user : Key n) :
    user ∈ (buildConsumers bodies callers incoming)[key] ↔
      user ∈ incoming[key] ∨ (user ∈ callers ∧ key ∈ callsOf bodies[user]) := by
  induction callers generalizing incoming with
  | nil => simp [buildConsumers]
  | cons caller more ih =>
    rw [buildConsumers, ih, subscribe_exact]
    by_cases h : user = caller
    · subst caller
      simp [or_assoc]
      tauto
    · simp [h]

structure Graph (size : Nat) where
  root : Key size
  active : Finset (Key size)
  bodies : Vector (Option (Row size)) size
  consumers : Vector (Finset (Key size)) size

/-- Definition slots keep their original keys. Calls discover the requested
group, and captured rows outside it are absent. -/
def capture (P : Program) (names : List Name) (root : Key names.length) : Graph names.length :=
  let active := DemandScc.reachable (callEdges P names) root
  let bodies := Vector.ofFn (fun key => if key ∈ active then bodyAt P names key else none)
  let consumers := buildConsumers bodies (List.finRange names.length) (Vector.replicate names.length ∅)
  ⟨root, active, bodies, consumers⟩

theorem capture_active (P : Program) (names : List Name) (root key : Key names.length) :
    key ∈ (capture P names root).active ↔
      Relation.ReflTransGen (DemandScc.Edge (callEdges P names)) root key :=
  DemandScc.reachable_exact _ _ _

private theorem capture_body {P : Program} {names : List Name} {root key : Key names.length}
    (inside : key ∈ (capture P names root).active) :
    (capture P names root).bodies[key] = bodyAt P names key := by
  change (Vector.ofFn (fun i : Key names.length =>
    if i ∈ (capture P names root).active then bodyAt P names i else none))[key.val] = _
  rw [Vector.getElem_ofFn]
  exact ite_eq_left inside

private theorem capture_outside {P : Program} {names : List Name} {root key : Key names.length}
    (outside : key ∉ (capture P names root).active) :
    (capture P names root).bodies[key] = none := by
  change (Vector.ofFn (fun i : Key names.length =>
    if i ∈ (capture P names root).active then bodyAt P names i else none))[key.val] = _
  rw [Vector.getElem_ofFn]
  exact ite_eq_right outside

theorem capture_consumers (P : Program) (names : List Name) (root key user : Key names.length) :
    user ∈ (capture P names root).consumers[key] ↔ key ∈ callsOf (capture P names root).bodies[user] := by
  simpa [capture, Vector.getElem_replicate] using
    buildConsumers_exact (capture P names root).bodies (List.finRange names.length)
      (Vector.replicate names.length ∅) key user

/-- The retained data agrees with every demanded body and every reverse edge. -/
structure GraphAt (P : Program) (names : List Name) (g : Graph names.length) : Prop where
  distinct : names.Nodup
  root : g.root ∈ g.active
  rows : ∀ key ∈ g.active, ∃ row, g.bodies[key] = some row ∧ bodyAt P names key = some row
  closed : ∀ key ∈ g.active, ∀ dep ∈ callsOf g.bodies[key], dep ∈ g.active
  edges : ∀ key user, user ∈ g.consumers[key] ↔ user ∈ g.active ∧ key ∈ callsOf g.bodies[user]

theorem capture_checked {P : Program} {names : List Name} {root : Key names.length}
    (distinct : names.Nodup)
    (checked : ∀ key ∈ (capture P names root).active, ((capture P names root).bodies[key]).isSome) :
    GraphAt P names (capture P names root) := by
  let g := capture P names root
  refine ⟨distinct, (capture_active _ _ _ _).mpr .refl, ?_, ?_, ?_⟩
  · intro key hk
    cases found : g.bodies[key] with
    | none =>
      have hs := checked key hk
      change (g.bodies[key]).isSome at hs
      simp [found] at hs
    | some row =>
      exact ⟨row, rfl, (capture_body hk).symm.trans found⟩
  · intro key hk dep hd
    apply (capture_active P names root dep).mpr
    apply ((capture_active P names root key).mp hk).tail
    change dep ∈ (callsOf (bodyAt P names key)).toFinset
    exact List.mem_toFinset.mpr (capture_body hk ▸ hd)
  · intro key user
    rw [capture_consumers]
    by_cases inside : user ∈ g.active
    · simp [g, inside]
    · have he : (capture P names root).bodies[user] = none := capture_outside inside
      simp [g, inside, he, callsOf]

abbrev Fact (size : Nat) := Key size × GroundPair

def Graph.localSeeds {size : Nat} (g : Graph size) (key : Key size) : GroundRows :=
  (g.bodies[key].map Row.seeds).getD []

def Graph.seeds {size : Nat} (g : Graph size) : Finset (Fact size) :=
  g.active.biUnion fun key => (g.localSeeds key).toFinset.image fun pair => (key, pair)

def Graph.send {size : Nat} (g : Graph size) (fact : Fact size) : Finset (Fact size) :=
  g.consumers[fact.1].image fun key => (key, fact.2)

theorem Graph.mem_seeds {size : Nat} (g : Graph size) (key : Key size) (pair : GroundPair) :
    (key, pair) ∈ g.seeds ↔ key ∈ g.active ∧ pair ∈ g.localSeeds key := by
  simp [Graph.seeds]

theorem Graph.mem_send {size : Nat} (g : Graph size) (before after : Fact size) :
    after ∈ g.send before ↔ after.1 ∈ g.consumers[before.1] ∧ after.2 = before.2 := by
  obtain ⟨key, pair⟩ := after
  simp [Graph.send, eq_comm]

def Graph.transfer {size : Nat} (g : Graph size) : SemiNaive (Fact size) :=
  SemiNaive.unary g.send

abbrev Graph.Reaches {size : Nat} (g : Graph size) : Fact size → Prop :=
  SemiNaive.Reach g.send g.seeds

def Graph.pairs {size : Nat} (g : Graph size) : Finset GroundPair :=
  g.seeds.image Prod.snd

def Graph.carrier {size : Nat} (g : Graph size) : Finset (Fact size) :=
  g.active ×ˢ g.pairs

def Graph.slots {size : Nat} (g : Graph size) : Nat :=
  g.active.card * g.pairs.card

theorem Graph.card_carrier {size : Nat} (g : Graph size) : g.carrier.card = g.slots := by
  simp [Graph.carrier, Graph.slots]

theorem GraphAt.carrier_closed {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) : Table.Closed g.transfer g.seeds g.carrier := by
  constructor
  · intro fact hf
    have hmem := (g.mem_seeds fact.1 fact.2).mp hf
    exact Finset.mem_product.mpr ⟨hmem.1, Finset.mem_image_of_mem Prod.snd hf⟩
  · intro after hAfter
    obtain ⟨before, hbefore, hstep⟩ := Finset.mem_biUnion.mp hAfter
    obtain ⟨hUser, hSame⟩ := (g.mem_send before after).mp hstep
    have hActive := ((h.edges _ _).mp hUser).1
    exact Finset.mem_product.mpr ⟨hActive, hSame.symm ▸ (Finset.mem_product.mp hbefore).2⟩

private theorem GraphAt.denote_body {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) {key : Key names.length} (inside : key ∈ g.active)
    (M : Interp) (env : Name → PRel) (pair : GroundPair) :
    pair ∈ denoteAt M env (P.body (names.get key)) ↔
      pair ∈ g.localSeeds key ∨ ∃ dep ∈ callsOf g.bodies[key], pair ∈ env (names.get dep) := by
  obtain ⟨row, hb, hr⟩ := h.rows key inside
  simpa [Graph.localSeeds, callsOf, hb] using read_denote hr M env pair

private theorem GraphAt.reached_denotes {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) (M : Interp) {fact : Fact names.length} (reached : g.Reaches fact) :
    fact.2 ∈ P.meaningAt M (names.get fact.1) := by
  induction reached with
  | @seed fact hp =>
    have hs := (g.mem_seeds fact.1 fact.2).mp hp
    rw [P.meaningAt_eq]
    exact (h.denote_body hs.1 M _ _).mpr (Or.inl hs.2)
  | @step before after _ edge ih =>
    obtain ⟨hconsumer, hpair⟩ := (g.mem_send before after).mp edge
    obtain ⟨hactive, hcall⟩ := (h.edges before.1 after.1).mp hconsumer
    rw [P.meaningAt_eq]
    exact (h.denote_body hactive M _ _).mpr (Or.inr ⟨before.1, hcall, hpair.symm ▸ ih⟩)

private def candidate (names : List Name) (g : Graph names.length) (name : Name) : PRel :=
  {pair | ∀ key ∈ g.active, names.get key = name → g.Reaches (key, pair)}

private theorem candidate_at {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) {key : Key names.length} (inside : key ∈ g.active) (pair : GroundPair) :
    pair ∈ candidate names g (names.get key) ↔ g.Reaches (key, pair) := by
  constructor
  · intro hPair
    exact hPair key inside rfl
  · intro path other _ hName
    have same : other = key := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj h.distinct).mp hName
    subst other
    exact path

private theorem candidate_closed {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) (M : Interp) : P.stepAt M (candidate names g) ≤ candidate names g := by
  intro name pair hp key hk he
  subst name
  change pair ∈ denoteAt M (candidate names g) (P.body (names.get key)) at hp
  rcases (h.denote_body hk M _ pair).mp hp with hSeed | ⟨dep, hCall, hPair⟩
  · exact .seed ((g.mem_seeds key pair).mpr ⟨hk, hSeed⟩)
  · have hd := h.closed key hk dep hCall
    have path := (candidate_at h hd pair).mp hPair
    have hUse := (h.edges dep key).mpr ⟨hk, hCall⟩
    exact .step path ((g.mem_send (dep, pair) (key, pair)).mpr ⟨hUse, rfl⟩)

/-- For each reached definition, the finite tagged closure is exactly its
source relation under the program's current sort semantics. -/
theorem GraphAt.source_exact {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) {key : Key names.length} (inside : key ∈ g.active) :
    P.pairs (.call (names.get key)) = {pair | g.Reaches (key, pair)} := by
  ext pair
  change (pair ∈ P.meaningAt P.sorts.interp (names.get key)) ↔ g.Reaches (key, pair)
  have least : P.meaningAt P.sorts.interp ≤ candidate names g :=
    OrderHom.lfp_le _ (candidate_closed h P.sorts.interp)
  exact ⟨fun hs => (candidate_at h inside pair).mp (least _ hs), h.reached_denotes P.sorts.interp⟩

theorem GraphAt.table_exact {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) {table : Table (Fact names.length)}
    (inv : Table.Invariant g.transfer g.seeds table) (done : table.pending = ∅)
    {key : Key names.length} (inside : key ∈ g.active) :
    P.pairs (.call (names.get key)) = {pair | (key, pair) ∈ table.known} := by
  rw [h.source_exact inside]
  have hclosed := inv.closed_of_done done
  have hsame : table.known = (Table.saturate g.transfer g.seeds g.carrier).known := by
    apply Finset.Subset.antisymm
    · exact inv.least ((Table.saturate_least h.carrier_closed).1)
    · exact (Table.saturate_least h.carrier_closed).2 hclosed
  ext pair
  change g.Reaches (key, pair) ↔ (key, pair) ∈ table.known
  rw [hsame]
  exact (SemiNaive.unary_saturate_iff_reach h.carrier_closed (key, pair)).symm

/-- A pending fact visits each of its indexed consumers once, including a
consumer that already knows the fact. -/
def Graph.work {size : Nat} (g : Graph size) (facts : Finset (Fact size)) : Nat :=
  ∑ fact ∈ facts, g.consumers[fact.1].card

def Graph.subscriptions {size : Nat} (g : Graph size) : Nat :=
  ∑ key ∈ g.active, g.consumers[key].card

theorem Graph.work_carrier {size : Nat} (g : Graph size) :
    g.work g.carrier = g.pairs.card * g.subscriptions := by
  unfold Graph.work Graph.carrier Graph.subscriptions
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro key _
  change (∑ _pair ∈ g.pairs, g.consumers[key].card) = _
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

structure Run (size : Nat) where
  table : Table (Fact size)
  rounds : Nat
  edgeVisits : Nat

def Graph.run {size : Nat} (g : Graph size) : Nat → Table (Fact size) → Run size
  | 0, table => ⟨table, 0, 0⟩
  | fuel + 1, table =>
    if table.pending = ∅ then ⟨table, 0, 0⟩ else
      let next := g.run fuel (table.advance g.transfer)
      ⟨next.table, next.rounds + 1, g.work table.pending + next.edgeVisits⟩

theorem Graph.run_table {size : Nat} (g : Graph size) (fuel : Nat) (table : Table (Fact size)) :
    (g.run fuel table).table = table.run g.transfer fuel := by
  induction fuel generalizing table with
  | zero => rfl
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [Graph.run, Table.run, done]
    · simp [Graph.run, Table.run, done, ih]

theorem Graph.run_rounds {size : Nat} (g : Graph size) (fuel : Nat) (table : Table (Fact size)) :
    (g.run fuel table).rounds ≤ fuel := by
  induction fuel generalizing table with
  | zero => rfl
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [Graph.run, done]
    · simpa [Graph.run, done] using ih (table.advance g.transfer)

theorem Graph.run_work {size : Nat} (g : Graph size) (fuel : Nat) (table : Table (Fact size))
    (inv : Table.Invariant g.transfer g.seeds table) :
    (g.run fuel table).edgeVisits + g.work table.processed =
      g.work (g.run fuel table).table.processed := by
  induction fuel generalizing table with
  | zero => simp [Graph.run]
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [Graph.run, done]
    · have before : g.work (table.advance g.transfer).processed =
          g.work table.processed + g.work table.pending := by
        change g.work (table.processed ∪ table.pending) = _
        simp only [Graph.work, Finset.sum_union inv.disjoint]
      have after := ih _ inv.advance
      rw [before] at after
      simp only [Graph.run, ite_eq_right done]
      omega

def Graph.initial {size : Nat} (g : Graph size) : Table (Fact size) := Table.initial g.transfer g.seeds

theorem GraphAt.run_visits {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) (fuel : Nat) :
    (g.run fuel g.initial).edgeVisits ≤ g.pairs.card * g.subscriptions := by
  have hInitial : Table.Invariant g.transfer g.seeds g.initial :=
    Table.initial_invariant g.transfer g.seeds
  have hInv := hInitial.run fuel
  rw [← g.run_table fuel g.initial] at hInv
  have hwork := g.run_work fuel g.initial hInitial
  have hp : (g.run fuel g.initial).table.processed ⊆ g.carrier :=
    Finset.subset_union_left.trans (hInv.least h.carrier_closed)
  calc
    _ = g.work (g.run fuel g.initial).table.processed := by
      simpa [Graph.initial, Table.initial, Graph.work] using hwork
    _ ≤ g.work g.carrier := Finset.sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => Nat.zero_le _)
    _ = _ := g.work_carrier

theorem GraphAt.done_credit {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) (fuel : Nat) (credit : g.slots ≤ fuel) :
    (g.run fuel g.initial).table.pending = ∅ := by
  rw [g.run_table]
  apply Table.run_done_of_budget (Table.initial_invariant g.transfer g.seeds) h.carrier_closed
  simpa [g.card_carrier, Table.initial] using credit

/-- Read back the finite seeded pairs in source order before applying the
table's membership filter. -/
def Graph.reportRows {size : Nat} (g : Graph size) (table : Table (Fact size)) (key : Key size) : GroundRows :=
  ((List.finRange size).flatMap g.localSeeds).eraseDups.filter
    (fun pair => decide ((key, pair) ∈ table.known))

def Graph.report {size : Nat} (g : Graph size) (table : Table (Fact size)) (key : Key size) : List Span :=
  FiniteJoinPlan.report (g.reportRows table key)

theorem GraphAt.report_exact {P : Program} {names : List Name} {g : Graph names.length}
    (h : GraphAt P names g) {table : Table (Fact names.length)}
    (inv : Table.Invariant g.transfer g.seeds table) (done : table.pending = ∅)
    {key : Key names.length} (inside : key ∈ g.active) :
    Answer.pairs P.sorts.interp (g.report table key) = P.pairs (.call (names.get key)) := by
  rw [Graph.report, FiniteJoinPlan.report_exact, h.table_exact inv done inside]
  ext pair
  simp only [rowPairs, Set.mem_ofPred_eq, Graph.reportRows, List.mem_filter,
    List.mem_eraseDups, decide_eq_true_eq, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · exact And.right
  · intro hfact
    have hcarrier := inv.least h.carrier_closed hfact
    have hpair := (Finset.mem_product.mp hcarrier).2
    obtain ⟨seedFact, hSeed, rfl⟩ := Finset.mem_image.mp hpair
    exact ⟨⟨seedFact.1, ((g.mem_seeds seedFact.1 seedFact.2).mp hSeed).2⟩, hfact⟩

inductive Compilation (size : Nat) where
  | Unsupported
  | CapacityLimit
  | Ready (graph : Graph size)

def rootOf (names : List Name) : Rel → Option (Key names.length)
  | .call name => names.finIdxOf? name
  | _ => none

def Graph.supported {size : Nat} (g : Graph size) : Prop :=
  ∀ key ∈ g.active, (g.bodies[key]).isSome

instance {size : Nat} (g : Graph size) : Decidable g.supported :=
  inferInstanceAs (Decidable (∀ key ∈ g.active, (g.bodies[key]).isSome))

def tryCompile (P : Program) (names : List Name) (query : Rel) (definitionCap factCap : Nat) :
    Compilation names.length :=
  match rootOf names query with
  | none => .Unsupported
  | some root =>
    if names.length > definitionCap then .CapacityLimit else
      let g := capture P names root
      if names.Nodup ∧ g.supported then
        if g.slots > factCap then .CapacityLimit else .Ready g
      else .Unsupported

/-- Compilation distinguishes invalid shapes from either dense-slot
capacity failure, and retains the original queried name. -/
def CompilesAt (P : Program) (names : List Name) (query : Rel) (definitionCap factCap : Nat) :
    Compilation names.length → Prop
  | .Unsupported => ∀ root, rootOf names query = some root →
      ¬ (names.Nodup ∧ (capture P names root).supported)
  | .CapacityLimit => (∃ root, rootOf names query = some root ∧ definitionCap < names.length) ∨
      (∃ root, rootOf names query = some root ∧ names.Nodup ∧
        (capture P names root).supported ∧ factCap < (capture P names root).slots)
  | .Ready g => GraphAt P names g ∧ rootOf names query = some g.root ∧
      g = capture P names g.root ∧ names.length ≤ definitionCap ∧ g.slots ≤ factCap

theorem tryCompile_spec (P : Program) (names : List Name) (query : Rel) (definitionCap factCap : Nat) :
    CompilesAt P names query definitionCap factCap (tryCompile P names query definitionCap factCap) := by
  unfold tryCompile
  split
  · rename_i he
    simp [CompilesAt, he]
  · rename_i root he
    by_cases hcap : definitionCap < names.length
    · rw [ite_eq_left hcap]
      exact Or.inl ⟨root, he, hcap⟩
    · rw [ite_eq_right hcap]
      dsimp only
      by_cases supported : names.Nodup ∧ (capture P names root).supported
      · rw [ite_eq_left supported]
        by_cases hslots : factCap < (capture P names root).slots
        · rw [ite_eq_left hslots]
          exact Or.inr ⟨root, he, supported.1, supported.2, hslots⟩
        · rw [ite_eq_right hslots]
          exact ⟨capture_checked supported.1 supported.2, he, rfl,
            Nat.le_of_not_gt hcap, Nat.le_of_not_gt hslots⟩
      · rw [ite_eq_right supported]
        intro other found
        rw [he, Option.some.injEq] at found
        subst other
        exact supported

inductive Outcome (size : Nat) where
  | Unsupported
  | CapacityLimit
  | Pending (graph : Graph size) (state : Run size)
  | Complete (graph : Graph size) (state : Run size)

def execute {size : Nat} (g : Graph size) (fuel : Nat) : Outcome size :=
  let state := g.run fuel g.initial
  if state.table.pending = ∅ then .Complete g state else .Pending g state

def tryRun (P : Program) (names : List Name) (query : Rel) (definitionCap factCap fuel : Nat) :
    Outcome names.length :=
  match tryCompile P names query definitionCap factCap with
  | .Unsupported => .Unsupported
  | .CapacityLimit => .CapacityLimit
  | .Ready g => execute g fuel

def StartedAt (P : Program) (names : List Name) (query : Rel) (definitionCap factCap fuel : Nat)
    (g : Graph names.length) (state : Run names.length) : Prop :=
  CompilesAt P names query definitionCap factCap (.Ready g) ∧ state = g.run fuel g.initial

def OutcomeAt (P : Program) (names : List Name) (query : Rel) (definitionCap factCap fuel : Nat) :
    Outcome names.length → Prop
  | .Unsupported => CompilesAt P names query definitionCap factCap .Unsupported
  | .CapacityLimit => CompilesAt P names query definitionCap factCap .CapacityLimit
  | .Pending g state => StartedAt P names query definitionCap factCap fuel g state ∧ state.table.pending ≠ ∅
  | .Complete g state => StartedAt P names query definitionCap factCap fuel g state ∧ state.table.pending = ∅

theorem tryRun_spec (P : Program) (names : List Name) (query : Rel) (definitionCap factCap fuel : Nat) :
    OutcomeAt P names query definitionCap factCap fuel (tryRun P names query definitionCap factCap fuel) := by
  unfold tryRun
  have compiled := tryCompile_spec P names query definitionCap factCap
  split
  · rename_i hc
    simpa only [hc, OutcomeAt] using compiled
  · rename_i hc
    simpa only [hc, OutcomeAt] using compiled
  · rename_i g hc
    rw [hc] at compiled
    unfold execute
    dsimp only
    split
    · rename_i hd
      exact ⟨⟨compiled, rfl⟩, hd⟩
    · rename_i hd
      exact ⟨⟨compiled, rfl⟩, hd⟩

theorem StartedAt.graph {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) : GraphAt P names g :=
  h.1.1

theorem StartedAt.invariant {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) :
    Table.Invariant g.transfer g.seeds state.table := by
  rw [h.2, g.run_table]
  exact (Table.initial_invariant g.transfer g.seeds).run fuel

theorem StartedAt.complete_report {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) (done : state.table.pending = ∅) :
    Answer.pairs P.sorts.interp (g.report state.table g.root) = P.pairs query := by
  have hg := h.graph
  have hr := h.1.2.1
  have hcall : query = .call (names.get g.root) := by
    cases query <;> try contradiction
    case call name =>
      exact congrArg RelOf.call (List.finIdxOf?_eq_some_iff.mp hr).1.symm
  rw [hcall]
  exact hg.report_exact h.invariant done hg.root

theorem StartedAt.work {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) :
    state.rounds ≤ fuel ∧ state.edgeVisits ≤ g.pairs.card * g.subscriptions := by
  rw [h.2]
  exact ⟨g.run_rounds fuel g.initial, h.graph.run_visits fuel⟩

theorem StartedAt.complete_at_capacity {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) (credit : factCap ≤ fuel) :
    state.table.pending = ∅ := by
  rw [h.2]
  exact h.graph.done_credit fuel (h.1.2.2.2.2.trans credit)

theorem StartedAt.resume {P : Program} {names : List Name} {query : Rel}
    {definitionCap factCap fuel : Nat} {g : Graph names.length} {state : Run names.length}
    (h : StartedAt P names query definitionCap factCap fuel g state) (extra : Nat) :
    let next := g.run extra state.table
    Table.Invariant g.transfer g.seeds next.table ∧
      (next.table.pending = ∅ →
        Answer.pairs P.sorts.interp (g.report next.table g.root) = P.pairs query) := by
  let next := g.run extra state.table
  have hn : Table.Invariant g.transfer g.seeds next.table := by
    rw [g.run_table]
    exact h.invariant.run extra
  refine ⟨hn, fun done => ?_⟩
  have hBefore := h.graph.report_exact hn done h.graph.root
  have hr := h.1.2.1
  cases query <;> try contradiction
  case call name =>
    have named : names.get g.root = name := (List.finIdxOf?_eq_some_iff.mp hr).1
    simpa only [named] using hBefore

/-- Use the source's actual ordered definition slots. -/
def runProgram (P : Program) (query : Rel) (definitionCap factCap fuel : Nat) :
    Outcome (P.defs.map Prod.fst).length :=
  tryRun P (P.defs.map Prod.fst) query definitionCap factCap fuel

private def fixture : Program := ⟨[
  ("root", .or (.call "loop") (.call "side")),
  ("loop", .or (.call "root") (.span ⟨.sym "a", .sym "b", []⟩)),
  ("side", .or (.span ⟨.sym "a", .sym "b", []⟩) (.span ⟨.sym "c", .sym "d", []⟩)),
  ("unreachable", .seq .zero .zero)
], []⟩

#guard match runProgram fixture (.call "root") 4 6 1 with
  | .Pending g s => s.table.known.card == 5 && s.edgeVisits == 3 && g.active.card == 3
  | _ => false

#guard match runProgram fixture (.call "root") 4 6 6 with
  | .Complete g s => (g.report s.table g.root).length == 2 && s.table.known.card == 6 &&
      s.edgeVisits == 6 && s.rounds == 3
  | _ => false

#guard match runProgram fixture (.call "root") 4 5 6 with
  | .CapacityLimit => true
  | _ => false

#guard match runProgram fixture (.call "unreachable") 4 6 6 with
  | .Unsupported => true
  | _ => false

end RwLog.Optimized.DemandUnion
