import Mathlib.Data.Finset.Sigma
import RwLog.Optimized.FiniteJoinPlan
import RwLog.Optimized.Table

/-! An ordered union of ground seeds and recursive clauses. Each clause
composes two original definitions and intersects the result with a finite ground guard. -/

namespace RwLog.Optimized.MutualComposition

open FiniteJoinPlan (GroundPair GroundRows readRows readRows_denote rowPairs)

structure Clause (size : Nat) where
  left : Fin size
  right : Fin size
  guards : GroundRows

structure Row (size : Nat) where
  seeds : GroundRows
  clauses : List (Clause size)

def Row.append {size : Nat} (left right : Row size) : Row size :=
  ⟨left.seeds ++ right.seeds, left.clauses ++ right.clauses⟩

def read (names : List Name) : Rel → Option (Row names.length)
  | .zero => some ⟨[], []⟩
  | .span span => do
    let seeds ← readRows (.span span)
    pure ⟨seeds, []⟩
  | .or left right => do
    let a ← read names left
    let b ← read names right
    pure (a.append b)
  | .and (.seq (.call left) (.call right)) guard => do
    let l ← names.finIdxOf? left
    let r ← names.finIdxOf? right
    let guards ← readRows guard
    pure ⟨[], [⟨l, r, guards⟩]⟩
  | _ => none

def Row.denote {size : Nat} (row : Row size) (names : Fin size → Name) (ρ : Name → PRel) : PRel :=
  rowPairs row.seeds ∪ {p | ∃ clause ∈ row.clauses,
    p ∈ (ρ (names clause.left)).comp (ρ (names clause.right)) ∩ rowPairs clause.guards}

def Describes {size : Nat} (names : Fin size → Name) (expr : Rel) (row : Row size) : Prop :=
  ∀ (M : Interp) (ρ : Name → PRel), denoteAt M ρ expr = row.denote names ρ

theorem describes_ground {size : Nat} (names : Fin size → Name) {expr : Rel} {seeds : GroundRows}
    (h : readRows expr = some seeds) : Describes names expr ⟨seeds, []⟩ := by
  intro M ρ
  rw [readRows_denote h]
  ext pair
  simp [Row.denote]

theorem describes_clause {size : Nat} (names : Fin size → Name) (left right : Fin size)
    {expr : Rel} {guards : GroundRows} (h : readRows expr = some guards) :
    Describes names (.and (.seq (.call (names left)) (.call (names right))) expr)
      ⟨[], [⟨left, right, guards⟩]⟩ := by
  intro M ρ
  simp only [denoteAt, readRows_denote h]
  ext pair
  simp [Row.denote, rowPairs]

theorem describes_or {size : Nat} {names : Fin size → Name} {left right : Rel} {a b : Row size}
    (ha : Describes names left a) (hb : Describes names right b) :
    Describes names (.or left right) (a.append b) := by
  intro M ρ
  rw [denoteAt, ha M ρ, hb M ρ]
  ext pair
  simp only [Row.denote, Row.append, rowPairs, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  simp only [or_and_right, exists_or]
  constructor
  · rintro ((ha | ha) | (hb | hb))
    · exact .inl (.inl ha)
    · exact .inr (.inl ha)
    · exact .inl (.inr hb)
    · exact .inr (.inr hb)
  · rintro ((ha | hb) | (ha | hb))
    · exact .inl (.inl ha)
    · exact .inr (.inl hb)
    · exact .inl (.inr ha)
    · exact .inr (.inr hb)

theorem read_describes {names : List Name} {expr : Rel} {row : Row names.length}
    (h : read names expr = some row) : Describes names.get expr row := by
  induction expr generalizing row with
  | zero =>
    cases h
    exact describes_ground names.get rfl
  | span s =>
    cases he : readRows (.span s) with
    | none => simp [read, he] at h
    | some seeds =>
      simp [read, he] at h
      subst row
      exact describes_ground names.get he
  | or left right il ir =>
    cases hl : read names left with
    | none => simp [read, hl] at h
    | some a =>
      cases hr : read names right with
      | none => simp [read, hl, hr] at h
      | some b =>
        simp [read, hl, hr] at h
        subst row
        exact describes_or (il hl) (ir hr)
  | and step guard il ir =>
    clear il ir
    cases step <;> try solve | simp [read] at h
    case seq left right =>
      cases left <;> cases right <;> try solve | simp [read] at h
      case call.call l r =>
        cases hL : names.finIdxOf? l with
        | none => simp [read, hL] at h
        | some left =>
          cases hR : names.finIdxOf? r with
          | none => simp [read, hL, hR] at h
          | some right =>
            cases hGuard : readRows guard with
            | none => simp [read, hL, hR, hGuard] at h
            | some guards =>
              simp [read, hL, hR, hGuard] at h
              subst row
              have hl : names.get left = l := (List.finIdxOf?_eq_some_iff.mp hL).1
              have hr : names.get right = r := (List.finIdxOf?_eq_some_iff.mp hR).1
              rw [← hl, ← hr]
              exact describes_clause names.get left right hGuard
  | seq | conv | call => simp [read] at h

inductive Derives {size : Nat} (rows : Fin size → Row size) : Fin size → GroundPair → Prop where
  | seed {key pair} : pair ∈ rowPairs (rows key).seeds → Derives rows key pair
  | join {key x y z clause} : clause ∈ (rows key).clauses →
      Derives rows clause.left (x, y) → Derives rows clause.right (y, z) →
      (x, z) ∈ rowPairs clause.guards → Derives rows key (x, z)

theorem Derives.least {size : Nat} {rows : Fin size → Row size} {candidate : Fin size → PRel}
    (hSeed : ∀ key, rowPairs (rows key).seeds ⊆ candidate key)
    (hJoin : ∀ key clause, clause ∈ (rows key).clauses → ∀ x y z,
      (x, y) ∈ candidate clause.left → (y, z) ∈ candidate clause.right →
      (x, z) ∈ rowPairs clause.guards → (x, z) ∈ candidate key) {key : Fin size} {pair : GroundPair}
    (h : Derives rows key pair) : pair ∈ candidate key := by
  induction h with
  | seed hs => exact hSeed _ hs
  | join hm _ _ hg il ir => exact hJoin _ _ hm _ _ _ il ir hg

structure Recognized {size : Nat} (P : Program) (names : Fin size → Name) (rows : Fin size → Row size) : Prop where
  keys_unique : Function.Injective names
  bodies : ∀ key, Describes names (P.body (names key)) (rows key)

theorem source_exact {size : Nat} {P : Program} {names : Fin size → Name} {rows : Fin size → Row size}
    (h : Recognized P names rows) (key : Fin size) :
    P.pairs (.call (names key)) = {pair | Derives rows key pair} := by
  let M := P.sorts.interp
  have hEq (k : Fin size) : P.meaningAt M (names k) = (rows k).denote names (P.meaningAt M) :=
    (P.meaningAt_eq M (names k)).trans (h.bodies k M (P.meaningAt M))
  change P.meaningAt M (names key) = {pair | Derives rows key pair}
  apply le_antisymm
  · let candidate : Name → PRel := fun name => {pair | ∀ k, names k = name → Derives rows k pair}
    have hAt (k : Fin size) : candidate (names k) = {pair | Derives rows k pair} := by
      ext pair
      exact ⟨fun hp => hp k rfl, fun hp j he => (h.keys_unique he).symm ▸ hp⟩
    have hClosed : P.stepAt M candidate ≤ candidate := by
      intro name pair hp k hk
      subst name
      change pair ∈ denoteAt M candidate (P.body (names k)) at hp
      rw [h.bodies k M candidate] at hp
      rcases hp with hs | ⟨clause, hm, ⟨mid, hl, hr⟩, hg⟩
      · exact .seed hs
      · rw [hAt] at hl hr
        exact .join hm hl hr hg
    rw [← hAt]
    exact OrderHom.lfp_le _ hClosed (names key)
  · rintro pair (hd : Derives rows key pair)
    refine Derives.least (candidate := fun k => P.meaningAt M (names k)) ?_ ?_ hd
    · intro k
      rw [hEq]
      exact Set.subset_union_left
    · intro k clause hm x y z hl hr hg
      rw [hEq]
      exact Or.inr ⟨clause, hm, ⟨y, hl, hr⟩, hg⟩

/-- Capture every ordered table body. An absent/cyclic body is handled by
the same grammar check as any other source expression. -/
def capture (P : Program) (names : List Name) : Option (Fin names.length → Row names.length) :=
  let captured := Array.ofFn fun key : Fin names.length => read names (P.body (names.get key))
  let atKey := fun key : Fin names.length => captured[key.val]'(by simp [captured])
  if h : ∀ key, (atKey key).isSome then some fun key => (atKey key).get (h key) else none

theorem capture_exact {P : Program} {names : List Name} {rows : Fin names.length → Row names.length}
    (hUnique : names.Nodup) (h : capture P names = some rows) : Recognized P names.get rows := by
  dsimp only [capture] at h
  split at h
  · rename_i hSome
    cases h
    refine ⟨List.nodup_iff_injective_get.mp hUnique, fun key => read_describes ?_⟩
    simpa only [Array.getElem_ofFn, Fin.eta] using Option.eq_some_of_isSome (hSome key)
  · contradiction


abbrev Fact (size : Nat) := Fin size × GroundPair

def seeds {size : Nat} (rows : Fin size → Row size) : Finset (Fact size) :=
  Finset.univ.biUnion fun key => (rows key).seeds.toFinset.image fun pair => (key, pair)

theorem mem_seeds {size : Nat} {rows : Fin size → Row size} {key : Fin size} {pair : GroundPair} :
    (key, pair) ∈ seeds rows ↔ pair ∈ rowPairs (rows key).seeds := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact List.mem_toFinset.mp hp
  · intro h
    exact Finset.mem_biUnion.mpr ⟨key, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h)⟩

/-- A clause is identified by its original owning table and its position
in that table's ordered body. Identical alternatives keep separate positions. -/
abbrev Address {size : Nat} (rows : Fin size → Row size) :=
  Σ key : Fin size, Fin (rows key).clauses.length

def addresses {size : Nat} (rows : Fin size → Row size) : Finset (Address rows) :=
  Finset.univ.sigma fun _ => Finset.univ

def clauseAt {size : Nat} {rows : Fin size → Row size} (addr : Address rows) : Clause size :=
  (rows addr.1).clauses.get addr.2

theorem clause_mem {size : Nat} {rows : Fin size → Row size} (addr : Address rows) :
    clauseAt addr ∈ (rows addr.1).clauses :=
  List.get_mem _ _

def enables {size : Nat} {rows : Fin size → Row size} (addr : Address rows)
    (left right : Fact size) : Prop :=
  let clause := clauseAt addr
  left.1 = clause.left ∧ right.1 = clause.right ∧ left.2.2 = right.2.1 ∧
    (left.2.1, right.2.2) ∈ rowPairs clause.guards

instance {size : Nat} {rows : Fin size → Row size} (addr : Address rows) (left right : Fact size) :
    Decidable (enables addr left right) := by
  unfold enables rowPairs
  exact inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∈ _))

def output {size : Nat} {rows : Fin size → Row size} (addr : Address rows)
    (left right : Fact size) : Fact size :=
  (addr.1, left.2.1, right.2.2)

/-- Evaluate each guarded clause at this ordered tagged pair of premises. -/
def consequences {size : Nat} (rows : Fin size → Row size) (left right : Fact size) : Finset (Fact size) :=
  ((addresses rows).filter fun addr => enables addr left right).image fun addr => output addr left right

theorem mem_consequences {size : Nat} {rows : Fin size → Row size} {left right fact : Fact size} :
    fact ∈ consequences rows left right ↔
      ∃ addr : Address rows, enables addr left right ∧ output addr left right = fact := by
  simp [consequences, addresses]

def transfer {size : Nat} (rows : Fin size → Row size) : SemiNaive (Fact size) :=
  SemiNaive.binary (consequences rows)

theorem full_exact {size : Nat} {rows : Fin size → Row size} {facts : Finset (Fact size)}
    {key : Fin size} {x z : GTerm} :
    (key, x, z) ∈ (transfer rows).full facts ↔
      ∃ clause ∈ (rows key).clauses, ∃ y,
        (clause.left, x, y) ∈ facts ∧ (clause.right, y, z) ∈ facts ∧ (x, z) ∈ rowPairs clause.guards := by
  change (key, x, z) ∈ SemiNaive.join (consequences rows) facts facts ↔ _
  constructor
  · intro h
    obtain ⟨⟨i, a, b⟩, hi, hRight⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨j, c, d⟩, hj, hw⟩ := Finset.mem_biUnion.mp hRight
    obtain ⟨addr, he, hh⟩ := mem_consequences.mp hw
    rcases he with ⟨hl, hr, e, hg⟩
    change (addr.1, a, d) = (key, x, z) at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    change i = _ at hl
    change j = _ at hr
    change b = c at e
    subst i j c
    exact ⟨clauseAt addr, clause_mem addr, b, hi, hj, hg⟩
  · rintro ⟨clause, hm, y, hl, hr, hg⟩
    obtain ⟨index, hIndex⟩ := List.mem_iff_get.mp hm
    let addr : Address rows := ⟨key, index⟩
    have hClause : clauseAt addr = clause := hIndex
    refine Finset.mem_biUnion.mpr ⟨_, hl, Finset.mem_biUnion.mpr ⟨_, hr, mem_consequences.mpr ?_⟩⟩
    exact ⟨addr, by simp [enables, hClause, hg], rfl⟩

/-- Both endpoints of a deduction already occur in the seed carrier. -/
def vertices {size : Nat} (rows : Fin size → Row size) : Finset GTerm :=
  (seeds rows).image (fun f => f.2.1) ∪ (seeds rows).image (fun f => f.2.2)

def carrier {size : Nat} (rows : Fin size → Row size) : Finset (Fact size) :=
  Finset.univ ×ˢ (vertices rows ×ˢ vertices rows)

def slots {size : Nat} (rows : Fin size → Row size) : Nat :=
  size * ((vertices rows).card * (vertices rows).card)

@[simp] theorem carrier_card {size : Nat} (rows : Fin size → Row size) :
    (carrier rows).card = slots rows := by
  simp [carrier, slots]

theorem carrier_closed {size : Nat} (rows : Fin size → Row size) :
    Table.Closed (transfer rows) (seeds rows) (carrier rows) := by
  constructor
  · rintro ⟨key, x, z⟩ hs
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)⟩⟩
  · rintro ⟨key, x, z⟩ hp
    obtain ⟨_, _, _, hl, hr, _⟩ := full_exact.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_product.mp hl).2).1,
      (Finset.mem_product.mp (Finset.mem_product.mp hr).2).2⟩⟩

private theorem into_closed {size : Nat} {rows : Fin size → Row size} {facts : Finset (Fact size)}
    (hc : Table.Closed (transfer rows) (seeds rows) facts)
    {key : Fin size} {pair : GroundPair} (hp : Derives rows key pair) : (key, pair) ∈ facts := by
  induction hp with
  | seed hs => exact hc.1 (mem_seeds.mpr hs)
  | join hm _ _ hg il ir => exact hc.2 (full_exact.mpr ⟨_, hm, _, il, ir, hg⟩)

theorem sound {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    (h : Table.Invariant (transfer rows) (seeds rows) state) {key : Fin size} {pair : GroundPair}
    (hp : (key, pair) ∈ state.known) : Derives rows key pair := by
  classical
  let derived := (carrier rows).filter fun f => Derives rows f.1 f.2
  have hCarrier : derived ⊆ carrier rows := Finset.filter_subset _ _
  have hc := carrier_closed rows
  have hDerived : Table.Closed (transfer rows) (seeds rows) derived := by
    constructor
    · rintro ⟨key, pair⟩ hSeed
      exact Finset.mem_filter.mpr ⟨hc.1 hSeed, .seed (mem_seeds.mp hSeed)⟩
    · rintro ⟨key, x, z⟩ hOutput
      have hInside := hc.2 ((transfer rows).mono hCarrier hOutput)
      obtain ⟨_, hm, _, hl, hr, hg⟩ := full_exact.mp hOutput
      exact Finset.mem_filter.mpr ⟨hInside, .join hm (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2 hg⟩
  exact (Finset.mem_filter.mp (h.least hDerived hp)).2

theorem exact_of_done {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    (h : Table.Invariant (transfer rows) (seeds rows) state) (done : state.pending = ∅)
    (key : Fin size) (pair : GroundPair) : (key, pair) ∈ state.known ↔ Derives rows key pair :=
  ⟨sound h, into_closed (h.closed_of_done done)⟩


abbrev Candidate {size : Nat} (rows : Fin size → Row size) := Address rows × (Fact size × Fact size)

/-- The three new-premise blocks are disjoint. All clause positions are
tested even when their input keys, middle terms, or guards do not match. -/
def candidates {size : Nat} (rows : Fin size → Row size) (state : Table (Fact size)) :
    Finset (Candidate rows) :=
  addresses rows ×ˢ changedPairs state.processed state.pending state.processed state.pending

theorem candidates_exact {size : Nat} (rows : Fin size → Row size) {state : Table (Fact size)}
    (h : Disjoint state.processed state.pending) :
    candidates rows state =
      addresses rows ×ˢ ((state.known ×ˢ state.known) \ (state.processed ×ˢ state.processed)) := by
  rw [candidates, changedPairs_exact _ _ _ _ h h]
  rfl

theorem mem_delta {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    {fact : Fact size} :
    fact ∈ (transfer rows).delta state.processed state.pending ↔
      ∃ candidate ∈ candidates rows state, enables candidate.1 candidate.2.1 candidate.2.2 ∧
        output candidate.1 candidate.2.1 candidate.2.2 = fact := by
  change fact ∈ SemiNaive.joinDelta (consequences rows) _ _ _ _ ↔ _
  simp only [SemiNaive.joinDelta, SemiNaive.join, candidates, changedPairs, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_product, mem_consequences]
  constructor
  · rintro ((⟨left, hl, right, hr, addr, hen, hout⟩ | ⟨left, hl, right, hr, addr, hen, hout⟩) |
        ⟨left, hl, right, hr, addr, hen, hout⟩)
    · exact ⟨⟨addr, left, right⟩, ⟨by simp [addresses], .inl (.inl ⟨hl, hr⟩)⟩, hen, hout⟩
    · exact ⟨⟨addr, left, right⟩, ⟨by simp [addresses], .inl (.inr ⟨hl, hr⟩)⟩, hen, hout⟩
    · exact ⟨⟨addr, left, right⟩, ⟨by simp [addresses], .inr ⟨hl, hr⟩⟩, hen, hout⟩
  · rintro ⟨⟨addr, left, right⟩, ⟨_, (⟨hl, hr⟩ | ⟨hl, hr⟩) | ⟨hl, hr⟩⟩, hen, hout⟩
    · exact .inl (.inl ⟨left, hl, right, hr, addr, hen, hout⟩)
    · exact .inl (.inr ⟨left, hl, right, hr, addr, hen, hout⟩)
    · exact .inr ⟨left, hl, right, hr, addr, hen, hout⟩

/-- Newly published facts have an enabled candidate in this generation,
and duplicate derivations of an already known fact create no wakeup. -/
theorem mem_next_pending {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    {fact : Fact size} :
    fact ∈ (state.advance (transfer rows)).pending ↔ fact ∉ state.known ∧
      ∃ candidate ∈ candidates rows state, enables candidate.1 candidate.2.1 candidate.2.2 ∧
        output candidate.1 candidate.2.1 candidate.2.2 = fact := by
  simp only [Table.advance, Finset.mem_sdiff, mem_delta, and_comm]

def candidateCount {size : Nat} (rows : Fin size → Row size) (state : Table (Fact size)) : Nat :=
  (addresses rows).card *
    (state.pending.card * state.processed.card + state.processed.card * state.pending.card +
      state.pending.card * state.pending.card)

theorem candidates_card {size : Nat} (rows : Fin size → Row size) {state : Table (Fact size)}
    (h : Disjoint state.processed state.pending) :
    (candidates rows state).card = candidateCount rows state := by
  rw [candidates, Finset.card_product, changedPairs_card h h]
  rfl

private theorem processed_mono {size : Nat} (rows : Fin size → Row size) (state : Table (Fact size))
    (fuel : Nat) : state.processed ⊆ (state.run (transfer rows) fuel).processed := by
  induction fuel generalizing state with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    rw [Table.run]
    split
    · exact Finset.Subset.rfl
    · exact Finset.subset_union_left.trans (ih (state.advance (transfer rows)))

/-- Once a clause has seen a given pair, both of its premises are old.
A later round cannot revisit that clause position and ordered premise pair. -/
theorem candidates_disjoint_later {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    (h : Table.Invariant (transfer rows) (seeds rows) state) (fuel : Nat) :
    Disjoint (candidates rows state)
      (candidates rows ((state.advance (transfer rows)).run (transfer rows) fuel)) := by
  rw [candidates_exact rows h.disjoint, candidates_exact rows (h.advance.run fuel).disjoint]
  apply Finset.disjoint_left.mpr
  intro candidate before after
  have before := (Finset.mem_product.mp before).2
  have after := (Finset.mem_product.mp after).2
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp before).1
  have hm := processed_mono rows (state.advance (transfer rows)) fuel
  exact (Finset.mem_sdiff.mp after).2 (Finset.mem_product.mpr ⟨hm hl, hm hr⟩)

private def potential {size : Nat} (rows : Fin size → Row size) (state : Table (Fact size)) : Nat :=
  (addresses rows).card * (state.processed.card * state.processed.card)

private theorem one_round_work {size : Nat} (rows : Fin size → Row size) {state : Table (Fact size)}
    (h : Disjoint state.processed state.pending) :
    candidateCount rows state + potential rows state = potential rows (state.advance (transfer rows)) := by
  rw [← candidates_card rows h, candidates_exact rows h]
  have hsubset : state.processed ×ˢ state.processed ⊆ state.known ×ˢ state.known := by
    intro pair hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ hl, Finset.mem_union_left _ hr⟩
  simpa only [potential, Table.advance, Finset.card_product, Nat.mul_add] using
    congrArg ((addresses rows).card * ·) (Finset.card_sdiff_add_card_eq_card hsubset)

structure Run (size : Nat) where
  table : Table (Fact size)
  rounds : Nat
  attempts : Nat

/-- Process an authorized number of whole generations. The table retains
the next generation so a capped call can resume without revisiting pairs. -/
def run {size : Nat} (rows : Fin size → Row size) : Nat → Table (Fact size) → Run size
  | 0, state => ⟨state, 0, 0⟩
  | fuel + 1, state =>
    if state.pending = ∅ then ⟨state, 0, 0⟩ else
      let next := run rows fuel (state.advance (transfer rows))
      ⟨next.table, next.rounds + 1, candidateCount rows state + next.attempts⟩

theorem run_table {size : Nat} (rows : Fin size → Row size) (fuel : Nat) (state : Table (Fact size)) :
    (run rows fuel state).table = state.run (transfer rows) fuel := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    by_cases he : state.pending = ∅
    · simp [run, Table.run, he]
    · simpa [run, Table.run, he] using ih (state.advance (transfer rows))

theorem run_rounds {size : Nat} (rows : Fin size → Row size) (fuel : Nat) (state : Table (Fact size)) :
    (run rows fuel state).rounds ≤ fuel := by
  induction fuel generalizing state with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold run
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

/-- Work counts clause/premise tests, including failed guards and middle
matches. It telescopes across both generations and separate calls. -/
theorem run_work {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    (h : Table.Invariant (transfer rows) (seeds rows) state) (fuel : Nat) :
    (run rows fuel state).attempts + potential rows state = potential rows (run rows fuel state).table := by
  induction fuel generalizing state with
  | zero => simp [run]
  | succ fuel ih =>
    unfold run
    split
    · simp
    · have hStep := one_round_work rows h.disjoint
      have hRest := ih h.advance
      dsimp only
      omega

theorem run_work_bound {size : Nat} {rows : Fin size → Row size} {state : Table (Fact size)}
    (h : Table.Invariant (transfer rows) (seeds rows) state) (fuel : Nat) :
    (run rows fuel state).attempts ≤ (addresses rows).card * (slots rows * slots rows) := by
  let result := (run rows fuel state).table
  have hr : Table.Invariant (transfer rows) (seeds rows) result := by
    dsimp only [result]
    rw [run_table]
    exact h.run fuel
  have hLe : result.processed.card ≤ slots rows := by
    rw [← carrier_card]
    exact Finset.card_le_card (Finset.subset_union_left.trans (hr.least (carrier_closed rows)))
  have hBound : potential rows result ≤ (addresses rows).card * (slots rows * slots rows) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hLe hLe)
  have hWork := run_work h fuel
  dsimp only [result] at hBound
  omega

structure Plan (size : Nat) where
  rows : Fin size → Row size
  root : Fin size

def Plan.initial {size : Nat} (plan : Plan size) : Table (Fact size) :=
  Table.initial (transfer plan.rows) (seeds plan.rows)

def Plan.relation {size : Nat} (plan : Plan size) (state : Table (Fact size)) : PRel :=
  {pair | (plan.root, pair) ∈ state.known}

structure PlanAt (P : Program) (query : Rel) (names : List Name) (plan : Plan names.length) : Prop where
  named : query = .call (names.get plan.root)
  recognized : Recognized P names.get plan.rows

def recognize (P : Program) (names : List Name) (query : Rel) : Option (Plan names.length) :=
  match query with
  | .call name =>
    if names.Nodup then do
      let root ← names.finIdxOf? name
      let rows ← capture P names
      pure ⟨rows, root⟩
    else none
  | _ => none

theorem recognize_spec {P : Program} {names : List Name} {query : Rel} {plan : Plan names.length}
    (h : recognize P names query = some plan) : PlanAt P query names plan := by
  cases query <;> try contradiction
  case call name =>
    by_cases hn : names.Nodup
    · cases hRoot : names.finIdxOf? name with
      | none => simp [recognize, hn, hRoot] at h
      | some root =>
        cases hRows : capture P names with
        | none => simp [recognize, hn, hRoot, hRows] at h
        | some rows =>
          simp [recognize, hn, hRoot, hRows] at h
          subst plan
          exact ⟨congrArg RelOf.call ((List.finIdxOf?_eq_some_iff.mp hRoot).1.symm), capture_exact hn hRows⟩
    · simp [recognize, hn] at h

/-- Bound finite storage slots and the total number of clause/pair attempts
before service. Generation fuel is bounded separately on each call. -/
structure Limits where
  slots : Nat
  attempts : Nat

def Plan.fits {size : Nat} (plan : Plan size) (limits : Limits) : Prop :=
  slots plan.rows ≤ limits.slots ∧
    (addresses plan.rows).card * (slots plan.rows * slots plan.rows) ≤ limits.attempts

instance {size : Nat} (plan : Plan size) (limits : Limits) : Decidable (plan.fits limits) := by
  unfold Plan.fits
  infer_instance

inductive Admission (size : Nat) where
  | Unsupported
  | CapacityLimit
  | Ready (plan : Plan size)

def prepare (P : Program) (names : List Name) (query : Rel) (limits : Limits) : Admission names.length :=
  match recognize P names query with
  | none => .Unsupported
  | some plan => if plan.fits limits then .Ready plan else .CapacityLimit

theorem prepare_spec (P : Program) (names : List Name) (query : Rel) (limits : Limits) :
    match prepare P names query limits with
    | .Unsupported => recognize P names query = none
    | .CapacityLimit => ∃ plan, recognize P names query = some plan ∧ ¬ plan.fits limits
    | .Ready plan => PlanAt P query names plan ∧ plan.fits limits := by
  cases he : recognize P names query with
  | none => simp [prepare, he]
  | some plan =>
    by_cases hf : plan.fits limits
    · simpa only [prepare, he, ite_eq_left hf] using And.intro (recognize_spec he) hf
    · simp only [prepare, he, ite_eq_right hf]
      exact ⟨plan, rfl, hf⟩

inductive Step (size : Nat) where
  | Pending (progress : Run size)
  | Complete (progress : Run size)

def Plan.advance {size : Nat} (plan : Plan size) (fuel : Nat) (state : Table (Fact size)) : Step size :=
  let progress := run plan.rows fuel state
  if progress.table.pending = ∅ then .Complete progress else .Pending progress

theorem Plan.initial_invariant {size : Nat} (plan : Plan size) :
    Table.Invariant (transfer plan.rows) (seeds plan.rows) plan.initial :=
  Table.initial_invariant _ _

structure ServiceAt {size : Nat} (plan : Plan size) (limits : Limits)
    (fuel : Nat) (state : Table (Fact size)) (progress : Run size) : Prop where
  exact_run : progress = run plan.rows fuel state
  invariant : Table.Invariant (transfer plan.rows) (seeds plan.rows) progress.table
  round_bound : progress.rounds ≤ fuel
  attempt_bound : progress.attempts ≤ limits.attempts

theorem Plan.advance_spec {P : Program} {names : List Name} {query : Rel} {plan : Plan names.length}
    {limits : Limits} {state : Table (Fact names.length)}
    (hp : PlanAt P query names plan) (hf : plan.fits limits)
    (hi : Table.Invariant (transfer plan.rows) (seeds plan.rows) state) (fuel : Nat) :
    match plan.advance fuel state with
    | .Pending progress => ServiceAt plan limits fuel state progress ∧ progress.table.pending ≠ ∅ ∧
        plan.relation progress.table ⊆ P.pairs query
    | .Complete progress => ServiceAt plan limits fuel state progress ∧ progress.table.pending = ∅ ∧
        plan.relation progress.table = P.pairs query := by
  let progress := run plan.rows fuel state
  have hr : ServiceAt plan limits fuel state progress := by
    refine ⟨rfl, ?_, run_rounds _ _ _, (run_work_bound hi fuel).trans hf.2⟩
    dsimp only [progress]
    rw [run_table]
    exact hi.run fuel
  have hSource := source_exact hp.recognized plan.root
  rw [← hp.named] at hSource
  unfold Plan.advance
  change (match (if progress.table.pending = ∅ then Step.Complete progress else Step.Pending progress) with
    | .Pending runState => ServiceAt plan limits fuel state runState ∧ runState.table.pending ≠ ∅ ∧
        plan.relation runState.table ⊆ P.pairs query
    | .Complete runState => ServiceAt plan limits fuel state runState ∧ runState.table.pending = ∅ ∧
        plan.relation runState.table = P.pairs query)
  by_cases hDone : progress.table.pending = ∅
  · rw [ite_eq_left hDone]
    refine ⟨hr, hDone, ?_⟩
    rw [hSource]
    ext pair
    exact exact_of_done hr.invariant hDone plan.root pair
  · rw [ite_eq_right hDone]
    refine ⟨hr, hDone, ?_⟩
    rw [hSource]
    exact fun _ hf => sound hr.invariant hf

theorem Plan.done_of_credit {size : Nat} (plan : Plan size) {state : Table (Fact size)}
    (hi : Table.Invariant (transfer plan.rows) (seeds plan.rows) state) (fuel : Nat)
    (hc : slots plan.rows ≤ state.processed.card + fuel) :
    (run plan.rows fuel state).table.pending = ∅ := by
  rw [run_table]
  exact Table.run_done_of_budget hi (carrier_closed plan.rows) fuel (by rwa [carrier_card])


theorem run_idle {size : Nat} (rows : Fin size → Row size) (fuel : Nat) {state : Table (Fact size)}
    (h : state.pending = ∅) : run rows fuel state = ⟨state, 0, 0⟩ := by
  cases fuel <;> simp [run, h]

/-- Resuming retains precisely the same final table and work counters as
a single call with the sum of the two generation allowances. -/
theorem run_resume {size : Nat} (rows : Fin size → Row size) (first second : Nat)
    (state : Table (Fact size)) :
    let before := run rows first state
    let suffix := run rows second before.table
    run rows (first + second) state = ⟨suffix.table, before.rounds + suffix.rounds, before.attempts + suffix.attempts⟩ := by
  induction first generalizing state with
  | zero => simp [run]
  | succ first ih =>
    rw [Nat.succ_add]
    by_cases he : state.pending = ∅
    · rw [run_idle rows _ he]
      simp only [run_idle rows _ he, Nat.add_zero]
    · simp only [run, ite_eq_right he]
      have rest := ih (state.advance (transfer rows))
      rw [rest]
      change Run.mk _ (_ + _ + 1) (_ + (_ + _)) = Run.mk _ (_ + 1 + _) (_ + _ + _)
      congr 1 <;> omega

theorem Plan.resume_work_bound {size : Nat} (plan : Plan size) {limits : Limits}
    (hf : plan.fits limits) {state : Table (Fact size)}
    (hi : Table.Invariant (transfer plan.rows) (seeds plan.rows) state) (first second : Nat) :
    let before := run plan.rows first state
    before.attempts + (run plan.rows second before.table).attempts ≤ limits.attempts := by
  have hResume := congrArg Run.attempts (run_resume plan.rows first second state)
  dsimp only at hResume ⊢
  rw [← hResume]
  exact (run_work_bound hi (first + second)).trans hf.2

/-- An admitted query with sufficient generation credit completes with the
source's entire relation, including all recursive guard effects. -/
theorem Plan.complete {P : Program} {names : List Name} {query : Rel} {plan : Plan names.length}
    (hp : PlanAt P query names plan) (fuel : Nat) (credit : slots plan.rows ≤ fuel) :
    let progress := run plan.rows fuel plan.initial
    plan.advance fuel plan.initial = .Complete progress ∧ plan.relation progress.table = P.pairs query := by
  intro progress
  have hDone := plan.done_of_credit plan.initial_invariant fuel (Nat.le_trans credit (Nat.le_add_left _ _))
  have hInv : Table.Invariant (transfer plan.rows) (seeds plan.rows) progress.table := by
    dsimp only [progress]
    rw [run_table]
    exact plan.initial_invariant.run fuel
  refine ⟨by simp [Plan.advance, progress, hDone], ?_⟩
  rw [hp.named, source_exact hp.recognized]
  ext pair
  exact exact_of_done hInv hDone plan.root pair

private def guarded (left right : Name) (guard : GroundRows) : Rel :=
  .and (.seq (.call left) (.call right)) (Closure.groundRelation guard)

private def pair (x z : Name) : GroundPair := (.sym x, .sym z)

/-- A's new (a,c) wakes B, which publishes (a,d). B's new (a,d) wakes A
again, which publishes (a,e). B(b,d) fails its guard. -/
private def cyclic : Program :=
  ⟨[("A", .or (Closure.groundRelation [pair "b" "c", pair "d" "e"])
      (guarded "B" "A" [pair "a" "c", pair "a" "e"])),
    ("B", .or (Closure.groundRelation [pair "a" "b", pair "c" "d"])
      (guarded "A" "B" [pair "a" "d"]))], []⟩

private def cyclicNames : List Name := ["A", "B"]
private def cyclicLimit : Limits := ⟨50, 5000⟩
private def aKey : Fin cyclicNames.length := ⟨0, by decide⟩
private def bKey : Fin cyclicNames.length := ⟨1, by decide⟩

#guard match prepare cyclic cyclicNames (.call "A") cyclicLimit with
  | .Ready plan =>
    match plan.advance 1 plan.initial with
    | .Pending first =>
      decide ((aKey, pair "a" "c") ∈ first.table.pending ∧ (bKey, pair "a" "d") ∉ first.table.known) &&
        first.attempts == 32 &&
      match plan.advance 1 first.table with
      | .Pending second =>
        decide ((bKey, pair "a" "d") ∈ second.table.pending ∧ (bKey, pair "b" "d") ∉ second.table.known) &&
          second.attempts == 18 &&
        match plan.advance 1 second.table with
        | .Pending third =>
          decide ((aKey, pair "a" "e") ∈ third.table.pending) && third.attempts == 22 &&
          match plan.advance 1 third.table with
          | .Complete last => last.table.known.card == 7 && last.attempts == 26
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard match prepare cyclic cyclicNames (.call "A") ⟨49, 5000⟩ with
  | .CapacityLimit => true
  | _ => false
#guard match prepare cyclic cyclicNames (.call "A") ⟨50, 4999⟩ with
  | .CapacityLimit => true
  | _ => false
#guard match prepare cyclic ["A"] (.call "A") cyclicLimit with
  | .Unsupported => true
  | _ => false

end RwLog.Optimized.MutualComposition
