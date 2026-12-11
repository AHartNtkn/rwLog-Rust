import RwLog.Optimized.DemandUnion
import RwLogVerified.ProductiveDemand

/-! The dense native delta table observes the same graph as the source compiler. -/

open Aeneas.Std RwLog

namespace RwLogVerified.ProductiveDemand

open RwLog.Optimized.DemandUnion
open RwLog.Optimized.DemandScc (Key)
open RwLog.Optimized.FiniteJoinPlan (GroundPair)
open FiniteClosure (Fact)

/-- A dense encoding preserves the source seeds and the reverse edges. Pair
IDs may share a decoded pair without changing the projected relation. -/
structure Encodes {size : Nat} (g : Graph size) (definitions : Nat)
    (decodeKey : Usize → Key size) (decodePair : Usize → GroundPair) (edges seeds : List Fact) : Prop where
  keyInjective : ∀ a b, a.val < definitions → b.val < definitions → decodeKey a = decodeKey b → a = b
  seeds : ∀ seedFact : RwLog.Optimized.DemandUnion.Fact size, seedFact ∈ g.seeds ↔
    ∃ f ∈ seeds, (decodeKey f.1, decodePair f.2) = seedFact
  consumers : ∀ key, key.val < definitions → ∀ user,
    user ∈ g.consumers[decodeKey key] ↔ ∃ nativeUser, (key, nativeUser) ∈ edges ∧ decodeKey nativeUser = user

theorem Reach.fits {definitions pairs : Nat} {edges seeds : List Fact} {f : Fact}
    (hEdges : ∀ e ∈ edges, FiniteClosure.Within definitions e)
    (hSeeds : ∀ seed ∈ seeds, Fits definitions pairs seed) (h : Reach edges seeds f) :
    Fits definitions pairs f := by
  induction h with
  | seed he => exact hSeeds _ he
  | deliver _ he ih => exact ⟨(hEdges _ he).2, ih.2⟩

private theorem Encodes.sound {size definitions pairs : Nat} {g : Graph size}
    {decodeKey : Usize → Key size} {decodePair : Usize → GroundPair} {edges seeds : List Fact}
    (enc : Encodes g definitions decodeKey decodePair edges seeds)
    (hEdges : ∀ e ∈ edges, FiniteClosure.Within definitions e)
    (hSeeds : ∀ seed ∈ seeds, Fits definitions pairs seed)
    {fact : Fact} (h : Reach edges seeds fact) : g.Reaches (decodeKey fact.1, decodePair fact.2) := by
  induction h with
  | seed he => exact .seed ((enc.seeds _).mpr ⟨_, he, rfl⟩)
  | @deliver key user pair original edge ih =>
    have hkey := (original.fits hEdges hSeeds).1
    have huser := (enc.consumers key hkey _).mpr ⟨user, edge, rfl⟩
    exact .step ih ((g.mem_send (decodeKey key, decodePair pair)
      (decodeKey user, decodePair pair)).mpr ⟨huser, rfl⟩)

private theorem Encodes.complete {size definitions pairs : Nat} {g : Graph size}
    {decodeKey : Usize → Key size} {decodePair : Usize → GroundPair} {edges seeds : List Fact}
    (enc : Encodes g definitions decodeKey decodePair edges seeds)
    (hEdges : ∀ e ∈ edges, FiniteClosure.Within definitions e)
    (hSeeds : ∀ seed ∈ seeds, Fits definitions pairs seed)
    {fact : RwLog.Optimized.DemandUnion.Fact size} (h : g.Reaches fact) :
    ∃ native, Reach edges seeds native ∧ (decodeKey native.1, decodePair native.2) = fact := by
  induction h with
  | seed he =>
    obtain ⟨tag, htag, heq⟩ := (enc.seeds _).mp he
    exact ⟨tag, .seed htag, heq⟩
  | @step before after _ send ih =>
    obtain ⟨⟨key, pair⟩, hfrom, hDecode⟩ := ih
    have hkey : key.val < definitions := (hfrom.fits hEdges hSeeds).1
    subst before
    obtain ⟨subscriber, hPair⟩ := (g.mem_send (decodeKey key, decodePair pair) after).mp send
    obtain ⟨user, edge, hUser⟩ := (enc.consumers key hkey _).mp subscriber
    exact ⟨(user, pair), .deliver hfrom edge, Prod.ext hUser hPair.symm⟩

/-- Projection visits the tagged pairs at the requested original key. -/
def projected (table : rwlog_core.productive_demand.Table) (key : Usize) (decodePair : Usize → GroundPair) : PRel :=
  {pair | ∃ id, (key, id) ∈ table.queue.val ∧ decodePair id = pair}

/-- The completed extracted table gives the source least fixed point for
every captured key whose dense encoding is supplied. -/
theorem TableAt.source_report {P : Program} {names : List Name} {g : Graph names.length}
    (source : GraphAt P names g)
    {definitions pairs : Nat} {edges seeds : List Fact}
    {t : rwlog_core.productive_demand.Table}
    (observed : TableAt definitions pairs edges seeds t) (done : t.fact_at.val = t.queue.val.length)
    {decodeKey : Usize → Key names.length} {decodePair : Usize → GroundPair}
    (encoding : Encodes g definitions decodeKey decodePair edges seeds)
    {root : Usize} (rootKey : root.val < definitions) (inside : decodeKey root ∈ g.active) :
    projected t root decodePair = P.pairs (.call (names.get (decodeKey root))) := by
  rw [source.source_exact inside]
  ext pair
  have hSeeds (f : Fact) (hs : f ∈ seeds) : Fits definitions pairs f :=
    observed.index.bounded f (observed.seeded f hs)
  constructor
  · rintro ⟨id, hVisible, rfl⟩
    exact encoding.sound observed.edgesBounded hSeeds ((observed.complete done _).mp hVisible)
  · intro hPair
    obtain ⟨⟨key, id⟩, reached, he⟩ := encoding.complete observed.edgesBounded hSeeds hPair
    have hk := (reached.fits observed.edgesBounded hSeeds).1
    have same : key = root := encoding.keyInjective _ _ hk rootKey (congrArg Prod.fst he)
    subst key
    exact ⟨id, (observed.complete done _).mpr reached, congrArg Prod.snd he⟩

end RwLogVerified.ProductiveDemand
