import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimeRegistry
import RwLogVerified.RuntimeRowArena

/-! Observations are indexed by the producer's immutable demand and read
from its retained payload in the query's append-only arena. -/

namespace RwLogVerified.RuntimeSnapshot

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open RuntimePublication (ObservesRows Updated)
open RuntimeRowArena (Captured decode)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RwLogAnswers.ScopeAssembly (inputRow)
open Runtime.Term (Node)
open RuntimeDemand (Normal Identifies decodeBindings)
open RuntimeMetadata (Grounds)

structure TableRead where
  demand : rwlog_graph.activation.Demand
  rows : List NativeAnswer

def demandOf (identify : Usize → GTerm) (table : TableRead) : Demand :=
  ⟨table.demand.instruction.val, decodeBindings identify table.demand.key⟩

def meaning (sorts : Sorts) (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (σ : Assignment) : Prop :=
  (inputRow row (decode arena names row.width.val)).Valid sorts σ

def Observes (sorts : Sorts) (names : Nat → Sym) (identify : Usize → GTerm)
    (arena : Slice Node) (tables : List TableRead) (target : Demand) (σ : Assignment) : Prop :=
  ∃ (id : Nat) (table : TableRead), tables[id]? = some table ∧ demandOf identify table = target ∧
    ObservesRows (meaning sorts arena names) table.rows σ

def Owns (identify : Usize → GTerm) (tables : List TableRead) (id : Nat) (target : Demand) : Prop :=
  ∀ (place : Nat) (table : TableRead),
    tables[place]? = some table → demandOf identify table = target → place = id

/-- The native directory and canonical ground handles identify one physical
table for each decoded, normalized demand. -/
theorem owns_registered {identify : Usize → GTerm} {tables : List TableRead}
    {directory : rwlog_graph.activation.Demand → Option Usize} {id : Usize} {table : TableRead}
    (registry : RuntimeRegistry.At directory (tables.map TableRead.demand))
    (fits : tables.length ≤ 2^UScalarTy.Usize.numBits)
    (valid : Usize → Prop)
    (keyAt : ∀ (place : Nat) (entry : TableRead), tables[place]? = some entry →
      Normal entry.demand.key ∧ Grounds valid entry.demand.key)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (stored : tables[id.val]? = some table) : Owns identify tables id.val (demandOf identify table) := by
  intro place entry read equal
  have existsAt := (List.getElem?_eq_some_iff.mp read).1
  let candidate := Usize.ofNatCore place (by omega)
  have candidateAt : candidate.val = place := Usize.ofNatCore_val_eq _
  have first := keyAt place entry read
  have second := keyAt id.val table stored
  have identifies : Identifies identify entry.demand.key table.demand.key :=
    fun ha hb => canonical _ _ (first.2 _ _ ha) (second.2 _ _ hb)
  have sameKey := RuntimeDemand.decodeBindings_injective first.1 second.1 identifies
    (congrArg Demand.key equal)
  have samePc := UScalar.eq_of_val_eq (congrArg Demand.pc equal)
  have sameDemand : entry.demand = table.demand :=
    congrArg₂ rwlog_graph.activation.Demand.mk samePc sameKey
  have firstId : directory entry.demand = some candidate :=
    (registry _ _).mpr (by simp [candidateAt, read])
  have secondId : directory table.demand = some id :=
    (registry _ _).mpr (by simp [stored])
  rw [sameDemand] at firstId
  rw [← candidateAt, Option.some.inj (firstId.symm.trans secondId)]

theorem observe_selected {sorts : Sorts} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {id : Nat} {table : TableRead}
    (stored : tables[id]? = some table) (owns : Owns identify tables id (demandOf identify table)) (σ : Assignment) :
    ObservesRows (meaning sorts arena names) table.rows σ ↔
      Observes sorts names identify arena tables (demandOf identify table) σ := by
  constructor
  · exact fun found => ⟨id, table, stored, rfl, found⟩
  · rintro ⟨place, retained, read, same, found⟩
    obtain rfl := owns place retained read same
    obtain rfl := Option.some.inj (stored.symm.trans read)
    exact found

/-- Publishing changes exactly the selected producer's row observation.
All observations of other demands still read the old table and arena. -/
theorem observe_published {sorts : Sorts} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {id : Nat} {table : TableRead}
    (stored : tables[id]? = some table) (owns : Owns identify tables id (demandOf identify table))
    (new : List NativeAnswer) (target : Demand) (σ : Assignment) :
    Observes sorts names identify arena (tables.set id {table with rows := new}) target σ ↔
      Updated (Observes sorts names identify arena tables) (demandOf identify table) new
        (meaning sorts arena names) target σ := by
  have inside := (List.getElem?_eq_some_iff.mp stored).1
  have updated : (tables.set id {table with rows := new})[id]? = some {table with rows := new} :=
    List.getElem?_set_self inside
  constructor
  · rintro ⟨place, retained, read, same, found⟩
    by_cases selected : place = id
    · subst place
      obtain rfl := Option.some.inj (updated.symm.trans read)
      exact Or.inl ⟨same.symm, found⟩
    · have prior : tables[place]? = some retained := by
        rwa [List.getElem?_set_ne (Ne.symm selected)] at read
      refine Or.inr ⟨?_, place, retained, prior, same, found⟩
      intro identical
      exact selected (owns place retained prior (same.trans identical))
  · rintro (⟨rfl, found⟩ | ⟨distinct, place, retained, read, same, found⟩)
    · exact ⟨id, {table with rows := new}, updated, rfl, found⟩
    · have elsewhere : place ≠ id := by
        intro selected
        subst place
        obtain rfl := Option.some.inj (stored.symm.trans read)
        exact distinct same.symm
      exact ⟨place, retained, (List.getElem?_set_ne (Ne.symm elsewhere)).trans read, same, found⟩

/-- Growth of an unrelated term DAG preserves the meaning of every
captured row. The table buffers need no copy or revalidation. -/
theorem observe_arena_stable {sorts : Sorts} {names : Nat → Sym} {identify : Usize → GTerm}
    {prior later : Slice Node} {tables : List TableRead}
    (extension : RwLogAnswers.PrefixAt prior later)
    (captured : ∀ (id : Nat) (table : TableRead),
      tables[id]? = some table → ∀ row ∈ table.rows, Captured prior names row)
    (target : Demand) (σ : Assignment) :
    Observes sorts names identify prior tables target σ ↔ Observes sorts names identify later tables target σ := by
  have rowStable (id : Nat) (table : TableRead) (stored : tables[id]? = some table)
      (row : NativeAnswer) (member : row ∈ table.rows) :
      meaning sorts prior names row σ ↔ meaning sorts later names row σ := by
    have capacity : row.width.val ≤ 2^UScalarTy.Usize.numBits := by
      exact Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
    have same := (captured id table stored row member).decode_stable extension row.width.val row.width.val
      (Nat.le_refl _) (Nat.le_refl _) capacity capacity
    unfold meaning
    rw [same]
  constructor
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (rowStable id table read row member).mp valid⟩
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (rowStable id table read row member).mpr valid⟩

end RwLogVerified.RuntimeSnapshot
