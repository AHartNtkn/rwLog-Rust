import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimeAdvance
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

theorem meaning_stable {sorts : Sorts} {names : Nat → Sym}
    {prior later : Slice Node} (extension : RwLogAnswers.PrefixAt prior later)
    {row : NativeAnswer} (captured : Captured prior names row) (σ : Assignment) :
    meaning sorts prior names row σ ↔ meaning sorts later names row σ := by
  have capacity : row.width.val ≤ 2^UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
  have same := captured.decode_stable extension row.width.val row.width.val
    (Nat.le_refl _) (Nat.le_refl _) capacity capacity
  unfold meaning
  rw [same]

/-- Growth of an unrelated term DAG preserves the meaning of every
captured row. The table buffers need no copy or revalidation. -/
theorem observe_arena_stable {sorts : Sorts} {names : Nat → Sym} {identify : Usize → GTerm}
    {prior later : Slice Node} {tables : List TableRead}
    (extension : RwLogAnswers.PrefixAt prior later)
    (captured : ∀ (id : Nat) (table : TableRead),
      tables[id]? = some table → ∀ row ∈ table.rows, Captured prior names row)
    (target : Demand) (σ : Assignment) :
    Observes sorts names identify prior tables target σ ↔ Observes sorts names identify later tables target σ := by
  constructor
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (meaning_stable extension (captured id table read row member) σ).mp valid⟩
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (meaning_stable extension (captured id table read row member) σ).mpr valid⟩

def rootPairs (sorts : Sorts) (nodes : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer) : RwLog.PRel :=
  {pair | ∃ σ : Assignment, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ ObservesRows (meaning sorts nodes names) rows σ}

/-- The public emission range consists of the new root rows. Earlier
emissions retain their meaning as the native arena grows. -/
theorem advance_root_report {State Status : Type} {service : rwlog_agenda.advance.Service State Status}
    {valid : State → Prop} {offered : State → State → Prop} {idle : State → Prop}
    {rows : State → List NativeAnswer} {status : State → Status}
    (runtime : RuntimeAdvance.ServiceAt service valid offered idle rows status)
    {P : Program} {query : Rel} {plan : DecodedPlan} (compiled : plan.SourceAt P query)
    (arena : State → Slice Node) (tables : State → List TableRead)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (grows : ∀ before after, offered before after → RwLogAnswers.PrefixAt (arena before) (arena after))
    (captured : ∀ state, valid state → ∀ row ∈ rows state, Captured (arena state) names row)
    (readRoot : ∀ state, valid state → ∀ σ,
      ObservesRows (meaning plan.sorts (arena state) names) (rows state) σ ↔
        Observes plan.sorts names identify (arena state) (tables state) ⟨plan.root, []⟩ σ)
    (supported : ∀ state, valid state → SnapshotSupported (plan := plan) (M := plan.sorts.interp)
      (Observes plan.sorts names identify (arena state) (tables state)))
    (state : State) (work : Usize) (initial : valid state) :
    rwlog_agenda.advance.advance service state work ⦃ (report, final) =>
      let emitted := ((rows final).take report.end.val).drop report.first.val
      rows final = rows state ++ emitted ∧
      rootPairs plan.sorts (arena final) names (rows final) =
        rootPairs plan.sorts (arena state) names (rows state) ∪ rootPairs plan.sorts (arena final) names emitted ∧
      rootPairs plan.sorts (arena final) names (rows final) ⊆ P.pairs query ⦄ := by
  refine WP.spec_mono (RuntimeAdvance.advance_spec runtime state work initial) ?_
  rintro ⟨report, final⟩ ⟨healthy, _, run, _, _, start, finish, added, append, _⟩
  have arena_prefix {n : Nat} {before after : State} (path : RuntimeAdvance.Runs offered n before after) :
      RwLogAnswers.PrefixAt (arena before) (arena after) := by
    induction path with
    | zero => exact RwLogAnswers.PrefixAt.refl _
    | snoc _ pulse previous => exact previous.trans (grows _ _ pulse)
  have extension := arena_prefix run
  have emitted : ((rows final).take report.end.val).drop report.first.val = added := by
    rw [finish, List.take_of_length_le (Nat.le_refl _), start, append, List.drop_append_length]
  change rows final = rows state ++ ((rows final).take report.end.val).drop report.first.val ∧ _
  rw [emitted]
  refine ⟨append, ?_, ?_⟩
  · apply Set.ext
    intro pair
    rw [append]
    constructor
    · rintro ⟨σ, left, right, row, member, validRow⟩
      rcases List.mem_append.mp member with prior | fresh
      · exact Or.inl ⟨σ, left, right, row, prior,
          (meaning_stable extension (captured state initial row prior) σ).mpr validRow⟩
      · exact Or.inr ⟨σ, left, right, row, fresh, validRow⟩
    · rintro (⟨σ, left, right, row, prior, validRow⟩ | ⟨σ, left, right, row, fresh, validRow⟩)
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inl prior),
          (meaning_stable extension (captured state initial row prior) σ).mp validRow⟩
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inr fresh), validRow⟩
  · rintro pair ⟨σ, left, right, observed⟩
    have sound : Supported plan plan.sorts.interp
        (fun _ => Observes plan.sorts names identify (arena final) (tables final)) :=
      fun _ => supported final healthy
    exact root_report_sound compiled sound 0 ⟨σ, left, right, (readRoot final healthy σ).mp observed⟩

end RwLogVerified.RuntimeSnapshot
