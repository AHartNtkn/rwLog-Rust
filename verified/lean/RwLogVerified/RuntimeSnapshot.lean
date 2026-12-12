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

def meaning (M : Interp) (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (σ : Assignment) : Prop :=
  (inputRow row (decode arena names row.width.val)).ValidInterp M σ

def Observes (M : Interp) (names : Nat → Sym) (identify : Usize → GTerm)
    (arena : Slice Node) (tables : List TableRead) (target : Demand) (σ : Assignment) : Prop :=
  ∃ (id : Nat) (table : TableRead), tables[id]? = some table ∧ demandOf identify table = target ∧
    ObservesRows (meaning M arena names) table.rows σ

def Owns (identify : Usize → GTerm) (tables : List TableRead) (id : Nat) (target : Demand) : Prop :=
  ∀ (place : Nat) (table : TableRead),
    tables[place]? = some table → demandOf identify table = target → place = id

theorem observe_register_empty {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {fresh : TableRead} (vacant : fresh.rows = [])
    (target : Demand) (σ : Assignment) :
    Observes M names identify arena (tables ++ [fresh]) target σ ↔
      Observes M names identify arena tables target σ := by
  constructor
  · rintro ⟨id, table, read, same, found⟩
    by_cases earlier : id < tables.length
    · exact ⟨id, table, (List.getElem?_append_left earlier).symm ▸ read, same, found⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at read
      cases index : id - tables.length with
      | zero =>
        simp only [index, List.getElem?_cons_zero, Option.some.injEq] at read
        subst table
        simp [ObservesRows, vacant] at found
      | succ n => simp [index] at read
  · rintro ⟨id, table, stored, same, found⟩
    have earlier := (List.getElem?_eq_some_iff.mp stored).1
    exact ⟨id, table, (List.getElem?_append_left earlier).trans stored, same, found⟩

open rwlog_agenda
open alloc.vec (Vec)

/-- Reusing a table, failing to admit one, or installing a vacant producer
all preserve the current observations. The fresh producer's activation
may publish rows in a later scheduler step. -/
theorem register_preserves_observations {Table Index Work Queue : Type}
    (copy : core.marker.Copy rwlog_graph.activation.Demand)
    (entries : registry.TableEntry Table rwlog_graph.activation.Demand) (read : Table → TableRead)
    (entry : RuntimeRegistry.EntryLaws entries (TableRead.demand ∘ read) (fun table => (read table).rows = []))
    (directory : registry.DemandMap Index rwlog_graph.activation.Demand)
    (view : Index → rwlog_graph.activation.Demand → Option Usize)
    (maps : RuntimeRegistry.MapLaws directory view) (build : registry.ActivateWork Work) (purpose : Work → Option Usize)
    (activates : ∀ table, build.activate table ⦃ work => purpose work = some table ⦄)
    (fifo : queue.Fifo Queue (queue.Ticketed Work)) (queueView : Queue → List (queue.Ticketed Work))
    (fifoLaw : RuntimeQueue.FifoAt fifo queueView) (key : rwlog_graph.activation.Demand) (tables : Vec Table)
    (ids : Index) (owed : Usize) (pending : Queue) (ticket : U64)
    (known : RuntimeRegistry.At (view ids) (tables.val.map (TableRead.demand ∘ read)))
    (M : Interp) (names : Nat → Sym) (identify : Usize → GTerm) (arena : Slice Node) :
    registry.demand_active copy entries directory build fifo key tables ids owed pending ticket ⦃ out =>
      ∀ target σ, Observes M names identify arena (out.2.1.val.map read) target σ ↔
        Observes M names identify arena (tables.val.map read) target σ ⦄ := by
  refine WP.spec_mono (RuntimeRegistry.demand_active_spec copy entries (TableRead.demand ∘ read)
    (fun table => (read table).rows = []) entry directory view maps build purpose activates fifo queueView fifoLaw
    key tables ids owed pending ticket known) ?_
  rintro ⟨selected, installed, updated, charged, queued, issued⟩ event target σ
  cases found : view ids key with
  | some table =>
    simp only [RuntimeRegistry.ActivationAt, found] at event
    rw [show installed.val = tables.val from event.2.2.1]
  | none =>
    cases selected with
    | none =>
      simp only [RuntimeRegistry.ActivationAt, found] at event
      rw [show installed.val = tables.val from event.2.1]
    | some table =>
      simp only [RuntimeRegistry.ActivationAt, found] at event
      obtain ⟨fresh, _, vacant, added⟩ := event.2.2.2.1
      rw [show installed.val = tables.val ++ [fresh] from added, List.map_append, List.map_singleton]
      exact observe_register_empty vacant target σ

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

theorem observe_selected {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {id : Nat} {table : TableRead}
    (stored : tables[id]? = some table) (owns : Owns identify tables id (demandOf identify table)) (σ : Assignment) :
    ObservesRows (meaning M arena names) table.rows σ ↔
      Observes M names identify arena tables (demandOf identify table) σ := by
  constructor
  · exact fun found => ⟨id, table, stored, rfl, found⟩
  · rintro ⟨place, retained, read, same, found⟩
    obtain rfl := owns place retained read same
    obtain rfl := Option.some.inj (stored.symm.trans read)
    exact found

/-- The public reader uses the physical table installed for the unkeyed
root, even when restricted instances of that instruction also exist. -/
theorem registered_root_readout {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {root : Nat} {id : Usize} {table : TableRead}
    {directory : rwlog_graph.activation.Demand → Option Usize}
    (registry : RuntimeRegistry.At directory (tables.map TableRead.demand))
    (fits : tables.length ≤ 2^UScalarTy.Usize.numBits) (valid : Usize → Prop)
    (keyAt : ∀ (place : Nat) (entry : TableRead), tables[place]? = some entry →
      Normal entry.demand.key ∧ Grounds valid entry.demand.key)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (stored : tables[id.val]? = some table) (atRoot : table.demand.instruction.val = root)
    (unkeyed : table.demand.key = rwlog_graph.demand.GroundKey.EMPTY) (σ : Assignment) :
    ObservesRows (meaning M arena names) table.rows σ ↔
      Observes M names identify arena tables ⟨root, []⟩ σ := by
  have demand : demandOf identify table = (⟨root, []⟩ : Demand) := by
    simp [demandOf, atRoot, unkeyed, decodeBindings, RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]
  rw [← demand]
  exact observe_selected stored (owns_registered registry fits valid keyAt canonical stored) σ

/-- Publishing changes exactly the selected producer's row observation.
All observations of other demands still read the old table and arena. -/
theorem observe_published {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {id : Nat} {table : TableRead}
    (stored : tables[id]? = some table) (owns : Owns identify tables id (demandOf identify table))
    (new : List NativeAnswer) (target : Demand) (σ : Assignment) :
    Observes M names identify arena (tables.set id {table with rows := new}) target σ ↔
      Updated (Observes M names identify arena tables) (demandOf identify table) new
        (meaning M arena names) target σ := by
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

theorem published_source_step {plan : DecodedPlan} {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} {tables : List TableRead} {id : Nat} {table : TableRead} {new : List NativeAnswer}
    (stored : tables[id]? = some table) (owns : Owns identify tables id (demandOf identify table))
    (checked : PublicationStep plan M (Observes M names identify arena tables)
      (Updated (Observes M names identify arena tables) (demandOf identify table) new
        (meaning M arena names))) :
    PublicationStep plan M (Observes M names identify arena tables)
      (Observes M names identify arena (tables.set id { table with rows := new })) := by
  intro target σ found
  exact checked target σ ((observe_published stored owns new target σ).mp found)

theorem meaning_stable {M : Interp} {names : Nat → Sym}
    {prior later : Slice Node} (extension : RwLogAnswers.PrefixAt prior later)
    {row : NativeAnswer} (captured : Captured prior names row) (σ : Assignment) :
    meaning M prior names row σ ↔ meaning M later names row σ := by
  have capacity : row.width.val ≤ 2^UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
  have same := captured.decode_stable extension row.width.val row.width.val
    (Nat.le_refl _) (Nat.le_refl _) capacity capacity
  unfold meaning
  rw [same]

/-- Growth of an unrelated term DAG preserves the meaning of every
captured row. The table buffers need no copy or revalidation. -/
theorem observe_arena_stable {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {prior later : Slice Node} {tables : List TableRead}
    (extension : RwLogAnswers.PrefixAt prior later)
    (captured : ∀ (id : Nat) (table : TableRead),
      tables[id]? = some table → ∀ row ∈ table.rows, Captured prior names row)
    (target : Demand) (σ : Assignment) :
    Observes M names identify prior tables target σ ↔ Observes M names identify later tables target σ := by
  constructor
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (meaning_stable extension (captured id table read row member) σ).mp valid⟩
  · rintro ⟨id, table, read, same, row, member, valid⟩
    exact ⟨id, table, read, same, row, member, (meaning_stable extension (captured id table read row member) σ).mpr valid⟩

def rootPairs (sorts : Sorts) (nodes : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer) : RwLog.PRel :=
  {pair | ∃ σ : Assignment, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ ObservesRows (meaning sorts.interp nodes names) rows σ}

/-- The public emission range consists of the new root rows. Earlier
emissions retain their meaning as the native arena and instruction tape grow. -/
theorem advance_root_report {State Status : Type} {service : rwlog_agenda.advance.Service State Status}
    {valid : State → Prop} {offered : State → State → Prop} {idle : State → Prop}
    {rows : State → List NativeAnswer} {status : State → Status}
    (runtime : RuntimeAdvance.ServiceAt service valid offered idle rows status)
    {P : Program} {query : Rel} (plan : State → DecodedPlan)
    (compiled : ∀ state, valid state → (plan state).SourceAt P query)
    (arena : State → Slice Node) (tables : State → List TableRead)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (grows : ∀ before after, offered before after → RwLogAnswers.PrefixAt (arena before) (arena after))
    (extendsTape : ∀ before after, offered before after →
      (plan before).nodes.toList <+: (plan after).nodes.toList)
    (captured : ∀ state, valid state → ∀ row ∈ rows state, Captured (arena state) names row)
    (readRoot : ∀ state, valid state → ∀ σ,
      ObservesRows (meaning P.sorts.interp (arena state) names) (rows state) σ ↔
        Observes P.sorts.interp names identify (arena state) (tables state) ⟨(plan state).root, []⟩ σ)
    (publication : ∀ before after, offered before after → PublicationStep (plan after) P.sorts.interp
      (Observes P.sorts.interp names identify (arena before) (tables before))
      (Observes P.sorts.interp names identify (arena after) (tables after)))
    (state : State) (work : Usize) (initial : valid state)
    (initialSupport : SnapshotSupported (plan := plan state) (M := P.sorts.interp)
      (Observes P.sorts.interp names identify (arena state) (tables state))) :
    rwlog_agenda.advance.advance service state work ⦃ (report, final) =>
      let emitted := ((rows final).take report.end.val).drop report.first.val
      valid final ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena final) (tables final)) ∧
      rows final = rows state ++ emitted ∧
      rootPairs P.sorts (arena final) names (rows final) =
        rootPairs P.sorts (arena state) names (rows state) ∪ rootPairs P.sorts (arena final) names emitted ∧
      rootPairs P.sorts (arena final) names (rows final) ⊆ P.pairs query ⦄ := by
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
  have after_run {n : Nat} {prior later : State} (path : RuntimeAdvance.Runs offered n prior later)
      (sound : SnapshotSupported (plan := plan prior) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena prior) (tables prior))) :
      SnapshotSupported (plan := plan later) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena later) (tables later)) := by
    induction path with
    | zero => exact sound
    | snoc _ pulse previous =>
      apply publication_step_preserves _ (publication _ _ pulse)
      intro demand σ available
      obtain ⟨depth, requested, derivation⟩ := previous sound demand σ available
      exact ⟨depth, requested, DecodedPlan.DerivesWithin.extend _ derivation (extendsTape _ _ pulse)⟩
  have finalSupport := after_run run initialSupport
  change valid final ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
    (Observes P.sorts.interp names identify (arena final) (tables final)) ∧
    rows final = rows state ++ ((rows final).take report.end.val).drop report.first.val ∧ _
  rw [emitted]
  refine ⟨healthy, finalSupport, append, ?_, ?_⟩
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
    have finalSource := compiled final healthy
    have sound : Supported (plan final) (plan final).sorts.interp
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
      rw [finalSource.sorts_eq]
      exact fun _ => finalSupport
    exact root_report_sound finalSource sound 0 ⟨σ, left, right, (readRoot final healthy σ).mp observed⟩

end RwLogVerified.RuntimeSnapshot
