import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimePublicationTrace
import RwLogVerified.RuntimeForwardRegistry
import RwLogVerified.RuntimeLayerCursor
import RwLogVerified.RuntimeProbeCompiler
import RwLogVerified.RuntimeKernelSolve
import RwLogVerified.RuntimeDerivedDraft
import RwLogVerified.RuntimeKernelTrace
import RwLogVerified.RuntimePairRegistry
import RwLogVerified.RuntimeScopedRegistry
import RwLogVerified.RuntimeOpenCalls
import RwLogVerified.RuntimeReductionMeaning
import RwLogVerified.RuntimeReductionTrace
import RwLogVerified.RuntimePrimitiveService
import RwLogVerified.RuntimeAdvance
import RwLogVerified.RuntimeQuery
import RwLogVerified.RuntimeRegistry
import RwLogVerified.RuntimeRowArena
import RwLogVerified.RuntimeStart

/-! Observations are indexed by the producer's immutable demand and read
from its retained payload in the query's append-only arena. -/

namespace RwLogVerified.RuntimeSnapshot

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open RuntimePublication (ObservesRows Updated)
open RuntimeProducer (ServiceView)
open RuntimeRowArena (Captured decode meaning)
open RwLogAnswers.JoinAssembly (NativeAnswer Reserves)
open RwLogAnswers.ScopeAssembly (inputRow)
open Runtime.Term (Node)
open RuntimeDemand (Normal Identifies cells decodeBindings)
open RuntimeMetadata (Grounds)

structure TableRead where
  demand : rwlog_graph.activation.Demand
  rows : List NativeAnswer

def demandOf (identify : Usize → GTerm) (table : TableRead) : Demand :=
  ⟨table.demand.instruction.val, decodeBindings identify table.demand.key⟩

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

def registryTables {S Job Reduce Key Effect Error : Type}
    {physical : ServiceView S (RuntimeConsume.Work Job NativeAnswer Reduce Key) Effect Error}
    {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job NativeAnswer Reduce Key))}
    {first allocated : S → U64} {rows : S → List NativeAnswer}
    {storage : RuntimeConsume.StorageAt physical pending}
    (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S) : List TableRead :=
  (dispatch.subscription.tables state).val.map fun table =>
    ⟨dispatch.subscription.demandOf table, dispatch.subscription.rowsOf table⟩

theorem registryDemand {S Job ReductionState Key Effect Error : Type}
    {service : ServiceView S (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
    {pending : S → List (rwlog_agenda.queue.Ticketed (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key))}
    {first allocated : S → U64} {rows : S → List NativeAnswer}
    {storage : RuntimeConsume.StorageAt service pending}
    (dispatch : RuntimeRootDispatch.Readout storage first allocated rows) (state : S) (slot : Usize) :
    RuntimeForwardRegistry.demand dispatch state slot =
      ((registryTables dispatch state)[slot.val]?).map TableRead.demand := by
  simp [RuntimeForwardRegistry.demand, registryTables, List.getElem?_map, Option.map_map, Function.comp_def]

private theorem decoded_key_empty (identify : Usize → GTerm) (key : rwlog_graph.demand.GroundKey) :
    decodeBindings identify key = [] ↔ key = rwlog_graph.demand.GroundKey.EMPTY := by
  obtain ⟨left, right⟩ := key
  cases left <;> cases right <;>
    simp [decodeBindings, RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]

/-- Public rows observe precisely the unrestricted root demand in the
native directory. A refused startup has no such directory entry. -/
theorem registered_root_readout {S Job Reduce Key Effect Error Status : Type}
    {physical : ServiceView S (RuntimeConsume.Work Job NativeAnswer Reduce Key) Effect Error}
    {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job NativeAnswer Reduce Key))}
    {first allocated : S → U64} {rows : S → List NativeAnswer}
    {storage : RuntimeConsume.StorageAt physical pending}
    {dispatch : RuntimeRootDispatch.Readout storage first allocated rows}
    {service : advance.Service S Status} {valid failed closed : S → Prop}
    (query : RuntimeQuery.Readout service dispatch valid failed closed)
    {state : S} (ready : valid state)
    {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : Slice Node} (σ : Assignment) :
    ObservesRows (meaning M arena names) (rows state) σ ↔
      Observes M names identify arena (registryTables dispatch state) ⟨(query.instruction state).val, []⟩ σ := by
  have registered := query.registered state ready
  rw [query.selectedRows state]
  constructor
  · intro found
    cases root : dispatch.root state with
    | none => simp [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root, ObservesRows] at found
    | some id =>
      obtain ⟨table, stored, demand⟩ := registered.selected root
      refine ⟨id.val, ⟨dispatch.subscription.demandOf table, dispatch.subscription.rowsOf table⟩, ?_, ?_, ?_⟩
      · simp [registryTables, List.getElem?_map, stored]
      · simp [demandOf, demand, decoded_key_empty]
      · simpa [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root, stored] using found
  · rintro ⟨place, entry, stored, decoded, found⟩
    rw [registryTables, List.getElem?_map] at stored
    obtain ⟨table, actualAt, projection⟩ := Option.map_eq_some_iff.mp stored
    subst entry
    have instruction : (dispatch.subscription.demandOf table).instruction = query.instruction state :=
      UScalar.eq_of_val_eq (congrArg Demand.pc decoded)
    have key : (dispatch.subscription.demandOf table).key = rwlog_graph.demand.GroundKey.EMPTY :=
      (decoded_key_empty identify _).mp (congrArg Demand.key decoded)
    have demand : dispatch.subscription.demandOf table = ⟨query.instruction state, rwlog_graph.demand.GroundKey.EMPTY⟩ :=
      congrArg₂ rwlog_graph.activation.Demand.mk instruction key
    have placeFits := (List.getElem?_eq_some_iff.mp actualAt).1
    have capacity := (dispatch.subscription.tables state).property
    let slot := Usize.ofNatCore place (by scalar_tac)
    have slotAt : slot.val = place := Usize.ofNatCore_val_eq _
    have lookup := (registered.1 ⟨query.instruction state, rwlog_graph.demand.GroundKey.EMPTY⟩ slot).mpr
      (by simp [List.getElem?_map, slotAt, actualAt, demand])
    have selected := registered.2.symm.trans lookup
    simpa [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, selected, slotAt, actualAt] using found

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

open RuntimeProducer (ServiceView ServiceStep)

/-- The selected native leaf call supplies the row buffers on both sides
of the only retained-row write. -/
def NativePublication {Work Queue : Type} (construct : rwlog_agenda.delivery.DeliveryWork Work)
    (fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work))
    (source : Usize) (closed : Bool) (old next : List NativeAnswer) : Prop :=
  ∃ (leaves : alloc.vec.Vec (Option Usize)) (path : Usize) (rows : alloc.vec.Vec NativeAnswer)
    (readers : Usize) (candidate : NativeAnswer) (debt : rwlog_agenda.Outstanding)
    (waiting : Queue) (ticket : U64)
    (output : core.result.Result rwlog_agenda.delivery.Publication rwlog_agenda.delivery.DeliveryError ×
      alloc.vec.Vec (Option Usize) × alloc.vec.Vec NativeAnswer × rwlog_agenda.Outstanding × Queue × U64),
    rows.val = old ∧ output.2.2.1.val = next ∧
      rwlog_agenda.publication.publish_leaf construct fifo closed leaves path rows readers candidate debt
        source waiting ticket = .ok output

private theorem NativePublication.closed_rows {Work Queue : Type}
    {construct : rwlog_agenda.delivery.DeliveryWork Work}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work)}
    {source : Usize} {old next : List NativeAnswer}
    (commit : NativePublication construct fifo source true old next) : next = old := by
  obtain ⟨leaves, path, rows, readers, candidate, debt, waiting, ticket, output, before, after, ran⟩ := commit
  have unchanged : rwlog_agenda.publication.publish_leaf construct fifo true leaves path rows readers candidate
      debt source waiting ticket ⦃ out => out.2.2.1.val = rows.val ⦄ := by
    rw [RuntimeDeliveryInvariant.publish_leaf_closed, WP.spec_ok]
  rw [ran, WP.spec_ok] at unchanged
  exact after.symm.trans (unchanged.trans before)

/-- The host projects the physical tables across the native offer,
dispatch, retirement, and closure callbacks. Registration and scheduling
keep existing row buffers. A publication identifies its actual leaf call. -/
structure RetainedRun {S Work Effect Error Queue : Type}
    (service : ServiceView S Work Effect Error) (construct : rwlog_agenda.delivery.DeliveryWork Work)
    (fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work))
    (state : Nat → S) (tables : S → List TableRead) (closed : S → Usize → Bool) : Prop where
  dispatched : ∀ before work result after, service.dispatched before work result after →
    ∀ (target : Usize) old, (tables before)[target.val]? = some old →
      ∃ next, (tables after)[target.val]? = some next ∧ next.demand = old.demand ∧
        (next.rows = old.rows ∨ NativePublication construct fifo target (closed before target) old.rows next.rows)
  retired : ∀ before owner remaining after, service.installed before owner remaining after →
    tables after = tables before
  checked : ∀ before owner result after, service.checked before owner result after →
    ∀ (target : Usize), ((tables before)[target.val]?).isSome →
      (tables after)[target.val]? = (tables before)[target.val]?
  occupied : ∀ tick (target : Usize), closed (state tick) target = true →
    ∃ table, (tables (state tick))[target.val]? = some table
  closedPersists : ∀ tick id, closed (state tick) id = true → closed (state (tick + 1)) id = true
  boundary : ∀ tick, tables (state (tick + 1)) = tables (state tick) ∨
    ∃ running work invalid result, tables running = tables (state tick) ∧ closed running = closed (state tick) ∧
      ServiceStep service running work invalid result (state (tick + 1))

/-- The guarded leaf blocks changes to a closed table across the full
service action, including an unsuccessful dispatch or closure callback. -/
theorem RetainedRun.frozen {S Work Effect Error Queue : Type}
    {service : ServiceView S Work Effect Error} {construct : rwlog_agenda.delivery.DeliveryWork Work}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work)}
    {state : Nat → S} {tables : S → List TableRead} {closed : S → Usize → Bool}
    (run : RetainedRun service construct fifo state tables closed)
    (tick : Nat) (target : Usize) (sealed : closed (state tick) target = true) :
    (tables (state (tick + 1)))[target.val]? = (tables (state tick))[target.val]? := by
  rcases run.boundary tick with idle | ⟨running, work, invalid, result, before, bits, ran⟩
  · rw [idle]
  · obtain ⟨old, earlier⟩ := run.occupied tick target sealed
    have atStart : (tables running)[target.val]? = some old := before.symm ▸ earlier
    have closedAt : closed running target = true := bits.symm ▸ sealed
    have dispatch {sent : S} {reply : core.result.Result Effect Error}
        (executed : service.dispatched running work reply sent) :
        (tables sent)[target.val]? = some old := by
      obtain ⟨next, saved, key, rows⟩ := run.dispatched _ _ _ _ executed target old atStart
      have sameRows : next.rows = old.rows := rows.elim id (fun wrote => (closedAt ▸ wrote).closed_rows)
      have same : next = old := by
        cases old
        cases next
        simp_all
      exact saved.trans (congrArg some same)
    rw [earlier]
    cases ran with
    | dispatchFailed executed | unowned _ executed | missingOwner _ executed _ | underflow _ executed _ _ =>
      exact dispatch executed
    | @retired _ sent owner _ remaining retired checked _ _ executed _ _ installed _ checkedAt =>
      have kept := dispatch executed
      have stillStored : (tables retired)[target.val]? = some old := by
        rw [run.retired sent owner remaining retired installed, kept]
      have present : ((tables retired)[target.val]?).isSome := by rw [stillStored]; rfl
      exact (run.checked retired owner checked _ checkedAt target present).trans stillStored

/-- One physical sealed buffer stays available throughout later service. -/
theorem RetainedRun.retained_through {S Work Effect Error Queue : Type}
    {service : ServiceView S Work Effect Error} {construct : rwlog_agenda.delivery.DeliveryWork Work}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work)}
    {state : Nat → S} {tables : S → List TableRead} {closed : S → Usize → Bool}
    (run : RetainedRun service construct fifo state tables closed)
    {first last : Nat} {id : Usize} {table : TableRead} (since : first ≤ last)
    (sealed : closed (state first) id = true) (stored : (tables (state first))[id.val]? = some table) :
    closed (state last) id = true ∧ (tables (state last))[id.val]? = some table := by
  induction since with
  | refl => exact ⟨sealed, stored⟩
  | @step tick _ earlier =>
    exact ⟨run.closedPersists tick id earlier.1, (run.frozen tick id earlier.1).trans earlier.2⟩

/-- The saved relation uses the native retention trace, the stable arena,
and the first sealing callback for each physical producer. -/
structure SealedRun {S Work Effect Error Queue : Type} {plan : DecodedPlan} {M : Interp}
    (service : ServiceView S Work Effect Error) (construct : rwlog_agenda.delivery.DeliveryWork Work)
    (fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work))
    (state : Nat → S) (names : Nat → Sym) (identify : Usize → GTerm)
    (arena : S → Slice Node) (tables : S → List TableRead) (closed : S → Usize → Bool) : Prop where
  retained : RetainedRun service construct fifo state tables closed
  openInitially : ∀ id, closed (state 0) id = false
  arenaAppends : ∀ tick, RwLogAnswers.PrefixAt (arena (state tick)) (arena (state (tick + 1)))
  captured : ∀ tick id table, (tables (state tick))[id.val]? = some table → closed (state tick) id = true →
    ∀ row ∈ table.rows, Captured (arena (state tick)) names row
  unique : ∀ tick (id : Usize) table, (tables (state tick))[id.val]? = some table →
    Owns identify (tables (state tick)) id.val (demandOf identify table)
  newSeal : ∀ tick id table, closed (state tick) id = false → closed (state (tick + 1)) id = true →
    (tables (state (tick + 1)))[id.val]? = some table →
    (∀ source retained, closed (state tick) source = true → (tables (state tick))[source.val]? = some retained →
      Saved (plan := plan) (M := M) (demandOf identify retained)
        (fun _ => Observes M names identify (arena (state tick)) (tables (state tick)))) →
    ∀ depth σ, Allowed plan M (demandOf identify table) depth σ →
      Observes M names identify (arena (state (tick + 1))) (tables (state (tick + 1))) (demandOf identify table) σ

/-- Exactness established at a seal survives later service and arena growth. -/
theorem sealed_tables_saved {S Work Effect Error Queue : Type} {plan : DecodedPlan} {M : Interp}
    {service : ServiceView S Work Effect Error} {construct : rwlog_agenda.delivery.DeliveryWork Work}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work)}
    {state : Nat → S} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : S → Slice Node} {tables : S → List TableRead} {closed : S → Usize → Bool}
    (run : SealedRun (plan := plan) (M := M) service construct fifo state names identify arena tables closed) :
    ∀ tick id table, closed (state tick) id = true → (tables (state tick))[id.val]? = some table →
      Saved (plan := plan) (M := M) (demandOf identify table)
        (fun _ => Observes M names identify (arena (state tick)) (tables (state tick))) := by
  intro tick
  induction tick with
  | zero =>
    intro id table closedNow _
    rw [run.openInitially] at closedNow
    cases closedNow
  | succ tick earlier =>
    intro id table closedNow stored
    cases before : closed (state tick) id with
    | false =>
      exact ⟨0, run.newSeal tick id table before closedNow stored earlier⟩
    | true =>
      have prior := (run.retained.frozen tick id before).symm.trans stored
      obtain ⟨_, saved⟩ := earlier id table before prior
      refine ⟨0, fun depth σ allowed => ?_⟩
      obtain ⟨row, retained, meaningAt⟩ :=
        (observe_selected prior (run.unique tick id table prior) σ).mpr (saved depth σ allowed)
      exact ⟨id.val, table, stored, rfl, row, retained,
        (meaning_stable (run.arenaAppends tick) (run.captured tick id table prior before row retained) σ).mp meaningAt⟩

/-- A controller reading that sealed slot within a dispatch inherits the
boundary's saved relation in its own arena snapshot. -/
theorem SealedRun.saved_at_read {S Work Effect Error Queue : Type} {plan : DecodedPlan} {M : Interp}
    {service : ServiceView S Work Effect Error} {construct : rwlog_agenda.delivery.DeliveryWork Work}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed Work)}
    {state : Nat → S} {names : Nat → Sym} {identify : Usize → GTerm}
    {arena : S → Slice Node} {tables : S → List TableRead} {closed : S → Usize → Bool}
    (run : SealedRun (plan := plan) (M := M) service construct fifo state names identify arena tables closed)
    {tick : Nat} {id : Usize} {table : TableRead} {reader : S}
    (sealed : closed (state tick) id = true) (stored : (tables (state tick))[id.val]? = some table)
    (read : (tables reader)[id.val]? = some table) (extension : RwLogAnswers.PrefixAt (arena (state tick)) (arena reader)) :
    Saved (plan := plan) (M := M) (demandOf identify table)
      (fun _ => Observes M names identify (arena reader) (tables reader)) := by
  obtain ⟨_, exactAt⟩ := sealed_tables_saved run tick id table sealed stored
  refine ⟨0, fun depth σ allowed => ?_⟩
  obtain ⟨row, retained, meaningAt⟩ :=
    (observe_selected stored (run.unique tick id table stored) σ).mpr (exactAt depth σ allowed)
  exact ⟨id.val, table, read, rfl, row, retained,
    (meaning_stable extension (run.captured tick id table stored sealed row retained) σ).mp meaningAt⟩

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

section PublicationDispatch

variable {S Job ReductionState Key Effect Error : Type}
local notation "Work" => RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key

/-- Existing buffers survive these field writes. A new producer may
appear without any retained rows. -/
structure RetainedTables (before after : List TableRead) : Prop where
  retains : ∀ (place : Nat) (entry : TableRead), before[place]? = some entry → after[place]? = some entry
  vacant : ∀ (place : Nat) (entry : TableRead), after[place]? = some entry →
    before[place]? = some entry ∨ entry.rows = []

private theorem RetainedTables.kept {before after : List TableRead} (framed : RetainedTables before after)
    {place : Nat} {entry : TableRead} {row : NativeAnswer}
    (stored : after[place]? = some entry) (member : row ∈ entry.rows) :
    before[place]? = some entry := by
  rcases framed.vacant place entry stored with same | empty
  · exact same
  · simp [empty] at member

/-- Physical registry projections used to track a retained row back
through one scheduler credit. -/
structure PublicationWrites {pump : queue.Pump S Work Effect Error}
    {service : ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List NativeAnswer} {wellFormed failed closed : S → Prop} {invalid : Error}
    (readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid) : Prop where
  offer : ∀ before updated next,
    registryTables readout.rootDispatch (readout.offer.install before updated next) =
      registryTables readout.rootDispatch before
  latch : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    registryTables readout.rootDispatch after = registryTables readout.rootDispatch before
  retire : ∀ before target count after, service.installed before target count after →
    RetainedTables (registryTables readout.rootDispatch before) (registryTables readout.rootDispatch after)
  close : ∀ before target result after, service.checked before target result after →
    RetainedTables (registryTables readout.rootDispatch before) (registryTables readout.rootDispatch after)
  ordinary : ∀ before work result after, (match work with | .Publish _ _ => False | _ => True) →
    service.dispatched before work result after →
    RetainedTables (registryTables readout.rootDispatch before) (registryTables readout.rootDispatch after)
  publish : ∀ before target held result after, service.dispatched before (.Publish target held) result after →
    let prior := registryTables readout.rootDispatch before
    let next := registryTables readout.rootDispatch after
    next.map TableRead.demand = prior.map TableRead.demand ∧
      ∀ place : Nat, place ≠ target.val → (next[place]?).map TableRead.rows = (prior[place]?).map TableRead.rows
  readRows : ∀ state (target : Usize) entry,
    (registryTables readout.rootDispatch state)[target.val]? = some entry →
      (readout.publication.rows state target).val = entry.rows
  advanceRows : ∀ before table path phase row result after,
    readout.publication.events.advance before table path phase row result after →
      (readout.publication.rows after table).val = (readout.publication.rows before table).val
  resumeRows : ∀ before table held result after,
    readout.publication.events.resume before table held result after →
      (readout.publication.rows after table).val = (readout.publication.rows before table).val

/-- The row was retained before the offer or came from the actual held
payload of the ticket at the front of the FIFO. -/
theorem PublicationWrites.row_source {pump : queue.Pump S Work Effect Error}
    {service : ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List NativeAnswer} {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    (writes : PublicationWrites readout) {before after : S}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    {place : Nat} {entry : TableRead} {row : NativeAnswer}
    (stored : (registryTables readout.rootDispatch after)[place]? = some entry) (member : row ∈ entry.rows) :
    ∃ prior, (registryTables readout.rootDispatch before)[place]? = some prior ∧ prior.demand = entry.demand ∧
      (row ∈ prior.rows ∨ ∃ (target : Usize) (held : publication.RowPublication NativeAnswer) (ticket : U64),
        target.val = place ∧ row = held.row ∧
        (⟨ticket, .Publish target held⟩ : queue.Ticketed Work) ∈ pending before) := by
  let tables := registryTables readout.rootDispatch
  obtain ⟨_, head, running, result, serviced, front, offered, _, ran, returned, _, _⟩ := step
  have offerFrame : tables running = tables before := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
    rw [installed]
    exact writes.offer before updated next
  have servicedAt : (tables serviced)[place]? = some entry := by
    cases result with
    | Ok _ => exact returned ▸ stored
    | Err error =>
      obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
      have unchanged : tables after = tables serviced := writes.latch serviced error effect after latched
      rw [← unchanged]
      exact stored
  have dispatchedFrom {sent : S} {reply : core.result.Result Effect Error}
      (dispatched : service.dispatched running head.work reply sent) (read : (tables sent)[place]? = some entry) :
      ∃ prior, (tables before)[place]? = some prior ∧ prior.demand = entry.demand ∧
        (row ∈ prior.rows ∨ ∃ (target : Usize) (held : publication.RowPublication NativeAnswer) (ticket : U64),
          target.val = place ∧ row = held.row ∧
          (⟨ticket, .Publish target held⟩ : queue.Ticketed Work) ∈ pending before) := by
    cases work : head.work with
    | Publish target held =>
      obtain ⟨demands, unchanged⟩ := writes.publish running target held reply sent (work ▸ dispatched)
      change (tables sent).map TableRead.demand = (tables running).map TableRead.demand at demands
      have mapped : ((tables running)[place]?).map TableRead.demand = some entry.demand := by
        rw [← List.getElem?_map, ← demands, List.getElem?_map, read]
        rfl
      obtain ⟨prior, known, key⟩ := Option.map_eq_some_iff.mp mapped
      refine ⟨prior, offerFrame ▸ known, key, ?_⟩
      by_cases selected : target.val = place
      · have afterRows := writes.readRows sent target entry (selected.symm ▸ read)
        have beforeRows := writes.readRows running target prior (selected.symm ▸ known)
        have changed := readout.publicationAgenda.dispatch_rows writes.advanceRows writes.resumeRows (work ▸ dispatched)
        rw [afterRows, beforeRows] at changed
        rcases changed with same | appended
        · exact .inl (same ▸ member)
        · rw [appended, List.mem_append, List.mem_singleton] at member
          rcases member with priorRow | newRow
          · exact .inl priorRow
          · refine .inr ⟨target, held, head.ticket, selected, newRow, ?_⟩
            have ticketAt : head = ⟨head.ticket, .Publish target held⟩ :=
              congrArg (fun work => (⟨head.ticket, work⟩ : queue.Ticketed Work)) work
            rw [front, ← ticketAt]
            exact List.mem_cons_self
      · have other := unchanged place (Ne.symm selected)
        change ((tables sent)[place]?).map TableRead.rows = ((tables running)[place]?).map TableRead.rows at other
        rw [read, known] at other
        exact .inl (Option.some.inj other ▸ member)
    | _ =>
      have previous := (writes.ordinary _ _ _ _ (by simp [work]) dispatched).kept read member
      exact ⟨entry, offerFrame ▸ previous, rfl, .inl member⟩
  cases ran with
  | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
    exact dispatchedFrom actual servicedAt
  | retired _ actual _ _ installed _ closed =>
    have afterRetire := (writes.close _ _ _ _ closed).kept servicedAt member
    have afterDispatch := (writes.retire _ _ _ _ installed).kept afterRetire member
    exact dispatchedFrom actual afterDispatch

/-- Every live registry slot keeps its instruction and ground key
through an offer, dispatch, retirement, closure, and failure latch. -/
theorem PublicationWrites.preservesDemand {pump : queue.Pump S Work Effect Error}
    {service : ServiceView S Work Effect Error}
    {pending : S → List (queue.Ticketed Work)} {first allocated : S → U64}
    {rows : S → List NativeAnswer} {wellFormed failed closed : S → Prop} {invalid : Error}
    {readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    (writes : PublicationWrites readout) {before after : S}
    (step : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (place : Nat) (old : TableRead) (stored : (registryTables readout.rootDispatch before)[place]? = some old) :
    ∃ current, (registryTables readout.rootDispatch after)[place]? = some current ∧ current.demand = old.demand := by
  let tables := registryTables readout.rootDispatch
  obtain ⟨_, head, running, result, serviced, _, offered, _, ran, returned, _, _⟩ := step
  have runningAt : (tables running)[place]? = some old := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
    change (registryTables readout.rootDispatch running)[place]? = some old
    rw [installed, writes.offer before updated next]
    exact stored
  have dispatchedTo {sent : S} {reply : core.result.Result Effect Error}
      (dispatched : service.dispatched running head.work reply sent) :
      ∃ entry, (tables sent)[place]? = some entry ∧ entry.demand = old.demand := by
    cases work : head.work with
    | Publish target held =>
      have kept := (writes.publish running target held reply sent (work ▸ dispatched)).1
      change (tables sent).map TableRead.demand = (tables running).map TableRead.demand at kept
      have read := congrArg (fun demands : List rwlog_graph.activation.Demand => demands[place]?) kept
      simp only [List.getElem?_map, runningAt, Option.map_some] at read
      cases here : (tables sent)[place]? with
      | none => simp [here] at read
      | some current => exact ⟨current, rfl, by simpa [here] using read⟩
    | _ =>
      exact ⟨old, (writes.ordinary _ _ _ _ (by simp [work]) dispatched).retains place old runningAt, rfl⟩
  have servicedDemand : ∃ entry, (tables serviced)[place]? = some entry ∧ entry.demand = old.demand := by
    cases ran with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact dispatchedTo actual
    | retired _ actual _ _ installed _ closed =>
      obtain ⟨entry, read, same⟩ := dispatchedTo actual
      have retired := (writes.retire _ _ _ _ installed).retains place entry read
      exact ⟨entry, (writes.close _ _ _ _ closed).retains place entry retired, same⟩
  cases result with
  | Ok _ => exact returned ▸ servicedDemand
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    have unchanged : tables after = tables serviced := writes.latch serviced error effect after latched
    change ∃ current, (tables after)[place]? = some current ∧ current.demand = old.demand
    rw [unchanged]
    exact servicedDemand

/-- The queued row already has a captured meaning for its physical demand,
and every assignment it represents has a source derivation. -/
def PublicationSupported (plan : DecodedPlan) (M : Interp) (arena : Slice Node)
    (names : Nat → Sym) (identify : Usize → GTerm) (tables : List TableRead)
    (target : Usize) (row : NativeAnswer) : Prop :=
  ∃ entry, tables[target.val]? = some entry ∧ Captured arena names row ∧
    ∀ σ, meaning M arena names row σ → ∃ depth, Allowed plan M (demandOf identify entry) depth σ

def QueuedPublicationsSupported {Job ReductionState Key : Type} (plan : DecodedPlan) (M : Interp)
    (arena : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (tables : List TableRead)
    (queued : List (queue.Ticketed (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key))) : Prop :=
  ∀ (ticket : U64) (target : Usize) (held : publication.RowPublication NativeAnswer),
    (⟨ticket, .Publish target held⟩ : queue.Ticketed _) ∈ queued →
      PublicationSupported plan M arena names identify tables target held.row

/-- Queued resume tickets keep the compiler split selected by their
native local closure callback, at the immutable table demand. -/
def QueuedResumesSupported (plan : DecodedPlan) (M : Interp) (tables : List TableRead)
    (queued : List (queue.Ticketed
      (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key))) : Prop :=
  ∀ (ticket : U64) (target instruction : Usize),
    (⟨ticket, .ResumeActivation target instruction⟩ : queue.Ticketed _) ∈ queued →
    ∃ entry, tables[target.val]? = some entry ∧
      Nonempty (RuntimeOpenCalls.ResumeAt plan M entry.demand.instruction instruction)

end PublicationDispatch

/-- A retained row reaches its destination through an installed choice
reader or a producer backed by the destination's source relation. -/
inductive RetainedRowRoute (plan : DecodedPlan) (M : Interp) (source target : Demand) : Prop where
  | choiceLeft {right : Nat} :
      plan.nodes[target.pc]? = some (.choice source.pc right) → source.key = target.key →
      RetainedRowRoute plan M source target
  | choiceRight {left : Nat} :
      plan.nodes[target.pc]? = some (.choice left source.pc) → source.key = target.key →
      RetainedRowRoute plan M source target
  | replay : source.key = target.key → (∀ σ, BackingAt plan M target source.pc σ) →
      RetainedRowRoute plan M source target

theorem RetainedRowRoute.publication {plan : DecodedPlan} {M : Interp} {source target : Demand}
    (route : RetainedRowRoute plan M source target) {before : Demand → Assignment → Prop}
    {σ : Assignment} (observed : before source σ) : Publication plan M before target σ := by
  have withKey (same : source.key = target.key) : before ⟨source.pc, target.key⟩ σ := by
    cases source
    simp_all
  cases route with
  | choiceLeft instruction same => exact .choiceLeft instruction (withKey same)
  | choiceRight instruction same => exact .choiceRight instruction (withKey same)
  | replay same backing => exact .replay (backing σ) (withKey same)

/-- A choice reader forwards a row from either child of the instruction
that installed it. A resumed choice transports the resulting derivation
back to the original demand. -/
theorem RetainedRowRoute.choice {plan : DecodedPlan} {M : Interp} {identify : Usize → GTerm}
    {source target : TableRead}
    (choice : RuntimeForwardRegistry.ChoiceAt plan M source.demand target.demand) :
    RetainedRowRoute plan M (demandOf identify source) (demandOf identify target) := by
  obtain ⟨sameKey, effective, left, right, selected, child, resolution⟩ := choice
  have key : (demandOf identify source).key = (demandOf identify target).key :=
    congrArg (decodeBindings identify) sameKey
  rcases resolution with same | certificate
  · subst effective
    rcases child with leftChild | rightChild
    · exact .choiceLeft (leftChild.symm ▸ selected) key
    · exact .choiceRight (rightChild.symm ▸ selected) key
  · obtain ⟨resumed⟩ := certificate
    refine .replay key (fun σ depth allowed => resumed.backing _ σ depth ⟨allowed.1, ?_⟩)
    rcases child with leftChild | rightChild
    · exact .choiceLeft selected (leftChild ▸ allowed.2)
    · exact .choiceRight selected (rightChild ▸ allowed.2)

section ProducerSemantics

variable {S Job ReductionState Key Effect Error : Type}
local notation "Work" => RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S
    (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {physical : ServiceView S
    (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
    (RuntimeConsume.Work Job NativeAnswer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List NativeAnswer} {wellFormed failed closed : S → Prop} {invalid : Error}

open RuntimePrimitiveService (PrimitiveOp DraftReceipt PrimitiveSelection)
open RuntimeKernelTrace (activationWork)

/-- The compiler selection and key policy of a primitive stay with its
logical job as partial steps replace the physical ticket. -/
structure PrimitiveKernelSource
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (tables : List TableRead) (target : Usize) (id : U64)
    (job : Job) (enforce : Bool) where
  birth : S
  stamp : U64
  initial : Job
  admitted : RuntimeKernelTrace.Activation readout birth target ⟨stamp, .Kernel target id initial enforce⟩
  owner : rwlog_graph.activation.Demand
  demandAt : readout.activation.demandOf admitted.running target = some owner
  registered : (tables[target.val]?).map TableRead.demand = some owner
  operation : PrimitiveOp
  pattern : Nat → Pat
  selected : PrimitiveSelection plan M owner admitted.resolved operation pattern
  exactJob : readout.activation.PrimitiveKernelAt admitted.running target operation.activation
    ⟨stamp, .Kernel target id initial enforce⟩
  keyPolicy : enforce = !(cells owner.key).isEmpty
  continued : readout.kernel.Continues target id enforce initial job

/-- A rejected key check starts a join with a retained ready candidate.
Its source derivation is independent of the key which the join imposes. -/
structure RestrictedKernelSource
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (nodes : Slice Node) (names : Nat → Sym)
    (tables : List TableRead) (target : Usize) (id : U64) (job : Job) where
  birth : S
  stamp : U64
  initial : Job
  admitted : RuntimeKernelTrace.DerivedAt readout birth ⟨stamp, .Kernel target id initial false⟩
  candidate : NativeAnswer
  returned : ∃ oldJob oldId stepped,
    admitted.work = .Kernel target oldId oldJob true ∧
    readout.kernel.host.step_job admitted.running oldJob = .ok (.Ok (.Ready (some candidate)), stepped)
  owner : rwlog_graph.activation.Demand
  registered : (tables[target.val]?).map TableRead.demand = some owner
  captured : Captured nodes names candidate
  supported : ∀ σ, meaning M nodes names candidate σ → ∃ depth, plan.DerivesWithin M depth owner.instruction.val σ
  continued : readout.kernel.Continues target id false initial job

/-- The frozen pair keeps both captured rows and their source support
until the common solver consumes their assembled draft. -/
structure JoinedKernelSource
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (tables : List TableRead) (target : Usize) (id : U64) (job : Job) where
  birth : S
  stamp : U64
  lhs : NativeAnswer
  rhs : NativeAnswer
  admitted : RuntimeKernelTrace.DerivedAt readout birth ⟨stamp, .Kernel target id (readout.pair.joinJob lhs rhs) false⟩
  owner : rwlog_graph.activation.Demand
  registered : (tables[target.val]?).map TableRead.demand = some owner
  leftCaptured : Captured nodes names lhs
  rightCaptured : Captured nodes names rhs
  supported : ∀ σ, meaning M nodes names lhs σ → meaning M nodes names rhs σ →
    ∃ depth, Allowed plan M (RuntimePairRegistry.decoded identify owner) depth σ
  continued : readout.kernel.Continues target id false (readout.pair.joinJob lhs rhs) job

/-- The installed scope route and its retained row stay with the job
through template assembly and solver continuations. -/
structure ScopedKernelSource
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (tables : List TableRead) (target : Usize) (id : U64) (job : Job) (enforce : Bool) where
  birth : S
  stamp : U64
  initial : Job
  row : NativeAnswer
  route : rwlog_answers.assemble.PortMap
  initialAt : initial = RuntimeScopedRegistry.mappedJob readout.consume row route
  admitted : RuntimeKernelTrace.DerivedAt readout birth ⟨stamp, .Kernel target id initial enforce⟩
  source : rwlog_graph.activation.Demand
  owner : rwlog_graph.activation.Demand
  registered : (tables[target.val]?).map TableRead.demand = some owner
  selected : RuntimeScopedRegistry.RouteAt plan M identify source owner route
  captured : Captured nodes names row
  ordered : row.columns.val.Pairwise (fun lhs rhs => lhs.1.val < rhs.1.val)
  supported : ∀ σ, meaning M nodes names row σ →
    ∃ depth, Allowed plan M (RuntimeScopedRegistry.decodeDemand identify source) depth σ
  keyPolicy : ∀ left right, route = .Transport left right → enforce = !(cells owner.key).isEmpty
  continued : readout.kernel.Continues target id enforce initial job

inductive KernelSource
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (tables : List TableRead) (target : Usize) (id : U64) (job : Job) : Bool → Type where
  | primitive {enforce} : PrimitiveKernelSource readout plan M tables target id job enforce →
      KernelSource readout plan M nodes names identify tables target id job enforce
  | mapped {enforce} : ScopedKernelSource readout plan M nodes names identify tables target id job enforce →
      KernelSource readout plan M nodes names identify tables target id job enforce
  | joined : JoinedKernelSource readout plan M nodes names identify tables target id job →
      KernelSource readout plan M nodes names identify tables target id job false
  | restricted : RestrictedKernelSource readout plan M nodes names tables target id job →
      KernelSource readout plan M nodes names identify tables target id job false

def QueuedKernelSources
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : DecodedPlan) (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (tables : List TableRead) (state : S) : Prop :=
  ∀ (stamp : U64) (target : Usize) (id : U64) (job : Job) (enforce : Bool),
    (⟨stamp, .Kernel target id job enforce⟩ : queue.Ticketed Work) ∈ pending state →
    Nonempty (KernelSource readout plan M nodes names identify tables target id job enforce)

theorem QueuedKernelSources.startup
    {readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid}
    {plan : DecodedPlan} {M : Interp} {nodes : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm} {tables : List TableRead} {state : S}
    {build : Bool} (queued : pending state = RuntimeStart.startupQueue build) :
    QueuedKernelSources readout plan M nodes names identify tables state := by
  intro stamp target id job enforce present
  rw [queued] at present
  cases build <;> simp [RuntimeStart.startupQueue] at present

/-- Native reducer projections and frames for its ground-state cache
and sort cursors. These ports carry no source derivation premises. -/
structure ReductionRuntime
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (sorts : Sorts) (arena : S → Slice Node) (names : Nat → Sym) where
  Buffer : Type
  Poll : Type
  PollError : Type
  Index : Type
  Decoder : Type
  ports : RuntimeReductionMeaning.Ports Buffer Poll PollError Index Decoder
  reducer : RuntimeReductionMeaning.Readout readout.reduction.host ports
  native : reducer.NativeTransfer readout.kernel.reductionState
  cursors : reducer.CursorPorts readout.kernel.reductionState sorts names
  arenaAt : ∀ state, reducer.arena state = arena state
  offer : ∀ before running target job, pump.offer before = .ok (.Ready (.Reduce target job), running) →
    RwLogAnswers.PrefixAt (arena before) (arena running) ∧ cursors.Frame before running
  stable : ∀ before after,
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    cursors.Frame before after
  afterStep : ∀ before after running stepped target job outcome,
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    pump.offer before = .ok (.Ready (.Reduce target job), running) →
    readout.reduction.host.step_reduction running job.state = .ok (outcome, stepped) →
    RwLogAnswers.PrefixAt (arena stepped) (arena after) ∧ cursors.Frame stepped after
  kernelLayout : ∀ before after running stepped target (id : U64) job enforce row,
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    pump.offer before = .ok (.Ready (.Kernel target id job enforce), running) →
    readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped) →
    RwLogAnswers.RowReadback.ColumnsScoped (arena after) names (RwLogAnswers.RowReadback.nativeRecorded row) ∧
    row.visible_width.val ≤ row.width.val
  unitState : ∀ row state, readout.activation.reductionState row = some state →
    state = readout.kernel.reductionState row

/-- A queued reduction retains its source-supported input and the
native representation of that input at the current cursor. -/
def QueuedReductionsSupported
    {readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid}
    {sorts : Sorts} {arena : S → Slice Node} {names : Nat → Sym}
    (runtime : ReductionRuntime readout sorts arena names) (plan : DecodedPlan)
    (identify : Usize → GTerm) (state : S) : Prop :=
  ∀ (stamp : U64) (target : Usize) (job : reduction.ReductionJob ReductionState),
    (⟨stamp, .Reduce target job⟩ : queue.Ticketed Work) ∈ pending state →
    ∃ entry original, (registryTables readout.rootDispatch state)[target.val]? = some entry ∧
      runtime.reducer.CandidateAt runtime.cursors state job.state original ∧
      ∀ σ, meaning sorts.interp (arena state) names original σ →
        ∃ depth, Allowed plan sorts.interp (demandOf identify entry) depth σ

theorem QueuedReductionsSupported.startup
    {readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid}
    {sorts : Sorts} {arena : S → Slice Node} {names : Nat → Sym} {plan : DecodedPlan}
    {identify : Usize → GTerm} {state : S}
    {runtime : ReductionRuntime readout sorts arena names}
    {build : Bool} (queued : pending state = RuntimeStart.startupQueue build) :
    QueuedReductionsSupported runtime plan identify state := by
  intro stamp target job present
  rw [queued] at present
  cases build <;> simp [RuntimeStart.startupQueue] at present

/-- Field projections and source authorizations used by publication
producers. Solver ports describe the queued input and project the
returned handles; the native kernel theorems establish their meaning. -/
structure PublicationSources
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (plan : S → DecodedPlan) (sorts : Sorts) (arena : S → Slice Node) (names : Nat → Sym)
    (identify : Usize → GTerm) : Prop where
  destination : ∀ before after (target : Usize) row, wellFormed before →
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    RuntimePublicationTrace.Born readout before target row →
    ∃ entry, (registryTables readout.rootDispatch before)[target.val]? = some entry
  consumeRows : ∀ state (source : Usize), (readout.consume.read.rows state source).val =
    (((registryTables readout.rootDispatch state)[source.val]?).map TableRead.rows).getD []
  consumeReaders : ∀ state (source : Usize), (readout.consume.read.readers state source).val =
    RuntimeRegistry.readerList readout.rootDispatch.subscription.readersOf
      (readout.rootDispatch.subscription.tables state).val source.val
  orderedRow : ∀ state, wellFormed state → ∀ (place : Nat) (entry : TableRead),
    (registryTables readout.rootDispatch state)[place]? = some entry →
    ∀ row ∈ entry.rows, row.columns.val.Pairwise (fun lhs rhs => lhs.1.val < rhs.1.val)
  transportEnforce : ∀ state source readers debt (target : Usize) owner,
    RuntimeForwardRegistry.demand readout.rootDispatch state target = some owner →
    readout.consume.enforceKey (readout.consume.read.recordDebt
      (readout.consume.read.install state source readers) debt) target = !(cells owner.key).isEmpty
  unitRow : ∀ before running key row, wellFormed before → readout.activation.unitRow running key row →
    ∃ (Space : Type) (native : rwlog_answers.assemble.Reserve Space),
      Reserves native ∧ rwlog_answers.assemble.restriction native key.first key.second = .ok (.Ok row) ∧
      ∀ cell ∈ cells key, Runtime.Term.TermAt (arena before) names 0
        ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)
  activation : ∀ before running (target : Usize) demand resolved prepared,
    wellFormed before →
    pump.offer before = .ok (.Ready (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction), running) →
    readout.activation.demandOf running target = some demand →
    readout.activation.selected running demand resolved prepared →
    ∃ fields : RuntimeActivation.PrepareReadout (plan before) identify,
      (resolved.getD demand.instruction).val < fields.nodes.val.length ∧
      Normal demand.key ∧ Grounds fields.valid demand.key ∧
      rwlog_graph.activation.prepare fields.nodes fields.empty fields.mandatory fields.slots fields.probes
        demand resolved = .ok (.Ok prepared)
  activationDemand : ∀ state (target : Usize),
    readout.activation.demandOf state target =
      ((registryTables readout.rootDispatch state)[target.val]?).map TableRead.demand
  activationEnforce : ∀ state (target : Usize) demand,
    readout.activation.demandOf state target = some demand →
    readout.activation.enforce state target = !(cells demand.key).isEmpty
  kernelTarget : ∀ before running (target : Usize) (id : U64) job enforce,
    wellFormed before → pump.offer before = .ok (.Ready (.Kernel target id job enforce), running) →
    ∃ entry, (registryTables readout.rootDispatch before)[target.val]? = some entry
  kernel : ∀ before after running stepped (target : Usize) (id : U64) job enforce row (entry : TableRead),
    wellFormed before →
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    pump.offer before = .ok (.Ready (.Kernel target id job enforce), running) →
    (registryTables readout.rootDispatch before)[target.val]? = some entry →
    readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped) →
    ∀ (source : KernelSource readout (plan before) sorts.interp (arena before) names identify
      (registryTables readout.rootDispatch before) target id job enforce),
    ∃ (solver : RuntimeKernel.SolverReadout readout.kernel.host sorts.interp) (draft : RwLogAnswers.Draft),
      RuntimeKernel.CapturedDraft solver running job draft ∧
      (∃ term, solver.model.decode (solver.state stepped) row =
          RwLogAnswers.RowReadback.decodeRow term (RwLogAnswers.RowReadback.nativeRecorded row) ∧
          ∀ handle, RuntimeRowArena.InRow row handle →
            Runtime.Term.TermAt (arena stepped) names row.width.val ⟨handle, 0#usize⟩ (term handle)) ∧
      RwLogAnswers.PrefixAt (arena stepped) (arena after) ∧
      (match source with
      | .primitive input =>
        ∃ term, DraftReceipt input.operation term draft ∧
          ∀ id ∈ input.operation.roots, term ⟨id, 0#usize⟩ = input.pattern id.val
      | .mapped input =>
        ∃ (Space : Type) (reserve : rwlog_answers.assemble.Reserve Space) (assembled : RwLogAnswers.JoinAssembly.NativeDraft),
          Reserves reserve ∧ RuntimeDerivedDraft.ScopeReceipt reserve input.row input.route assembled ∧
          draft = RuntimeDerivedDraft.decoded (arena before) names assembled
      | .joined input =>
        ∃ (Space : Type) (reserve : rwlog_answers.assemble.Reserve Space) (assembled : RwLogAnswers.JoinAssembly.NativeDraft),
          Reserves reserve ∧ RuntimeDerivedDraft.JoinReceipt reserve input.lhs input.rhs assembled ∧
          draft = RuntimeDerivedDraft.decoded (arena before) names assembled
      | .restricted input =>
        ∃ (Space : Type) (reserve : rwlog_answers.assemble.Reserve Space) (assembled : RwLogAnswers.JoinAssembly.NativeDraft),
          Reserves reserve ∧ RuntimeDerivedDraft.RestrictionReceipt reserve input.candidate input.owner.key assembled ∧
          draft = RuntimeDerivedDraft.decoded (arena before) names assembled ∧
          ∀ cell ∈ cells input.owner.key, Runtime.Term.TermAt (arena before) names 0
            ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim))
  kernelKey : ∀ before after running stepped retired (target : Usize) (id : U64) job row (entry : TableRead),
    wellFormed before →
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    pump.offer before = .ok (.Ready (.Kernel target id job true), running) →
    (registryTables readout.rootDispatch before)[target.val]? = some entry →
    readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped) →
    readout.kernel.host.retire_kernel stepped = .ok (.Ok (), retired) →
    readout.kernel.view.keyed retired target row = true →
    ∃ (first second : Option Usize),
      rwlog_answers.columns.covers_ground row.columns.deref
        (entry.demand.key.first, first) (entry.demand.key.second, second) = .ok true ∧
      ∀ cell ∈ cells entry.demand.key, Runtime.Term.TermAt (arena after) names 0
        ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)

variable
  {readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid}
  {plan : S → DecodedPlan} {sorts : Sorts} {arena : S → Slice Node}
  {names : Nat → Sym} {identify : Usize → GTerm}

private theorem resumeAtOffer {before after running : S} {target instruction : Usize} {entry : TableRead}
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (offered : pump.offer before = .ok (.Ready (.ResumeActivation target instruction), running))
    (queued : QueuedResumesSupported (plan before) sorts.interp (registryTables readout.rootDispatch before) (pending before))
    (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry) :
    Nonempty (RuntimeOpenCalls.ResumeAt (plan before) sorts.interp entry.demand.instruction instruction) := by
  obtain ⟨ticket, member⟩ := RuntimeResumeTrace.offered_resume step offered
  obtain ⟨old, known, receipt⟩ := queued ticket target instruction member
  have named := Option.some.inj (known.symm.trans stored)
  exact named ▸ receipt

/-- A constructed unit row denotes exactly its physical demand key,
whether the admission publishes it directly or sends it to reduction. -/
private theorem PublicationSources.unit_ready
    (sources : PublicationSources readout plan sorts arena names identify) (writes : PublicationWrites readout)
    {before after running : S} {target : Usize} {demand : rwlog_graph.activation.Demand}
    {resolved : Option Usize} {row : NativeAnswer}
    (ready : wellFormed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (resuming : QueuedResumesSupported (plan before) sorts.interp (registryTables readout.rootDispatch before) (pending before))
    (offered : pump.offer before = .ok (.Ready (activationWork target resolved), running))
    (demandAt : readout.activation.demandOf running target = some demand)
    (selection : readout.activation.selected running demand resolved (.Install .Unit))
    (built : readout.activation.unitRow running demand.key row) :
    ∃ entry, (registryTables readout.rootDispatch before)[target.val]? = some entry ∧
      Captured (arena before) names row ∧
      RwLogAnswers.RowReadback.ColumnsScoped (arena before) names (RwLogAnswers.RowReadback.nativeRecorded row) ∧
      row.visible_width.val ≤ row.width.val ∧
      ∀ σ, meaning sorts.interp (arena before) names row σ →
        ∃ depth, Allowed (plan before) sorts.interp (demandOf identify entry) depth σ := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  have visible := demandAt
  rw [sources.activationDemand, installed, writes.offer before updated next] at visible
  obtain ⟨entry, stored, same⟩ := Option.map_eq_some_iff.mp visible
  obtain ⟨fields, inside, normal, groundKey, ran⟩ :=
    sources.activation before running target demand resolved (.Install .Unit) ready offered demandAt selection
  have selected : (plan before).nodes[(resolved.getD demand.instruction).val]? = some .unit :=
    (fields.selected (M := sorts.interp) inside normal groundKey ran).1
  have backed σ : BackingAt (plan before) sorts.interp (demandOf identify entry)
      (resolved.getD demand.instruction).val σ := by
    cases resolution : resolved with
    | none => exact fun depth allowed => ⟨depth, by simpa [demandOf, same, resolution] using allowed.2⟩
    | some instruction =>
      have resumed := resumeAtOffer step (by simpa [activationWork, resolution] using offered) resuming stored
      obtain ⟨supported⟩ := resumed
      exact supported.backing (demandOf identify entry).key σ
  obtain ⟨_, native, reserves, made, ground⟩ := sources.unitRow before running demand.key row ready built
  obtain ⟨captured, exactMeaning⟩ := RuntimeKeyRestriction.restriction_arena reserves made ground
  have nativeShape := RuntimeKeyRestriction.restriction_spec native reserves demand.key.first demand.key.second
  rw [made, WP.spec_ok] at nativeShape
  have shape := nativeShape row rfl
  have layout : RwLogAnswers.RowReadback.ColumnsScoped (arena before) names
      (RwLogAnswers.RowReadback.nativeRecorded row) := by
    intro slot handle present
    obtain ⟨term, read⟩ := captured handle (.inl ⟨slot, present⟩)
    refine ⟨term, ?_⟩
    change Runtime.Term.TermAt (arena before) names row.visible_width.val ⟨handle, 0#usize⟩ term
    simpa [shape.1, shape.2.1] using read
  refine ⟨entry, stored, captured, layout, by simp [shape.1, shape.2.1], fun σ seen => ?_⟩
  have key : DemandSemantics.Holds (demandOf identify entry).key σ := by
    simpa [demandOf, same] using (exactMeaning sorts.interp σ).mp seen
  obtain ⟨depth, derived⟩ := backed σ 0 ⟨key, .unit selected⟩
  exact ⟨depth, key, derived⟩

/-- Recover source support from the exact solver result, before the
native key gate decides between publication and restriction. -/
theorem PublicationSources.kernel_ready
    (sources : PublicationSources readout plan sorts arena names identify)
    {before after running stepped : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {row : NativeAnswer} {entry : TableRead}
    (ready : wellFormed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (offered : pump.offer before = .ok (.Ready (.Kernel target id job enforce), running))
    (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry)
    (returned : readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped))
    (input : KernelSource readout (plan before) sorts.interp (arena before) names identify
      (registryTables readout.rootDispatch before) target id job enforce) :
    Captured (arena after) names row ∧
      ∀ σ, meaning sorts.interp (arena after) names row σ →
        (∃ depth, (plan before).DerivesWithin sorts.interp depth entry.demand.instruction.val σ) ∧
        (enforce = false → DemandSemantics.Holds (demandOf identify entry).key σ) := by
  obtain ⟨solver, draft, captured, readback, kept, receipt⟩ :=
    sources.kernel before after running stepped target id job enforce row entry ready step offered stored returned input
  obtain ⟨found, exactMeaning⟩ := solver.ready_meaning captured returned names readback kept
  refine ⟨found, fun σ seen => ?_⟩
  have valid := (exactMeaning σ).mp seen
  cases input with
  | mapped input =>
    have registered := input.registered
    rw [stored, Option.map_some] at registered
    have owner := Option.some.inj registered
    obtain ⟨_, _, _, reserves, mapped, same⟩ := receipt
    rw [same] at valid
    have transferred := (mapped.exact reserves input.ordered sorts.interp σ).mp valid
    have derivation := input.selected.derives (fun τ member => by
      obtain ⟨depth, _, supports⟩ := input.supported τ member
      exact ⟨depth, supports⟩) transferred
    refine ⟨owner.symm ▸ derivation, fun skipped => ?_⟩
    have selected := input.selected
    have holds : DemandSemantics.Holds (decodeBindings identify input.owner.key) σ := by
      cases route : input.route with
      | Hide count =>
        rw [route] at selected transferred
        exact selected.hide_key (fun τ member => by
          obtain ⟨_, key, _⟩ := input.supported τ member
          exact key) transferred
      | Transport left right =>
        have empty : cells input.owner.key = [] := by simpa [skipped] using input.keyPolicy left right route
        simp [decodeBindings, empty, DemandSemantics.Holds]
    simpa [demandOf, owner] using holds
  | primitive input =>
    have registered := input.registered
    rw [stored, Option.map_some] at registered
    have owner := Option.some.inj registered
    obtain ⟨_, matched, operands⟩ := receipt
    have atSelected := input.operation.derives (input.selected.activationAt identify (fun _ => True))
      operands ((matched.exact sorts.interp σ).mp valid)
    have supported : ∃ depth, (plan before).DerivesWithin sorts.interp depth input.owner.instruction.val σ := by
      cases chosen : input.admitted.resolved with
      | none => exact ⟨0, by simpa [chosen] using atSelected⟩
      | some instruction =>
        obtain ⟨resume⟩ := input.selected.resumed instruction chosen
        exact resume.backing [] σ 0 ⟨by simp [DemandSemantics.Holds], by simpa [chosen] using atSelected⟩
    refine ⟨owner.symm ▸ supported, fun skipped => ?_⟩
    have empty : cells input.owner.key = [] := by simpa [skipped] using input.keyPolicy
    simp [demandOf, owner, decodeBindings, empty, DemandSemantics.Holds]
  | restricted input =>
    have registered := input.registered
    rw [stored, Option.map_some] at registered
    have owner := Option.some.inj registered
    obtain ⟨_, _, _, reserves, joined, same, ground⟩ := receipt
    rw [same] at valid
    obtain ⟨member, keyed⟩ := (joined.exact reserves input.captured ground sorts.interp σ).mp valid
    exact ⟨owner.symm ▸ input.supported σ member, fun _ => by simpa [demandOf, owner] using keyed⟩
  | joined input =>
    have registered := input.registered
    rw [stored, Option.map_some] at registered
    have owner := Option.some.inj registered
    obtain ⟨_, _, _, reserves, joined, same⟩ := receipt
    rw [same] at valid
    obtain ⟨lhs, rhs⟩ := (joined.exact reserves input.leftCaptured input.rightCaptured sorts.interp σ).mp valid
    obtain ⟨depth, keyed, derives⟩ := input.supported σ lhs rhs
    exact ⟨⟨depth, owner.symm ▸ derives⟩, fun _ => by simpa [demandOf, owner] using keyed⟩

/-- The accepted native key gate gives a fully supported candidate
for either direct publication or reduction. -/
private theorem PublicationSources.kernel_accepted
    (sources : PublicationSources readout plan sorts arena names identify)
    {before after running stepped retired : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {row : NativeAnswer} {entry : TableRead}
    (ready : wellFormed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (offered : pump.offer before = .ok (.Ready (.Kernel target id job enforce), running))
    (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry)
    (returned : readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped))
    (paid : readout.kernel.host.retire_kernel stepped = .ok (.Ok (), retired))
    (accepted : (!enforce || readout.kernel.view.keyed retired target row) = true)
    (input : KernelSource readout (plan before) sorts.interp (arena before) names identify
      (registryTables readout.rootDispatch before) target id job enforce) :
    Captured (arena after) names row ∧
      ∀ σ, meaning sorts.interp (arena after) names row σ →
        ∃ depth, Allowed (plan before) sorts.interp (demandOf identify entry) depth σ := by
  obtain ⟨found, soundCandidate⟩ := sources.kernel_ready ready step offered stored returned input
  refine ⟨found, fun σ seen => ?_⟩
  obtain ⟨⟨depth, derives⟩, unchecked⟩ := soundCandidate σ seen
  refine ⟨depth, ?_, derives⟩
  by_cases checked : enforce = true
  · have keyed : readout.kernel.view.keyed retired target row = true := by simpa [checked] using accepted
    obtain ⟨_, _, covered, grounded⟩ := sources.kernelKey before after running stepped retired target id job row entry
      ready step (by simpa [checked] using offered) stored returned paid keyed
    exact RuntimeKeyRestriction.covers_ground_arena covered grounded seen
  · exact unchecked (Bool.eq_false_of_not_eq_true checked)

private theorem pair_retained {state : S} {table index : Usize} {row : NativeAnswer}
    (read : RuntimePairRegistry.retained readout state table index = some row) :
    ∃ entry, (registryTables readout.rootDispatch state)[table.val]? = some entry ∧ row ∈ entry.rows := by
  obtain ⟨native, found, indexed⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨⟨readout.rootDispatch.subscription.demandOf native, readout.rootDispatch.subscription.rowsOf native⟩,
    by simp [registryTables, List.getElem?_map, found], List.mem_of_getElem? indexed⟩

theorem PublicationSources.kernel_step
    (sources : PublicationSources readout plan sorts arena names identify) (writes : PublicationWrites readout)
    {before after : S}
    (ready : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (earlier : QueuedKernelSources readout (plan before) sorts.interp (arena before) names identify (registryTables readout.rootDispatch before) before)
    (resumes : QueuedResumesSupported (plan before) sorts.interp (registryTables readout.rootDispatch before) (pending before))
    (snapshot : SnapshotSupported (plan := plan before) (M := sorts.interp)
      (Observes sorts.interp names identify (arena before) (registryTables readout.rootDispatch before)))
    (captures : ∀ (place : Nat) (entry : TableRead),
      (registryTables readout.rootDispatch before)[place]? = some entry →
      ∀ row ∈ entry.rows, Captured (arena before) names row)
    (pairPhysical : RuntimePairRegistry.Physical readout)
    (pairWrites : RuntimePairRegistry.PumpWrites readout)
    (pairPorts : RuntimePairRegistry.Supported readout (plan before) sorts.interp identify before)
    (scopedAtOffer : ∀ running (source reader target : Usize) (route : rwlog_answers.assemble.PortMap),
      pump.offer before = .ok (.Ready (.Consume source reader), running) →
      ((RuntimeRegistry.readerList readout.rootDispatch.subscription.readersOf
        (readout.rootDispatch.subscription.tables running).val source.val)[reader.val]?).map delivery.Reader.route =
          some (RuntimePublication.scopedConsumer target route) →
      RuntimeScopedRegistry.InstalledAt readout.rootDispatch.subscription.demandOf
        readout.rootDispatch.subscription.readersOf (readout.rootDispatch.subscription.tables running).val
        (plan before) sorts.interp identify source reader target route)
    (extension : RwLogAnswers.PrefixAt (arena before) (arena after))
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList) :
    QueuedKernelSources readout (plan after) sorts.interp (arena after) names identify (registryTables readout.rootDispatch after) after := by
  intro stamp target id job enforce present
  have carry {oldJob : Job}
      (old : KernelSource readout (plan before) sorts.interp (arena before) names identify (registryTables readout.rootDispatch before) target id oldJob enforce)
      (continued : ∀ initial, readout.kernel.Continues target id enforce initial oldJob →
        readout.kernel.Continues target id enforce initial job) :
      Nonempty (KernelSource readout (plan after) sorts.interp (arena after) names identify (registryTables readout.rootDispatch after) target id job enforce) := by
    cases old with
    | mapped source =>
      obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp source.registered
      obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step target.val previous beforeAt
      have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand =
          some source.owner := by rw [afterAt, Option.map_some, stable, named]
      have supported σ (seen : meaning sorts.interp (arena after) names source.row σ) :
          ∃ depth, Allowed (plan after) sorts.interp (RuntimeScopedRegistry.decodeDemand identify source.source) depth σ := by
        obtain ⟨depth, key, derives⟩ := source.supported σ ((meaning_stable extension source.captured σ).mpr seen)
        exact ⟨depth, key, DecodedPlan.DerivesWithin.extend _ derives tape⟩
      exact ⟨.mapped { source with
        registered := registered
        selected := source.selected.extend tape
        supported := supported
        captured := source.captured.retained extension
        continued := continued source.initial source.continued }⟩
    | primitive source =>
      obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp source.registered
      obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step target.val previous beforeAt
      have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand =
          some source.owner := by rw [afterAt, Option.map_some, stable, named]
      exact ⟨.primitive { source with
        registered := registered
        selected := source.selected.extend tape
        continued := continued source.initial source.continued }⟩
    | restricted source =>
      obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp source.registered
      obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step target.val previous beforeAt
      have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand =
          some source.owner := by rw [afterAt, Option.map_some, stable, named]
      have supported σ (seen : meaning sorts.interp (arena after) names source.candidate σ) :
          ∃ depth, (plan after).DerivesWithin sorts.interp depth source.owner.instruction.val σ := by
        obtain ⟨depth, derives⟩ := source.supported σ ((meaning_stable extension source.captured σ).mpr seen)
        exact ⟨depth, DecodedPlan.DerivesWithin.extend _ derives tape⟩
      exact ⟨.restricted { source with
        registered := registered
        supported := supported
        captured := source.captured.retained extension
        continued := continued source.initial source.continued }⟩
    | joined source =>
      obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp source.registered
      obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step target.val previous beforeAt
      have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand =
          some source.owner := by rw [afterAt, Option.map_some, stable, named]
      have supported σ (lhs : meaning sorts.interp (arena after) names source.lhs σ)
          (rhs : meaning sorts.interp (arena after) names source.rhs σ) :
          ∃ depth, Allowed (plan after) sorts.interp (RuntimePairRegistry.decoded identify source.owner) depth σ := by
        obtain ⟨depth, key, derives⟩ := source.supported σ
          ((meaning_stable extension source.leftCaptured σ).mpr lhs)
          ((meaning_stable extension source.rightCaptured σ).mpr rhs)
        exact ⟨depth, key, DecodedPlan.DerivesWithin.extend _ derives tape⟩
      exact ⟨.joined { source with
        registered := registered
        supported := supported
        leftCaptured := source.leftCaptured.retained extension
        rightCaptured := source.rightCaptured.retained extension
        continued := continued _ source.continued }⟩
  let ticket : queue.Ticketed Work := ⟨stamp, .Kernel target id job enforce⟩
  have delta := RuntimeKernelTrace.step (readout := readout) ready step
  rcases delta ticket present with prior | fresh
  · obtain ⟨source⟩ := earlier stamp target id job enforce prior
    exact carry source (fun _ history => history)
  · have tagged : RuntimeConsume.IsKernelTicket ticket := ⟨target, id, job, enforce, rfl⟩
    have classified := fresh tagged
    change RuntimeKernelTrace.Born readout before ⟨stamp, .Kernel target id job enforce⟩ at classified
    cases classified with
    | derived source =>
      obtain ⟨running, oldStamp, work, queued, offered, origin⟩ := source
      cases origin with
      | @delivered source reader _ received =>
        let native := readout.rootDispatch.subscription
        have readerRead := sources.consumeReaders running source
        have scopedRoute : ∃ (target : Usize) (route : rwlog_answers.assemble.PortMap),
            ((RuntimeRegistry.readerList native.readersOf (native.tables running).val source.val)[reader.val]?).map
              delivery.Reader.route = some (RuntimePublication.scopedConsumer target route) := by
          obtain ⟨delivered, _, _, payload, issued⟩ := received
          have found := payload.2.2.1
          rw [readerRead] at found
          cases routed : delivered.route <;> try (simp [routed] at issued; done)
          case Transport target left right =>
            exact ⟨target, .Transport left right, by simpa [routed, RuntimePublication.scopedConsumer] using found⟩
          case Hide target count =>
            exact ⟨target, .Hide count, by simpa [routed, RuntimePublication.scopedConsumer] using found⟩
        obtain ⟨ownerSlot, route, readerAt⟩ := scopedRoute
        have installed := scopedAtOffer running source reader ownerSlot route offered readerAt
        have rowRead : (readout.consume.read.rows running source).val =
            (((native.tables running).val[source.val]?).map native.rowsOf).getD [] := by
          rw [sources.consumeRows]
          simp only [native, registryTables, List.getElem?_map, Option.map_map]
          rfl
        obtain ⟨child, owner, held, delivered, updated, heldAt, namedChild, ownerAt, retained, selected, _, issued⟩ :=
          installed.consume_kernel readerRead rowRead received
        simp only [queue.Ticketed.mk.injEq, producer.Work.Kernel.injEq] at issued
        obtain ⟨_, address, _, jobAt, flag⟩ := issued
        subst target
        have keyed left right (routed : route = .Transport left right) :
            enforce = !(cells owner.key).isEmpty := by
          simp only [routed, RuntimeScopedRegistry.mappedEnforce] at flag
          exact flag.trans (sources.transportEnforce running source updated delivered.consumed.debt ownerSlot owner ownerAt)
        obtain ⟨updatedQueue, next, atOffer⟩ := readout.offer.installs offered
        have frame : registryTables readout.rootDispatch running = registryTables readout.rootDispatch before := by
          rw [atOffer]
          exact writes.offer before updatedQueue next
        have targetBefore : ((registryTables readout.rootDispatch before)[ownerSlot.val]?).map TableRead.demand = some owner := by
          rw [← frame, ← registryDemand]
          exact ownerAt
        obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp targetBefore
        obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step ownerSlot.val previous beforeAt
        have registered : ((registryTables readout.rootDispatch after)[ownerSlot.val]?).map TableRead.demand =
            some owner := by rw [afterAt, Option.map_some, stable, named]
        let entry : TableRead := ⟨native.demandOf held, native.rowsOf held⟩
        have storedRow : (registryTables readout.rootDispatch before)[source.val]? = some entry := by
          rw [← frame]
          simp [registryTables, List.getElem?_map, native, heldAt, entry]
        have member : delivered.row ∈ entry.rows := List.mem_of_getElem? retained
        have frozen := captures source.val entry storedRow delivered.row member
        have supported σ (seen : meaning sorts.interp (arena after) names delivered.row σ) :
            ∃ depth, Allowed (plan after) sorts.interp (RuntimeScopedRegistry.decodeDemand identify child) depth σ := by
          obtain ⟨depth, key, derives⟩ := snapshot (RuntimeScopedRegistry.decodeDemand identify child) σ ⟨source.val, entry, storedRow,
            congrArg (RuntimeScopedRegistry.decodeDemand identify) namedChild,
            delivered.row, member, (meaning_stable extension frozen σ).mpr seen⟩
          exact ⟨depth, key, DecodedPlan.DerivesWithin.extend _ derives tape⟩
        exact ⟨.mapped ⟨before, stamp, job, delivered.row, route, jobAt,
          ⟨running, oldStamp, _, queued, offered, .delivered received⟩, child, owner, registered,
          selected.extend tape, frozen.retained extension,
          sources.orderedRow before ready.1 source.val entry storedRow _ member, supported, keyed, .start⟩⟩
      | @joined work _ matched =>
        have active := pairWrites.running readout offered pairPorts
        obtain ⟨left, right, _, lhs, rhs, _, ports, leftRow, rightRow, admitted⟩ :=
          RuntimePairRegistry.retained_of_kernel_origin readout pairPhysical active matched
        simp only [queue.Ticketed.mk.injEq, producer.Work.Kernel.injEq] at admitted
        obtain ⟨_, address, _, jobAt, flag⟩ := admitted
        subst target job enforce
        obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
        have frame : registryTables readout.rootDispatch running = registryTables readout.rootDispatch before := by
          rw [installed]
          exact writes.offer before updated next
        obtain ⟨owner, leftDemand, rightDemand, ownerAt, nameLeft, nameRight, both⟩ := ports
        obtain ⟨lhsEntry, leftAt, inLeft⟩ := pair_retained leftRow
        obtain ⟨rhsEntry, rightAt, inRight⟩ := pair_retained rightRow
        rw [registryDemand, leftAt, Option.map_some] at nameLeft
        rw [registryDemand, rightAt, Option.map_some] at nameRight
        rw [registryDemand, frame] at ownerAt
        obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp ownerAt
        obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step work.arrival.target.val previous beforeAt
        have registered : ((registryTables readout.rootDispatch after)[work.arrival.target.val]?).map TableRead.demand =
            some owner := by rw [afterAt, Option.map_some, stable, named]
        rw [frame] at leftAt rightAt
        have keptLeft := captures left.source.val lhsEntry leftAt lhs inLeft
        have keptRight := captures right.source.val rhsEntry rightAt rhs inRight
        have supported σ (leftSeen : meaning sorts.interp (arena after) names lhs σ)
            (rightSeen : meaning sorts.interp (arena after) names rhs σ) :
            ∃ depth, Allowed (plan after) sorts.interp (RuntimePairRegistry.decoded identify owner) depth σ := by
          let observes := Observes sorts.interp names identify (arena before) (registryTables readout.rootDispatch before)
          have lhsAt : observes (RuntimePairRegistry.decoded identify leftDemand) σ :=
            ⟨left.source.val, lhsEntry, leftAt, by simp [demandOf, RuntimePairRegistry.decoded, Option.some.inj nameLeft],
              lhs, inLeft, (meaning_stable extension keptLeft σ).mpr leftSeen⟩
          have rhsAt : observes (RuntimePairRegistry.decoded identify rightDemand) σ :=
            ⟨right.source.val, rhsEntry, rightAt, by simp [demandOf, RuntimePairRegistry.decoded, Option.some.inj nameRight],
              rhs, inRight, (meaning_stable extension keptRight σ).mpr rightSeen⟩
          obtain ⟨depth, keyed, derives⟩ := publication_supported snapshot (both.publication lhsAt rhsAt)
          exact ⟨depth, keyed, DecodedPlan.DerivesWithin.extend _ derives tape⟩
        exact ⟨.joined ⟨before, stamp, lhs, rhs, ⟨running, oldStamp, _, queued, offered, .joined matched⟩,
          owner, registered, keptLeft.retained extension, keptRight.retained extension, supported, .start⟩⟩
      | @restricted stepped retired sent table oldId oldJob candidate returned paid keyed started =>
        obtain ⟨entry, stored⟩ := sources.kernelTarget before running target oldId oldJob true ready.1 offered
        obtain ⟨old⟩ := earlier oldStamp target oldId oldJob true queued
        obtain ⟨captured, sound⟩ := sources.kernel_ready ready.1 step offered stored returned old
        obtain ⟨current, currentAt, same⟩ := writes.preservesDemand step target.val entry stored
        have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand =
            some entry.demand := by rw [currentAt, Option.map_some, same]
        have supported σ (seen : meaning sorts.interp (arena after) names candidate σ) :
            ∃ depth, (plan after).DerivesWithin sorts.interp depth entry.demand.instruction.val σ := by
          obtain ⟨depth, derives⟩ := (sound σ seen).1
          exact ⟨depth, DecodedPlan.DerivesWithin.extend _ derives tape⟩
        exact ⟨.restricted
          ⟨before, allocated retired, readout.kernel.restrictJob retired target candidate,
            ⟨running, oldStamp, _, queued, offered, .restricted returned paid keyed started⟩,
            candidate, ⟨oldJob, oldId, stepped, rfl, returned⟩, entry.demand, registered, captured, supported, .start⟩⟩
    | continued previous advanced queued =>
      obtain ⟨source⟩ := earlier _ target id _ enforce previous
      exact carry source (fun _ history => .pause history advanced queued)
    | @activation installed _ admitted =>
      obtain ⟨owner, op, ownerAt, selected, exactJob⟩ := admitted.selected.primitive
      let keyFlag (entry : queue.Ticketed Work) :=
        match entry.work with | .Kernel _ _ _ flag => flag | _ => false
      have same : target = installed ∧ enforce = readout.activation.enforce admitted.running installed := by
        cases op <;>
          exact ⟨Option.some.inj (congrArg (fun (entry : queue.Ticketed Work) =>
            RuntimeProducer.workOwner entry.work) exactJob), congrArg keyFlag exactJob⟩
      obtain ⟨address, check⟩ := same
      subst installed
      obtain ⟨updated, next, installed⟩ := readout.offer.installs admitted.offered
      have frame : registryTables readout.rootDispatch admitted.running = registryTables readout.rootDispatch before := by
        rw [installed]
        exact writes.offer before updated next
      have ownerBefore := ownerAt
      rw [sources.activationDemand, frame] at ownerBefore
      obtain ⟨previous, beforeAt, named⟩ := Option.map_eq_some_iff.mp ownerBefore
      obtain ⟨current, afterAt, stable⟩ := writes.preservesDemand step target.val previous beforeAt
      obtain ⟨fields, inside, normal, ground, prepared⟩ := sources.activation before admitted.running
        target owner admitted.resolved (.Install op.activation) ready.1 admitted.offered ownerAt selected
      have resumed instruction (chosen : admitted.resolved = some instruction) :
          Nonempty (RuntimeOpenCalls.ResumeAt (plan before) sorts.interp owner.instruction instruction) := by
        have offer := admitted.offered
        rw [chosen] at offer
        simpa [← named] using resumeAtOffer step offer resumes beforeAt
      have selection := PrimitiveSelection.of_prepared fields inside normal ground prepared resumed
      have registered : ((registryTables readout.rootDispatch after)[target.val]?).map TableRead.demand = some owner := by
        rw [afterAt, Option.map_some, stable, named]
      exact ⟨.primitive ⟨before, stamp, job, admitted, owner, ownerAt, registered, op, fields.pattern,
        selection.extend tape, exactJob, check.trans (sources.activationEnforce _ _ _ ownerAt), .start⟩⟩

/-- Preserve an original candidate and its source support through every
native reduction admission and pending return. -/
theorem PublicationSources.reduction_step
    (sources : PublicationSources readout plan sorts arena names identify) (writes : PublicationWrites readout)
    (runtime : ReductionRuntime readout sorts arena names) {before after : S}
    (ready : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (kernels : QueuedKernelSources readout (plan before) sorts.interp (arena before) names identify
      (registryTables readout.rootDispatch before) before)
    (resumes : QueuedResumesSupported (plan before) sorts.interp (registryTables readout.rootDispatch before) (pending before))
    (earlier : QueuedReductionsSupported runtime (plan before) identify before)
    (extension : RwLogAnswers.PrefixAt (arena before) (arena after))
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList) :
    QueuedReductionsSupported runtime (plan after) identify after := by
  intro stamp target job present
  have preserved : RwLogAnswers.PrefixAt (runtime.reducer.arena before) (runtime.reducer.arena after) := by
    simpa only [runtime.arenaAt] using extension
  have finish {entry : TableRead} {candidate : NativeAnswer}
      (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry)
      (represented : runtime.reducer.CandidateAt runtime.cursors after job.state candidate)
      (sound : ∀ σ, meaning sorts.interp (arena after) names candidate σ →
        ∃ depth, Allowed (plan before) sorts.interp (demandOf identify entry) depth σ) :
      ∃ found original, (registryTables readout.rootDispatch after)[target.val]? = some found ∧
        runtime.reducer.CandidateAt runtime.cursors after job.state original ∧
        ∀ σ, meaning sorts.interp (arena after) names original σ →
          ∃ depth, Allowed (plan after) sorts.interp (demandOf identify found) depth σ := by
    obtain ⟨found, registered, same⟩ := writes.preservesDemand step target.val entry stored
    refine ⟨found, candidate, registered, represented, fun σ seen => ?_⟩
    have sameDemand : demandOf identify found = demandOf identify entry := by simp [demandOf, same]
    obtain ⟨depth, key, derives⟩ := sound σ seen
    rw [sameDemand]
    exact ⟨depth, key, DecodedPlan.DerivesWithin.extend _ derives tape⟩
  have carry {entry : TableRead} {candidate : NativeAnswer}
      (captured : Captured (arena before) names candidate)
      (sound : ∀ σ, meaning sorts.interp (arena before) names candidate σ →
        ∃ depth, Allowed (plan before) sorts.interp (demandOf identify entry) depth σ) :
      ∀ σ, meaning sorts.interp (arena after) names candidate σ →
        ∃ depth, Allowed (plan before) sorts.interp (demandOf identify entry) depth σ :=
    fun σ seen => sound σ ((meaning_stable extension captured σ).mpr seen)
  let ticket : queue.Ticketed Work := ⟨stamp, .Reduce target job⟩
  have delta := RuntimeReductionTrace.step (readout := readout) ready step
  rcases delta ticket present with retained | fresh
  · obtain ⟨entry, candidate, stored, represented, supported⟩ := earlier stamp target job retained
    have captured : Captured (arena before) names candidate := by
      simpa only [runtime.arenaAt] using represented.captured
    exact finish stored (represented.carry preserved (runtime.stable before after step)) (carry captured supported)
  · have reduced : RuntimeConsume.IsReductionTicket ticket := ⟨target, job, rfl⟩
    have born := fresh reduced
    change RuntimeReductionTrace.Born readout before ⟨stamp, .Reduce target job⟩ at born
    cases born with
    | @kernel running posted owner oldStamp id oldJob enforce _ queued offered origin =>
      obtain ⟨stepped, retired, candidate, returned, paid, accepted, _, _, named, _⟩ := origin
      simp only [queue.Ticketed.mk.injEq, producer.Work.Reduce.injEq] at named
      obtain ⟨_, same, rfl⟩ := named
      subst owner
      obtain ⟨entry, stored⟩ := sources.kernelTarget before running target id oldJob enforce ready.1 offered
      obtain ⟨input⟩ := kernels oldStamp target id oldJob enforce queued
      obtain ⟨captured, supported⟩ := sources.kernel_accepted ready.1 step offered stored returned paid accepted input
      obtain ⟨columns, fits⟩ := runtime.kernelLayout before after running stepped target id oldJob enforce candidate step offered returned
      have initialized := RuntimeReductionMeaning.Readout.CandidateAt.initialize (state := after) runtime.cursors runtime.native
        (by simpa only [runtime.arenaAt] using captured) (by simpa only [runtime.arenaAt] using columns) fits
      exact finish stored initialized supported
    | @activation running owner resolved _ offered origin =>
      obtain ⟨demand, candidate, state, _, demandAt, selected, built, chosen, _, named, _⟩ := origin
      simp only [queue.Ticketed.mk.injEq, producer.Work.Reduce.injEq] at named
      obtain ⟨_, same, rfl⟩ := named
      subst owner
      obtain ⟨entry, stored, captured, columns, fits, supported⟩ :=
        sources.unit_ready writes ready.1 step resumes offered demandAt selected built
      have initialized := RuntimeReductionMeaning.Readout.CandidateAt.initialize (state := before) runtime.cursors runtime.native
        (by simpa only [runtime.arenaAt] using captured) (by simpa only [runtime.arenaAt] using columns) fits
      have carried := initialized.carry preserved (runtime.stable before after step)
      have sameState := runtime.unitState candidate state chosen
      subst state
      exact finish stored carried (carry captured supported)
    | @resumed running posted owner oldStamp previous _ queued offered origin =>
      obtain ⟨stepped, next, _, advanced, _, _, named, _⟩ := origin
      simp only [queue.Ticketed.mk.injEq, producer.Work.Reduce.injEq] at named
      obtain ⟨_, same, rfl⟩ := named
      subst owner
      obtain ⟨entry, candidate, stored, represented, supported⟩ := earlier oldStamp target previous queued
      obtain ⟨offerArena, offerFrame⟩ := runtime.offer before running target previous offered
      have atOffer := represented.carry (by simpa only [runtime.arenaAt] using offerArena) offerFrame
      have nextAt := atOffer.pending runtime.native advanced
      obtain ⟨afterArena, afterFrame⟩ := runtime.afterStep before after running stepped target previous _ step offered advanced
      have carried := nextAt.carry (by simpa only [runtime.arenaAt] using afterArena) afterFrame
      have captured : Captured (arena before) names candidate := by simpa only [runtime.arenaAt] using represented.captured
      exact finish stored carried (carry captured supported)

/-- Interpret a newly queued publication using the native work item that
produced it and the previously supported rows or solver inputs. -/
theorem PublicationSources.supported
    (sources : PublicationSources readout plan sorts arena names identify) (writes : PublicationWrites readout)
    (runtime : ReductionRuntime readout sorts arena names)
    {before after : S} {target : Usize} {row : NativeAnswer}
    (ready : wellFormed before)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state)
      pending rows before after)
    (born : RuntimePublicationTrace.Born readout before target row)
    (captured : ∀ (place : Nat) (entry : TableRead),
      (registryTables readout.rootDispatch before)[place]? = some entry →
      ∀ saved ∈ entry.rows, Captured (arena before) names saved)
    (prior : SnapshotSupported (plan := plan before) (M := sorts.interp)
      (Observes sorts.interp names identify (arena before) (registryTables readout.rootDispatch before)))
    (forwarding : ∀ running (source reader : Usize),
      pump.offer before = .ok (.Ready (.Consume source reader), running) →
      RuntimeForwardRegistry.Supported readout.rootDispatch (plan before) sorts.interp running)
    (resuming : QueuedResumesSupported (plan before) sorts.interp
      (registryTables readout.rootDispatch before) (pending before))
    (kernels : QueuedKernelSources readout (plan before) sorts.interp (arena before) names identify
      (registryTables readout.rootDispatch before) before)
    (reductions : QueuedReductionsSupported runtime (plan before) identify before)
    (copyLayer : ∀ running (input : RuntimeRootDispatch.LayerInput) (entry : TableRead),
      pump.offer before = .ok (.Ready (.CopyCompletion target), running) →
      readout.rootDispatch.root running = some target →
      readout.rootDispatch.layerInput running = some input →
      (registryTables readout.rootDispatch before)[target.val]? = some entry →
      Nonempty (GraphCompletionLayers.LiveLayerAt (plan before) sorts.interp entry.demand.instruction
        (readout.rootDispatch.tape running).val input.cursor))
    (extension : RwLogAnswers.PrefixAt (arena before) (arena after))
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList)
    (keeps : ∀ (place : Usize) (entry : TableRead),
      (registryTables readout.rootDispatch before)[place.val]? = some entry →
      ∃ current, (registryTables readout.rootDispatch after)[place.val]? = some current ∧
        current.demand = entry.demand) :
    PublicationSupported (plan after) sorts.interp (arena after) names identify
      (registryTables readout.rootDispatch after) target row := by
  obtain ⟨old, oldAt⟩ := sources.destination before after target row ready step born
  obtain ⟨current, currentAt, sameDemand⟩ := keeps target old oldAt
  obtain ⟨head, running, front, offered, origin⟩ := born
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  have frame : registryTables readout.rootDispatch running = registryTables readout.rootDispatch before := by
    rw [installed]
    exact writes.offer before updated next
  let sound := fun state => ∀ σ, meaning sorts.interp (arena state) names row σ →
    ∃ depth, Allowed (plan before) sorts.interp (demandOf identify old) depth σ
  have carry (found : Captured (arena before) names row) (valid : sound before) :
      Captured (arena after) names row ∧ sound after :=
    ⟨found.retained extension, fun σ seen => valid σ ((meaning_stable extension found σ).mpr seen)⟩
  have retained (source : Usize) (entry : TableRead)
      (stored : (registryTables readout.rootDispatch before)[source.val]? = some entry)
      (member : row ∈ entry.rows)
      (route : RetainedRowRoute (plan before) sorts.interp (demandOf identify entry) (demandOf identify old)) :
      Captured (arena after) names row ∧ sound after := by
    apply carry (captured source.val entry stored row member)
    intro σ seen
    apply publication_supported prior
    exact route.publication ⟨source.val, entry, stored, rfl, row, member, seen⟩
  have unit {resolved : Option Usize}
      (offered : pump.offer before = .ok (.Ready (activationWork target resolved), running))
      (origin : readout.activation.PublicationOrigin running target resolved target row) :
      Captured (arena after) names row ∧ sound after := by
    obtain ⟨_, _, demandAt, selected, built, _⟩ := origin
    obtain ⟨entry, stored, found, _, _, supported⟩ :=
      sources.unit_ready writes ready step resuming offered demandAt selected built
    have same := Option.some.inj (stored.symm.trans oldAt)
    subst entry
    exact carry found supported
  have payload : Captured (arena after) names row ∧ sound after := by
    cases work : head.work <;> rw [work] at offered <;> simp only [RuntimePublicationTrace.Produced, work] at origin
    case Activate owner =>
      have same := origin.1
      subst owner
      exact unit (resolved := none) offered origin
    case ResumeActivation owner instruction =>
      have same := origin.1
      subst owner
      exact unit (resolved := some instruction) offered origin
    case Kernel owner id job enforce =>
      have same := origin.1
      subst owner
      have present : (⟨head.ticket, .Kernel target id job enforce⟩ : queue.Ticketed Work) ∈ pending before := by
        have named : head = (⟨head.ticket, .Kernel target id job enforce⟩ : queue.Ticketed Work) :=
          congrArg (fun task => (⟨head.ticket, task⟩ : queue.Ticketed Work)) work
        rw [front, ← named]
        exact List.mem_cons_self
      obtain ⟨source⟩ := kernels head.ticket target id job enforce present
      obtain ⟨_, _, stepped, retired, produced, paid, accepted⟩ := origin
      exact sources.kernel_accepted ready step offered oldAt produced paid accepted source
    case Reduce owner job =>
      obtain ⟨same, stepped, actual⟩ := origin
      subst owner
      have present : (⟨head.ticket, .Reduce target job⟩ : queue.Ticketed Work) ∈ pending before := by
        have named : head = (⟨head.ticket, .Reduce target job⟩ : queue.Ticketed Work) :=
          congrArg (fun task => (⟨head.ticket, task⟩ : queue.Ticketed Work)) work
        rw [front, ← named]
        exact List.mem_cons_self
      obtain ⟨entry, candidate, stored, represented, soundInput⟩ := reductions head.ticket target job present
      have named := Option.some.inj (stored.symm.trans oldAt)
      subst entry
      obtain ⟨offerArena, offerFrame⟩ := runtime.offer before running target job offered
      have live := represented.carry (by simpa only [runtime.arenaAt] using offerArena) offerFrame
      obtain ⟨retained, _⟩ := runtime.afterStep before after running stepped target job _ step offered actual
      have reduced := live.ready_retained_exact runtime.native actual (by simpa only [runtime.arenaAt] using retained)
      rw [runtime.arenaAt] at reduced
      have inputRow : Captured (arena before) names candidate := by simpa only [runtime.arenaAt] using represented.captured
      exact ⟨reduced.1, fun σ seen => soundInput σ
        ((meaning_stable extension inputRow σ).mpr ((reduced.2 σ).mp seen))⟩
    case Consume source reader =>
      obtain ⟨index, rowAt, route⟩ := origin.retained
      rw [sources.consumeRows, frame] at rowAt
      have forward := congrArg RuntimeForwardRegistry.forwardTarget route
      change RuntimeForwardRegistry.forwardTarget ((readout.consume.read.readers running source).val[reader.val]?.map
        delivery.Reader.route) = some target at forward
      rw [sources.consumeReaders] at forward
      have installedReader : RuntimeForwardRegistry.route readout.rootDispatch running source reader = some target := by
        unfold RuntimeForwardRegistry.route RuntimeRegistry.forwardSlot RuntimeRegistry.projectedSlot
        cases stored : ((RuntimeRegistry.readerList readout.rootDispatch.subscription.readersOf
          (readout.rootDispatch.subscription.tables running).val source.val)[reader.val]?) <;>
          rw [stored] at forward <;> exact forward
      cases stored : (registryTables readout.rootDispatch before)[source.val]? with
      | none => simp [stored] at rowAt
      | some entry =>
        have member : row ∈ entry.rows := List.mem_of_getElem? (by simpa [stored] using rowAt)
        obtain ⟨src, dst, sourceDemand, targetDemand, choice⟩ :=
          forwarding running source reader offered source reader target installedReader
        rw [registryDemand, frame, stored, Option.map_some] at sourceDemand
        rw [registryDemand, frame, oldAt, Option.map_some] at targetDemand
        obtain rfl := (Option.some.inj sourceDemand).symm
        obtain rfl := (Option.some.inj targetDemand).symm
        exact retained source entry stored member (.choice choice)
    case CopyCompletion owner =>
      obtain ⟨same, source, index, limit, native, _, _, stored, selected, rooted, admitted⟩ := origin
      subst owner
      obtain ⟨input, rootEntry, sourceEntry, cursor, rootStored, sourceStored, checked⟩ := admitted
      have namedSource := Option.some.inj (sourceStored.symm.trans stored)
      subst sourceEntry
      have certified := GraphCompletionLayers.accepts_copy_spec input.cursor
        (readout.rootDispatch.subscription.demandOf rootEntry) (readout.rootDispatch.subscription.demandOf native)
      rw [checked, WP.spec_ok] at certified
      obtain ⟨sameKey, retainedAt⟩ := certified.mp rfl
      let entry : TableRead :=
        ⟨readout.rootDispatch.subscription.demandOf native, readout.rootDispatch.subscription.rowsOf native⟩
      have sourceAt : (registryTables readout.rootDispatch before)[source.val]? = some entry := by
        rw [← frame]
        simp [registryTables, List.getElem?_map, stored, entry]
      have exactRoot : (registryTables readout.rootDispatch before)[target.val]? = some
          ⟨readout.rootDispatch.subscription.demandOf rootEntry,
            readout.rootDispatch.subscription.rowsOf rootEntry⟩ := by
        rw [← frame]
        simp [registryTables, List.getElem?_map, rootStored]
      have rootDemand : old.demand = readout.rootDispatch.subscription.demandOf rootEntry :=
        congrArg TableRead.demand (Option.some.inj (oldAt.symm.trans exactRoot))
      rw [← rootDemand] at sameKey retainedAt
      obtain ⟨described⟩ := copyLayer running input old offered rooted cursor oldAt
      obtain ⟨layer⟩ := described.retained retainedAt
      exact retained source entry sourceAt (List.mem_of_getElem? selected)
        (.replay (congrArg (decodeBindings identify) sameKey) (layer.backing (demandOf identify old).key))
  refine ⟨current, currentAt, payload.1, ?_⟩
  intro σ seen
  obtain ⟨depth, key, derived⟩ := payload.2 σ seen
  have named : demandOf identify current = demandOf identify old := by simp [demandOf, sameDemand]
  rw [named]
  exact ⟨depth, key, DecodedPlan.DerivesWithin.extend _ derived tape⟩

end ProducerSemantics

def rootPairs (sorts : Sorts) (nodes : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer) : RwLog.PRel :=
  {pair | ∃ σ : Assignment, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ ObservesRows (meaning sorts.interp nodes names) rows σ}

/-- The public emission range consists of the new root rows. A completed
report observes the saved relation at the same root slot used by the pump. -/
theorem advance_root_report {State Job ReductionState Key Effect Error Status : Type}
    {service : rwlog_agenda.advance.Service State Status}
    {pump : rwlog_agenda.queue.Pump State
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
    {physical : ServiceView State
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
    {invalid : Error}
    {wellFormed failed closed : State → Prop}
    {pending : State → List (rwlog_agenda.queue.Ticketed
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key))}
    {first allocated : State → U64} {rows : State → List NativeAnswer}
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (observations : RuntimeQuery.Readout service readout.rootDispatch wellFormed failed closed)
    (usesPulse : ∀ state, service.pump_one state = rwlog_agenda.queue.pulse pump state invalid)
    {P : Program} {query : Rel} (plan : State → DecodedPlan)
    (arena : State → Slice Node)
    (instruction : Usize) (roots : GraphSpanDriver.Roots) (terms : State → Usize → Pat)
    (compilerTerms : Usize → Pat)
    (compilerOperands : ∀ state, wellFormed state → readout.rootDispatch.layerInput state ≠ none →
      ∀ code ∈ (readout.rootDispatch.tape state).val,
        GraphLowering.decodeInstruction compilerTerms code = GraphLowering.decodeInstruction (terms state) code)
    (rootAddress : ∀ state, wellFormed state → observations.instruction state = instruction)
    (decoded : ∀ state, plan state = GraphProgramDriver.decodePlan (readout.rootDispatch.tape state)
      instruction roots (terms state) P.sorts)
    (tapeWrites : RuntimeAdvance.TapeWrites readout) (publicationWrites : PublicationWrites readout)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (grows : ∀ before after, RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      RwLogAnswers.PrefixAt (arena before) (arena after))
    (stableOperands : ∀ before after,
      RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      ∀ code ∈ (readout.rootDispatch.tape before).val,
        GraphLowering.decodeInstruction (terms before) code = GraphLowering.decodeInstruction (terms after) code)
    (captured : ∀ state, wellFormed state → ∀ (place : Nat) (entry : TableRead),
      (registryTables readout.rootDispatch state)[place]? = some entry →
      ∀ row ∈ entry.rows, Captured (arena state) names row)
    (sources : PublicationSources readout plan P.sorts arena names identify)
    (reductionRuntime : ReductionRuntime readout P.sorts arena names)
    (probeCompiler : RuntimeProbeCompiler.Built)
    (resumeInputs : ∀ before after (ticket : U64) (target resolved : Usize),
      wellFormed before →
      RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      ∀ origin : RuntimeResumeTrace.Origin readout ticket target resolved,
        ∃ entry : TableRead, (registryTables readout.rootDispatch after)[target.val]? = some entry ∧
          RuntimeProbeCompiler.InstalledProbe probeCompiler origin.probe entry.demand.instruction)
    (pairPhysical : RuntimePairRegistry.Physical readout)
    (pairWrites : RuntimePairRegistry.PumpWrites readout)
    (cursorWrites : RuntimeLayerCursor.PumpWrites readout)
    (resumeWrites : RuntimeResumeTrace.Ordinary (service := physical) (pending := pending))
    (settleAtSeal : ∀ before after,
      RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      ¬ closed before → closed after → ¬ failed after →
      Saved (plan := plan after) (M := P.sorts.interp) ⟨(plan after).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after)))
    (state : State) (work : Usize) (initial : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed state)
    (initialCompiled : (plan state).SourceAt P query)
    (initialProbeReads : GraphLowering.DecodesTape (plan state) probeCompiler.term probeCompiler.tape)
    (initialSaved : closed state → ¬ failed state →
      Saved (plan := plan state) (M := P.sorts.interp) ⟨(plan state).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena state) (registryTables readout.rootDispatch state)))
    (initialSupport : SnapshotSupported (plan := plan state) (M := P.sorts.interp)
      (Observes P.sorts.interp names identify (arena state) (registryTables readout.rootDispatch state)))
    (initialReaders : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan state) P.sorts.interp identify state)
    (initialCursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms state ∨
      RuntimeLayerCursor.Fresh readout.rootDispatch P query instruction roots compilerTerms state)
    (initialPairs : RuntimePairRegistry.Supported readout (plan state) P.sorts.interp identify state)
    (initialResume : QueuedResumesSupported (plan state) P.sorts.interp
      (registryTables readout.rootDispatch state) (pending state))
    (initialKernels : QueuedKernelSources readout (plan state) P.sorts.interp (arena state) names identify
      (registryTables readout.rootDispatch state) state)
    (initialReductions : QueuedReductionsSupported reductionRuntime (plan state) identify state)
    (initialQueued : QueuedPublicationsSupported (plan state) P.sorts.interp (arena state) names identify
      (registryTables readout.rootDispatch state) (pending state)) :
    rwlog_agenda.advance.advance service state work ⦃ (report, final) =>
      let emitted := ((rows final).take report.end.val).drop report.first.val
      RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed final ∧
      (plan final).SourceAt P query ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final)) ∧
      RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan final) P.sorts.interp identify final ∧
      GraphLowering.DecodesTape (plan final) probeCompiler.term probeCompiler.tape ∧
      RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms final ∧
      RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
      QueuedResumesSupported (plan final) P.sorts.interp (registryTables readout.rootDispatch final) (pending final) ∧
      QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (registryTables readout.rootDispatch final) final ∧
      QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
      QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
        (registryTables readout.rootDispatch final) (pending final) ∧
      (closed final → ¬ failed final →
        Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
          (fun _ => Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final))) ∧
      rows final = rows state ++ emitted ∧
      rootPairs P.sorts (arena final) names (rows final) =
        rootPairs P.sorts (arena state) names (rows state) ∪ rootPairs P.sorts (arena final) names emitted ∧
      rootPairs P.sorts (arena final) names (rows final) ⊆ P.pairs query ∧
      (report.status = observations.render (.Ok true) →
        rootPairs P.sorts (arena final) names (rows final) = P.pairs query ∧
          (P.WellFormed query →
            rootPairs P.sorts (arena final) names (rows final) = EpochTrace.runtime.allEmittedPairs P query)) ⦄ := by
  let tables := registryTables readout.rootDispatch
  have readRoot (state : State) (ready : wellFormed state) (σ : Assignment) :
      ObservesRows (meaning P.sorts.interp (arena state) names) (rows state) σ ↔
        Observes P.sorts.interp names identify (arena state) (tables state) ⟨(plan state).root, []⟩ σ := by
    have rootPc : (observations.instruction state).val = (plan state).root := by
      rw [rootAddress state ready, decoded state]
      rfl
    rw [← rootPc]
    exact registered_root_readout observations ready σ
  have rootCaptured (atState : State) (ready : wellFormed atState) (row : NativeAnswer)
      (member : row ∈ rows atState) : Captured (arena atState) names row := by
    rw [observations.selectedRows atState] at member
    cases root : readout.rootDispatch.root atState with
    | none => simp [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root] at member
    | some slot =>
      obtain ⟨table, stored, _⟩ := (observations.registered atState ready).selected root
      have read : (tables atState)[slot.val]? = some
          ⟨readout.rootDispatch.subscription.demandOf table, readout.rootDispatch.subscription.rowsOf table⟩ := by
        simp [tables, registryTables, List.getElem?_map, stored]
      exact captured atState ready slot.val _ read row
        (by simpa [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root, stored] using member)
  let valid := RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed
  let offered := fun before after => valid before ∧
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after
  have extendsTape {before after : State} (step : offered before after) :
      (plan before).nodes.toList <+: (plan after).nodes.toList := by
    rw [decoded before, decoded after]
    exact GraphProgramDriver.decodePlan_nodes_extend _ _ instruction roots
      (terms before) (terms after) P.sorts (tapeWrites.step_prefix step.2) (stableOperands before after step.2)
  have runtime := RuntimeAdvance.service_of_pulse readout.laws invalid usesPulse
    (fun state good => observations.count state good.1) (fun state good => observations.observe state good.1)
  refine WP.spec_mono (RuntimeAdvance.advance_spec runtime state work initial) ?_
  rintro ⟨report, final⟩ ⟨healthy, _, run, _, readStatus, start, finish, added, append, _⟩
  have arena_prefix {n : Nat} {before after : State} (path : RuntimeAdvance.Runs offered n before after) :
      RwLogAnswers.PrefixAt (arena before) (arena after) := by
    induction path with
    | zero => exact RwLogAnswers.PrefixAt.refl _
    | snoc _ pulse previous => exact previous.trans (grows _ _ pulse.2)
  have savedByRun {n : Nat} {tail : State} (path : RuntimeAdvance.Runs offered n state tail)
      (sealed : closed tail) (noFault : ¬ failed tail) :
      Saved (plan := plan tail) (M := P.sorts.interp) ⟨(plan tail).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena tail) (tables tail)) := by
    cases path with
    | zero => exact initialSaved sealed noFault
    | snoc _ pulse => exact settleAtSeal _ _ pulse.2 (fun prior => pulse.2.1 (.inr prior)) sealed noFault
  have extension := arena_prefix run
  have emitted : ((rows final).take report.end.val).drop report.first.val = added := by
    rw [finish, List.take_of_length_le (Nat.le_refl _), start, append, List.drop_append_length]
  have sourceAfterRun {n : Nat} {entry tail : State} (path : RuntimeAdvance.Runs offered n entry tail)
      (compiled : (plan entry).SourceAt P query) : (plan tail).SourceAt P query := by
    induction path with
    | zero => exact compiled
    | @snoc _ _ before after _ pulse previous =>
      rw [decoded after]
      exact GraphProgramDriver.decodePlan_extend_readout _ _ instruction roots (terms before) (terms after) P.sorts
        (tapeWrites.step_prefix pulse.2) (stableOperands before after pulse.2) (decoded before ▸ previous compiled)
  have probesAfterRun {n : Nat} {entry tail : State} (path : RuntimeAdvance.Runs offered n entry tail)
      (reads : GraphLowering.DecodesTape (plan entry) probeCompiler.term probeCompiler.tape) :
      GraphLowering.DecodesTape (plan tail) probeCompiler.term probeCompiler.tape := by
    induction path with
    | zero => exact reads
    | snoc _ pulse prior => exact probeCompiler.reads_extend (prior reads) (extendsTape pulse)
  have after_run {n : Nat} {prior later : State} (path : RuntimeAdvance.Runs offered n prior later)
      (compiled : (plan prior).SourceAt P query)
      (probeReads : GraphLowering.DecodesTape (plan prior) probeCompiler.term probeCompiler.tape)
      (supported : SnapshotSupported (plan := plan prior) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena prior) (tables prior)))
      (readers : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan prior) P.sorts.interp identify prior)
      (cursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms prior)
      (pairs : RuntimePairRegistry.Supported readout (plan prior) P.sorts.interp identify prior)
      (resuming : QueuedResumesSupported (plan prior) P.sorts.interp (tables prior) (pending prior))
      (kernels : QueuedKernelSources readout (plan prior) P.sorts.interp (arena prior) names identify (tables prior) prior)
      (reductions : QueuedReductionsSupported reductionRuntime (plan prior) identify prior)
      (queued : QueuedPublicationsSupported (plan prior) P.sorts.interp (arena prior) names identify
        (tables prior) (pending prior)) :
      SnapshotSupported (plan := plan later) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena later) (tables later)) ∧
      RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan later) P.sorts.interp identify later ∧
      RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms later ∧
      RuntimePairRegistry.Supported readout (plan later) P.sorts.interp identify later ∧
      QueuedResumesSupported (plan later) P.sorts.interp (tables later) (pending later) ∧
      QueuedKernelSources readout (plan later) P.sorts.interp (arena later) names identify (tables later) later ∧
      QueuedReductionsSupported reductionRuntime (plan later) identify later ∧
      QueuedPublicationsSupported (plan later) P.sorts.interp (arena later) names identify
        (tables later) (pending later) := by
    induction path with
    | zero => exact ⟨supported, readers, cursor, pairs, resuming, kernels, reductions, queued⟩
    | @snoc _ _ before after earlier pulse previous =>
      obtain ⟨priorSound, priorReaders, priorCursor, priorPairs, priorResume, priorKernels, priorReductions, priorQueue⟩ :=
        previous compiled probeReads supported readers cursor pairs resuming kernels reductions queued
      have compiledBefore := sourceAfterRun earlier compiled
      have cursorAfter := priorCursor.through readout.rootDispatch (cursorWrites.trace readout tapeWrites pulse.2)
      have arenaGrew := grows before after pulse.2
      have tapeGrew := extendsTape pulse
      have activationAt (running : State) (target : Usize) (resolved : Option Usize)
          (offered : pump.offer before = .ok (.Ready (RuntimeKernelTrace.activationWork target resolved), running))
          (owner : rwlog_graph.activation.Demand) (event : rwlog_graph.activation.Activation)
          (ownerAt : readout.activation.demandOf running target = some owner)
          (selected : readout.activation.selected running owner resolved (.Install event)) :
          RuntimeForwardRegistry.demand readout.rootDispatch running target = some owner ∧
          (∃ pattern valid, RuntimeActivation.ActivationAt (plan before) P.sorts.interp pattern identify valid
            (resolved.getD owner.instruction) owner.key (.Ok event)) ∧
          ∀ effective, resolved = some effective →
            Nonempty (RuntimeOpenCalls.ResumeAt (plan before) P.sorts.interp owner.instruction effective) := by
        obtain ⟨fields, inside, normal, ground, ran⟩ :=
          sources.activation before running target owner resolved (.Install event) pulse.1.1 offered ownerAt selected
        have native := (fields.selected (M := P.sorts.interp) inside normal ground ran).1
        have demandAt : RuntimeForwardRegistry.demand readout.rootDispatch running target = some owner := by
          rwa [registryDemand, ← sources.activationDemand]
        refine ⟨demandAt, ⟨_, _, native⟩, ?_⟩
        intro effective chosen
        subst resolved
        obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
        rw [registryDemand, installed, publicationWrites.offer before updated next] at demandAt
        obtain ⟨entry, stored, named⟩ := Option.map_eq_some_iff.mp demandAt
        simpa [named] using resumeAtOffer pulse.2 offered priorResume stored
      have readersAfter := pairWrites.forward.preserve_routes readout pulse.2 priorReaders tapeGrew activationAt
      have pairsAfter := pairWrites.preserve readout pulse.2 priorPairs tapeGrew
        (fun running target resolved offered => RuntimePairRegistry.Selection.of_activation readout
          (fun owner left right ownerAt selected =>
            activationAt running target resolved offered owner (.Join left right) ownerAt selected))
      have resumes : QueuedResumesSupported (plan after) P.sorts.interp (tables after) (pending after) := by
        intro ticket target instruction queued
        have delta := RuntimeResumeTrace.step readout resumeWrites pulse.1 pulse.2
        rcases delta ⟨ticket, .ResumeActivation target instruction⟩ queued with earlier | born
        · obtain ⟨old, oldAt, ⟨resolved⟩⟩ := priorResume ticket target instruction earlier
          obtain ⟨current, kept, same⟩ := publicationWrites.preservesDemand pulse.2 target.val old oldAt
          have address := congrArg rwlog_graph.activation.Demand.instruction same
          exact ⟨current, kept, ⟨address.symm ▸ resolved.extend tapeGrew⟩⟩
        · obtain ⟨origin⟩ := born
          obtain ⟨entry, stored, installed⟩ :=
            resumeInputs before after ticket target instruction pulse.1.1 pulse.2 origin
          have reads := probeCompiler.reads_extend (probesAfterRun earlier probeReads) tapeGrew
          exact ⟨entry, stored, RuntimeProbeCompiler.resume_of_compiler origin probeCompiler reads installed⟩
      have copyLayer (target : Usize) (running : State) (input : RuntimeRootDispatch.LayerInput) (entry : TableRead)
          (offered : pump.offer before = .ok (.Ready (.CopyCompletion target), running))
          (rooted : readout.rootDispatch.root running = some target)
          (selected : readout.rootDispatch.layerInput running = some input)
          (stored : (tables before)[target.val]? = some entry) :
          Nonempty (GraphCompletionLayers.LiveLayerAt (plan before) P.sorts.interp entry.demand.instruction
            (readout.rootDispatch.tape running).val input.cursor) := by
        obtain ⟨cursorFrame, rootFrame, tapeFrame⟩ := cursorWrites.atOffer readout tapeWrites offered
        have rootBefore := rootFrame.symm.trans rooted
        have cursorBefore := cursorFrame.symm.trans selected
        have present : readout.rootDispatch.layerInput before ≠ none := by
          simp [cursorBefore]
        obtain ⟨native, found, named⟩ := (observations.registered before pulse.1.1).selected rootBefore
        have read : (tables before)[target.val]? = some
            ⟨readout.rootDispatch.subscription.demandOf native, readout.rootDispatch.subscription.rowsOf native⟩ := by
          simp [tables, registryTables, List.getElem?_map, found]
        have entryAt : entry.demand.instruction = instruction := by
          have same := Option.some.inj (stored.symm.trans read)
          rw [same]
          simp [named, rootAddress before pulse.1.1]
        have rootPc : instruction.val = (plan before).root := by rw [decoded]; rfl
        have described := (RuntimeLayerCursor.Step.stable (root := readout.rootDispatch)
          cursorFrame (tapeFrame.symm ▸ List.prefix_rfl)).preserves readout.rootDispatch priorCursor
        have reads : GraphLowering.DecodesTape (plan before) compilerTerms (readout.rootDispatch.tape running).val := by
          intro pc code codeAt
          rw [tapeFrame] at codeAt
          rw [decoded before, GraphProgramDriver.decodePlan_read, codeAt]
          exact congrArg some (compilerOperands before pulse.1.1 present code (List.mem_of_getElem? codeAt)).symm
        exact entryAt.symm ▸ described.live readout.rootDispatch selected compiledBefore rootPc reads
      constructor
      · rintro demand σ ⟨place, entry, stored, named, row, member, meaningAt⟩
        obtain ⟨prior, priorAt, key, origin⟩ := publicationWrites.row_source pulse.2 stored member
        have priorName : demandOf identify prior = demand := by simpa [demandOf, key] using named
        have fromSource : ∃ depth, Allowed (plan before) P.sorts.interp demand depth σ := by
          rcases origin with retained | ⟨target, held, ticket, address, same, queued⟩
          · have rowAt := captured before pulse.1.1 place prior priorAt row retained
            exact priorSound demand σ ⟨place, prior, priorAt, priorName, row, retained,
              (meaning_stable arenaGrew rowAt σ).mpr meaningAt⟩
          · subst place row
            obtain ⟨source, sourceAt, rowAt, sound⟩ := priorQueue ticket target held queued
            have sameSource := Option.some.inj (sourceAt.symm.trans priorAt)
            subst source
            exact priorName ▸ sound σ ((meaning_stable arenaGrew rowAt σ).mpr meaningAt)
        obtain ⟨depth, keyHolds, derivation⟩ := fromSource
        exact ⟨depth, keyHolds, DecodedPlan.DerivesWithin.extend _ derivation tapeGrew⟩
      · refine ⟨readersAfter, cursorAfter, pairsAfter, resumes,
          sources.kernel_step publicationWrites pulse.1 pulse.2 priorKernels priorResume priorSound
            (captured before pulse.1.1) pairPhysical pairWrites priorPairs
            (fun _ _ _ _ _ offered readerAt =>
              RuntimeForwardRegistry.SupportedRoutes.installed readout.rootDispatch
                (pairWrites.forward.running_routes readout offered priorReaders) readerAt)
            arenaGrew tapeGrew,
          sources.reduction_step publicationWrites reductionRuntime pulse.1 pulse.2 priorKernels priorResume priorReductions arenaGrew tapeGrew,
          ?_⟩
        intro ticket target held enqueued
        have origin := RuntimePublicationTrace.step_publications (readout := readout) pulse.1 pulse.2 ticket target held enqueued
        have carry :
            PublicationSupported (plan before) P.sorts.interp (arena before) names identify
              (tables before) target held.row →
            PublicationSupported (plan after) P.sorts.interp (arena after) names identify
              (tables after) target held.row := by
          rintro ⟨old, stored, rowAt, sound⟩
          obtain ⟨current, kept, key⟩ := publicationWrites.preservesDemand pulse.2 target.val old stored
          refine ⟨current, kept, rowAt.retained arenaGrew, ?_⟩
          intro σ meaningAt
          obtain ⟨depth, keyHolds, derivation⟩ := sound σ ((meaning_stable arenaGrew rowAt σ).mpr meaningAt)
          have oldDemand : demandOf identify current = demandOf identify old := by simp [demandOf, key]
          rw [oldDemand]
          exact ⟨depth, keyHolds, DecodedPlan.DerivesWithin.extend _ derivation tapeGrew⟩
        rcases origin with old | ⟨olderTicket, olderRow, sameRow, reused⟩ | born
        · exact carry (priorQueue ticket target held old)
        · exact carry (sameRow ▸ priorQueue olderTicket target olderRow reused)
        · exact sources.supported publicationWrites reductionRuntime pulse.1.1 pulse.2 born
            (captured before pulse.1.1) priorSound
            (fun _ _ _ offered => RuntimeForwardRegistry.SupportedRoutes.forward readout.rootDispatch
              (pairWrites.forward.running_routes readout offered priorReaders))
            priorResume priorKernels priorReductions (copyLayer target) arenaGrew tapeGrew
            (fun target => publicationWrites.preservesDemand pulse.2 target.val)
  have initialDescribed := initialCursor.elim id (RuntimeLayerCursor.Fresh.described readout.rootDispatch)
  obtain ⟨finalSupport, finalReaders, finalCursor, finalPairs, finalResume, finalKernels, finalReductions, finalQueued⟩ :=
    after_run run initialCompiled initialProbeReads initialSupport initialReaders initialDescribed initialPairs initialResume initialKernels initialReductions initialQueued
  have finalSource := sourceAfterRun run initialCompiled
  have sound : Supported (plan final) (plan final).sorts.interp
      (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
    rw [finalSource.sorts_eq]
    exact fun _ => finalSupport
  change valid final ∧ (plan final).SourceAt P query ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
    (Observes P.sorts.interp names identify (arena final) (tables final)) ∧
    RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan final) P.sorts.interp identify final ∧
    GraphLowering.DecodesTape (plan final) probeCompiler.term probeCompiler.tape ∧
    RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms final ∧
    RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
    QueuedResumesSupported (plan final) P.sorts.interp (tables final) (pending final) ∧
    QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (tables final) final ∧
    QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
    QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
      (tables final) (pending final) ∧
    (closed final → ¬ failed final →
      Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final))) ∧
    rows final = rows state ++ ((rows final).take report.end.val).drop report.first.val ∧ _
  rw [emitted]
  refine ⟨healthy, finalSource, finalSupport, finalReaders, probesAfterRun run initialProbeReads,
    finalCursor, finalPairs, finalResume, finalKernels, finalReductions, finalQueued, savedByRun run, append, ?_, ?_, ?_⟩
  · apply Set.ext
    intro pair
    rw [append]
    constructor
    · rintro ⟨σ, left, right, row, member, validRow⟩
      rcases List.mem_append.mp member with prior | fresh
      · exact Or.inl ⟨σ, left, right, row, prior,
          (meaning_stable extension (rootCaptured state initial.1 row prior) σ).mpr validRow⟩
      · exact Or.inr ⟨σ, left, right, row, fresh, validRow⟩
    · rintro (⟨σ, left, right, row, prior, validRow⟩ | ⟨σ, left, right, row, fresh, validRow⟩)
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inl prior),
          (meaning_stable extension (rootCaptured state initial.1 row prior) σ).mp validRow⟩
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inr fresh), validRow⟩
  · rintro pair ⟨σ, left, right, observed⟩
    exact root_report_sound finalSource sound 0 ⟨σ, left, right, (readRoot final healthy.1 σ).mp observed⟩
  · intro complete
    obtain ⟨sealed, noFault⟩ := observations.complete_seals (readStatus.symm.trans complete)
    have saved : Saved (plan := plan final) (M := (plan final).sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
      rw [finalSource.sorts_eq]
      exact savedByRun run sealed noFault
    have exactReport := RuntimeCompletion.saved_report_exact finalSource _ sound saved
    have exactPairs : rootPairs P.sorts (arena final) names (rows final) = P.pairs query := by
      rw [← exactReport]
      ext pair
      constructor
      · rintro ⟨σ, left, right, observed⟩
        exact ⟨σ, left, right, (readRoot final healthy.1 σ).mp observed⟩
      · rintro ⟨σ, left, right, observed⟩
        exact ⟨σ, left, right, (readRoot final healthy.1 σ).mpr observed⟩
    exact ⟨exactPairs, fun sourceValid => exactPairs.trans (EpochTrace.allEmittedPairs_eq_pairs sourceValid).symm⟩

section Independent

open rwlog_agenda
open RwLogAnswers.JoinAssembly (NativeAnswer NativeView Reserves)
open RuntimeActivation (ActivationAt Effects InstalledAt)
open RuntimeDemand (Key cells)
open RuntimePublication (FifoBefore PublicationServiceAt)
open RuntimeProducer (ServiceView ServiceStep)
open RuntimeCompletion (ClosureView ClosureStep)

/-- An independent Empty activation leaves its vacant table and its one
activation charge untouched. The owned dispatch retires that charge, and
the ordinary closure callback seals the same vacant table. -/
theorem empty_activation_seals {State Work Effect Error Reader : Type}
    {service : ServiceView State Work Effect Error}
    {effects : Effects State Reader} {running final : State} {job : Work} {invalid : Error}
    {event : Effect} {result : core.result.Result Effect Error} {target pc : Usize} {key : Key}
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop}
    (activated : ActivationAt plan M pattern identify valid pc key (.Ok .Empty))
    (actual : ServiceStep service running job invalid result final) (succeeded : result = .Ok event)
    (owned : service.owner job = some target)
    (oneCharge : service.outstanding running target = some 1#usize)
    (tables : State → List TableRead) {table : TableRead}
    (stored : (tables running)[target.val]? = some table)
    (atDemand : table.demand.instruction = pc ∧ table.demand.key = key)
    (vacant : table.rows = [])
    (installed : ∀ dispatched, service.dispatched running job (.Ok event) dispatched →
      ∃ afterInstall, InstalledAt effects running target key .Empty .Independent afterInstall ∧
        service.outstanding dispatched target = service.outstanding afterInstall target ∧
        (tables dispatched)[target.val]? = (tables afterInstall)[target.val]?)
    (retirement : ∀ dispatched amount retired, service.installed dispatched target amount retired →
      (tables retired)[target.val]? = (tables dispatched)[target.val]?)
    (ordinary : ∀ retired, service.outstanding retired target = some 0#usize →
      service.checked retired target (.Ok ()) final →
      service.closure.sealed retired target = .Ok false ∧
      ∀ choice observed, service.closure.observeRoot retired target choice observed →
        choice = .Ok false ∧
        service.closure.pending observed target = 0#usize ∧
        service.closure.localProbe observed target = .Ok none ∧
        service.closure.inputs observed target = .Ok (false, .Drained, .Drained) ∧
        (tables observed)[target.val]? = (tables retired)[target.val]?)
    (sealed : ∀ observed, service.closure.sealTable observed target (.Ok ()) final →
      service.closure.sealed final target = .Ok true ∧
      (tables final)[target.val]? = (tables observed)[target.val]?) :
    ∃ observed, service.closure.sealTable observed target (.Ok ()) final ∧
      service.closure.sealed final target = .Ok true ∧ (tables final)[target.val]? = some table ∧
      table.rows = [] ∧ EmptyDemand plan M (demandOf identify table) := by
  cases actual with
  | dispatchFailed _ | missingOwner _ _ _ | underflow _ _ _ _ => cases succeeded
  | unowned foreign _ => simp [owned] at foreign
  | @retired actualEffect dispatched owner previous remaining retired resolution _ claimant ran
      counted decremented updated written close =>
    have sameOwner := Option.some.inj (claimant.symm.trans owned)
    subst owner
    cases resolution with
    | Err => cases succeeded
    | Ok done =>
      cases done
      have sameEffect : actualEffect = event := core.result.Result.Ok.inj succeeded
      subst actualEffect
      obtain ⟨afterInstall, unchanged, countedSame, rowsSame⟩ := installed dispatched ran
      change afterInstall = running at unchanged
      subst afterInstall
      have priorOne : previous = 1#usize :=
        Option.some.inj (counted.symm.trans (countedSame.trans oneCharge))
      have zero : remaining = 0#usize := UScalar.eq_of_val_eq (by simp [priorOne] at decremented ⊢; omega)
      have idle : service.outstanding retired target = some 0#usize := by
        simp [written target, zero]
      obtain ⟨openTable, observation⟩ := ordinary retired idle close
      obtain ⟨observed, saw, didSeal⟩ := close.seals_ready openTable
        (fun choice observed saw => (observation choice observed saw).1) (by
          intro observed saw
          obtain ⟨_, noWork, noProbe, noInputs, _⟩ := observation _ observed saw
          exact ⟨noProbe, false, .Drained, .Drained, noInputs, by
            simp [RuntimeCompletion.Ready, RuntimeCompletion.Drained, noWork]⟩)
      obtain ⟨closed, sealFrame⟩ := sealed observed didSeal
      have beforeSeal := (observation _ observed saw).2.2.2.2
      have exactRows := sealFrame.trans (beforeSeal.trans ((retirement dispatched remaining retired updated).trans rowsSame))
      refine ⟨observed, didSeal, closed, exactRows.trans stored, vacant, ?_⟩
      simpa [demandOf, atDemand.1, atDemand.2, ActivationAt] using activated

/-- A successful Unit install submits its guard-free ground restriction to
the real publication trie. An idle seal has retained its entire keyed
relation, even if the commit found the row already present. -/
theorem unit_complete_at_seal {State Work Reader Error Space : Type}
    {effects : Effects State Reader} {before installed : State}
    {target pc : Usize} {key : Key} {plan : DecodedPlan} {M : Interp}
    {pattern : Nat → Pat} {identify : Usize → GTerm} {valid : Usize → Prop}
    (activated : ActivationAt plan M pattern identify valid pc key (.Ok .Unit))
    (installedUnit : InstalledAt effects before target key .Unit .Independent installed)
    {storage : rwlog_answers.assemble.Reserve Space} (reserves : Reserves storage)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {event final : Nat} (afterActivation : event < final)
    {states : Nat → State}
    (arena : Nat → Slice Node) (names : Nat → Sym) (tables : State → List TableRead)
    (ticket : NativeAnswer → Usize → rwlog_agenda.publication.PublishPhase → Work)
    (queued : effects.unit before target key installed →
      ∃ row, rwlog_answers.assemble.restriction storage key.first key.second = .ok (.Ok row) ∧
        ticket row 0#usize .Width ∈ (waiting (event + 1)).map (·.work))
    (ground : ∀ cell ∈ cells key, ∀ witness : Assignment,
      (RuntimeRowArena.decode (arena (event + 1)) names 0 (RwLogAnswers.ScopeAssembly.localView cell.2)).bind
        witness = identify cell.2)
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (publication : ∀ tick row path phase, event < tick → tick < final →
      offered tick = some (ticket row path phase) →
      PublicationServiceAt ⟨row.width, row.columns.val, row.constraints.val⟩
        (ticket row) (fun tick => (waiting tick).map (·.work))
        (meaning M (arena (event + 1)) names row)
        (fun tick => Observes M names identify (arena tick) (tables (states tick)) ⟨pc.val, decodeBindings identify key⟩)
        tick path phase)
    (grows : ∀ tick, tick < final → ∀ σ,
      Observes M names identify (arena tick) (tables (states tick)) ⟨pc.val, decodeBindings identify key⟩ σ →
      Observes M names identify (arena (tick + 1)) (tables (states (tick + 1))) ⟨pc.val, decodeBindings identify key⟩ σ)
    (owner : Work → Option Usize) (ownsTicket : ∀ row path phase, owner (ticket row path phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0)
    {closure : ClosureView State Error} (closed : closure.sealed (states final) target = .Ok true)
    {table : TableRead} (stored : (tables (states final))[target.val]? = some table)
    (atDemand : table.demand.instruction = pc ∧ table.demand.key = key)
    (unique : Owns identify (tables (states final)) target.val (demandOf identify table))
    (supported : SnapshotSupported (plan := plan) (M := M)
      (Observes M names identify (arena final) (tables (states final)))) :
    closure.sealed (states final) target = .Ok true ∧
      (∀ depth σ, ObservesRows (meaning M (arena final) names) table.rows σ ↔
        Allowed plan M (demandOf identify table) depth σ) ∧
      Saved (plan := plan) (M := M) (demandOf identify table)
        (fun tick => Observes M names identify (arena tick) (tables (states tick))) := by
  obtain ⟨row, made, queued⟩ := queued installedUnit
  have built := RuntimeKeyRestriction.restriction_spec storage reserves key.first key.second
  rw [made, WP.spec_ok] at built
  have restriction := built row rfl
  have keyMeaning (σ : Assignment) : meaning M (arena (event + 1)) names row σ ↔
      DemandSemantics.Holds (decodeBindings identify key) σ := by
    apply RuntimeKeyRestriction.restriction_den restriction M _ identify (by simpa [restriction.1] using ground)
  have absent path phase : ticket row path phase ∉ (waiting final).map (·.work) := by
    intro member
    obtain ⟨entry, present, same⟩ := List.mem_map.mp member
    exact (RuntimeProducer.zero_owed owner target _).mp idle entry present (same ▸ ownsTicket row path phase)
  have retained := RuntimePublication.publication_retained_at_drain (show event + 1 ≤ final by omega) queued fifo
    (fun tick path phase since before atHead => publication tick row path phase (by omega) before atHead)
    grows absent
  have demand : demandOf identify table = ⟨pc.val, decodeBindings identify key⟩ := by
    simp [demandOf, atDemand.1, atDemand.2]
  refine ⟨closed, fun depth σ => ?_, ⟨final, fun depth σ permitted => ?_⟩⟩
  · rw [observe_selected stored unique, demand]
    exact ⟨fun seen => ⟨(supported _ _ seen).choose_spec.1, .unit activated⟩, fun permitted =>
      retained ((keyMeaning σ).mpr permitted.1)⟩
  · rw [demand] at permitted ⊢
    exact retained ((keyMeaning σ).mpr permitted.1)

end Independent

section Relay

open rwlog_agenda
open RuntimeComponent (ComponentSeal TableSnapshot InputRegistration InputCurrent registered)
open RuntimeDelivery (PayloadAt Reader)
open RuntimePublication (FifoBefore PublicationServiceAt)
open RwLog.Runtime.DeliveryInvariant (GlobalJob)

private def consumeOffer (input : InputRegistration) : GlobalJob :=
  some (input.source.val, .consume input.reader.val)

def beforeRelay {State : Type} (input : InputRegistration)
    (read : RuntimeRelay.ReadView State NativeAnswer) (state running : Nat → State) (tick : Nat)
    (delivered : delivery.Delivered delivery.Consumer NativeAnswer) : State :=
  read.recordDebt
    (read.install (running tick) input.source (read.readers (state (tick + 1)) input.source))
    delivered.consumed.debt

/-- Each step records the native read and its relay against the same
post-pop state and next snapshot. -/
structure RelayHistory {State Work : Type} (input : InputRegistration) (route : delivery.Consumer)
    (read : RuntimeRelay.ReadView State NativeAnswer) (relay : RuntimeRelay.Effects State NativeAnswer)
    (state running : Nat → State) (offered : Nat → Option Work) (project : Work → GlobalJob)
    (start final : Nat) : Prop where
  registered : ∃ armed, (read.readers (state start) input.source).val[input.reader.val]? =
    some ⟨route, 0#usize, armed⟩
  dispatch : ∀ tick, start ≤ tick → tick < final → (offered tick).map project = some (consumeOffer input) →
    ∃ delivered arrival,
      read.readers (running tick) input.source = read.readers (state tick) input.source ∧
      read.rows (running tick) input.source = read.rows (state tick) input.source ∧
      PayloadAt (read.readers (running tick) input.source) (read.rows (running tick) input.source)
        input.reader (read.debt (running tick)) (.Ok delivered, read.readers (state (tick + 1)) input.source) ∧
      RuntimeRelay.RelayedAt relay (beforeRelay input read state running tick delivered)
        input.source input.reader delivered arrival (state (tick + 1))
  frame : ∀ tick, start ≤ tick → tick < final → (offered tick).map project ≠ some (consumeOffer input) →
    ∀ old, (read.readers (state tick) input.source).val[input.reader.val]? = some old →
      ∃ next, (read.readers (state (tick + 1)) input.source).val[input.reader.val]? = some next ∧
        next.next = old.next ∧ next.route = old.route
  retains : ∀ tick, start ≤ tick → tick ≤ final →
    (read.rows (state tick) input.source).val <+: (read.rows (state final) input.source).val

/-- Each retained row below the checked cursor has its historical native
relay with the route installed at registration. -/
theorem RelayHistory.retained_row_relayed {State Work : Type}
    {input : InputRegistration} {route : delivery.Consumer}
    {read : RuntimeRelay.ReadView State NativeAnswer} {relay : RuntimeRelay.Effects State NativeAnswer}
    {state running : Nat → State} {offered : Nat → Option Work} {project : Work → GlobalJob} {start final : Nat}
    (history : RelayHistory input route read relay state running offered project start final)
    (within : start ≤ final) {tables : TableSnapshot} (current : InputCurrent tables input)
    (cursor : ∃ reader, (read.readers (state final) input.source).val[input.reader.val]? = some reader ∧
      reader.next = tables.cursor input)
    (rowCount : (read.rows (state final) input.source).val.length = (tables.rows input.source).val)
    {row : NativeAnswer} (retained : row ∈ (read.rows (state final) input.source).val) :
    ∃ tick delivered arrival, start ≤ tick ∧ tick < final ∧
      (offered tick).map project = some (consumeOffer input) ∧ delivered.route = route ∧ delivered.row = row ∧
      RuntimeRelay.RelayedAt relay (beforeRelay input read state running tick delivered)
        input.source input.reader delivered arrival (state (tick + 1)) := by
  obtain ⟨armed, registered⟩ := history.registered
  obtain ⟨reader, readerAt, cursorAt⟩ := cursor
  obtain ⟨index, rowAt⟩ := List.getElem?_of_mem retained
  have passed : index < reader.next.val := by
    rw [cursorAt, current.1, ← rowCount]
    exact (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨tick, delivered, _, since, before, offer, exactRoute, _, exactRow, _, arrival, relayed⟩ :=
    RuntimeDeliveryInvariant.payload_consumed_before_cursor
      (source := input.source.val) (index := input.reader)
      (readers := fun tick => read.readers (state tick) input.source)
      (rows := fun tick => ⟨read.rows (state tick) input.source⟩)
      (offered := fun tick => (offered tick).map project) within registered (by simp) readerAt passed rowAt
      (fun tick delivered => ∃ arrival,
        RuntimeRelay.RelayedAt relay (beforeRelay input read state running tick delivered)
          input.source input.reader delivered arrival (state (tick + 1)))
      (fun tick since before offer => by
        obtain ⟨delivered, arrival, readerFrame, rowFrame, consumed, relayed⟩ :=
          history.dispatch tick since before offer
        exact ⟨_, delivered, by simpa [readerFrame, rowFrame] using consumed, arrival, relayed⟩)
      history.frame history.retains
  exact ⟨tick, delivered, arrival, since, before, offer, exactRoute, exactRow, relayed⟩

/-- The checked component supplies both input availability and the exact
historical buffer from which the physical reader forwarded its rows. -/
theorem forward_at_component {State Work : Type}
    {input : InputRegistration} {target root : Usize} {tables : TableSnapshot}
    {marked : Usize → U64} {stamp : U64} {checked : Set Usize}
    (component : ComponentSeal tables marked root stamp checked)
    (active : target ∈ checked) (openTarget : tables.closed target = false)
    (registration : input ∈ registered tables target)
    {read : RuntimeRelay.ReadView State NativeAnswer} {relay : RuntimeRelay.Effects State NativeAnswer}
    {state running : Nat → State} {agenda : Nat → List (queue.Ticketed Work)}
    {offered : Nat → Option Work} {project : Work → GlobalJob}
    {ticket : NativeAnswer → Usize → rwlog_agenda.publication.PublishPhase → Work} {start final : Nat}
    (history : RelayHistory input (.Forward target) read relay state running offered project start final)
    (within : start ≤ final)
    (cursor : ∃ reader, (read.readers (state final) input.source).val[input.reader.val]? = some reader ∧
      reader.next = tables.cursor input)
    (rowCount : (read.rows (state final) input.source).val.length = (tables.rows input.source).val)
    {M : Interp} {names : Nat → Sym} {identify : Usize → GTerm}
    (arena : Nat → Slice Node) (snapshot : Nat → List TableRead) {sourceTable : TableRead}
    (stored : (snapshot final)[input.source.val]? = some sourceTable)
    (unique : Owns identify (snapshot final) input.source.val (demandOf identify sourceTable))
    (buffer : sourceTable.rows = (read.rows (state final) input.source).val)
    (destination : Demand)
    (forwarded : ∀ tick delivered arrival, start ≤ tick → tick < final → delivered.route = .Forward target →
      let before := beforeRelay input read state running tick delivered
      RuntimeRelay.RelayedAt relay before input.source input.reader delivered arrival (state (tick + 1)) →
      relay.closed before target = false ∧
      ∀ submitted, relay.forward before target delivered.row submitted →
        ticket delivered.row 0#usize .Width ∈ (agenda (tick + 1)).map (·.work))
    (arenaPrefix : ∀ tick, tick < final → RwLogAnswers.PrefixAt (arena tick) (arena final))
    (captured : ∀ tick row path phase, tick < final → offered tick = some (ticket row path phase) →
      RuntimeRowArena.Captured (arena tick) names row)
    (fifo : FifoBefore (fun tick => (agenda tick).map (·.work)) offered final)
    (publication : ∀ tick row path phase, tick < final → offered tick = some (ticket row path phase) →
      PublicationServiceAt ⟨row.width, row.columns.val, row.constraints.val⟩
        (ticket row) (fun tick => (agenda tick).map (·.work))
        (meaning M (arena tick) names row)
        (fun tick => Observes M names identify (arena tick) (snapshot tick) destination) tick path phase)
    (grows : ∀ tick, tick < final → ∀ σ,
      Observes M names identify (arena tick) (snapshot tick) destination σ →
      Observes M names identify (arena (tick + 1)) (snapshot (tick + 1)) destination σ)
    (owner : Work → Option Usize) (owns : ∀ row path phase, owner (ticket row path phase) = some target)
    (accounted : (tables.rowWork target).val = RuntimeProducer.Owed owner target (agenda final) none) :
    (input.source ∈ checked ∨ tables.closed input.source = true) ∧
      ∀ σ, Observes M names identify (arena final) (snapshot final) (demandOf identify sourceTable) σ →
        Observes M names identify (arena final) (snapshot final) destination σ := by
  obtain ⟨current, available⟩ := (component.readers target active openTarget).2 input registration
  have idle : RuntimeProducer.Owed owner target (agenda final) none = 0 := by
    simpa [component.idle target active] using accounted.symm
  refine ⟨available.elim Or.inr Or.inl, fun σ observed => ?_⟩
  obtain ⟨row, retained, denotation⟩ := (RuntimeSnapshot.observe_selected stored unique σ).mpr observed
  obtain ⟨tick, delivered, arrival, since, before, _, route, same, relayed⟩ :=
    history.retained_row_relayed within current cursor rowCount (buffer ▸ retained)
  obtain ⟨openAtRead, queued⟩ := forwarded tick delivered arrival since before route relayed
  have covers := RuntimePublication.forwarded_payload_at_drain relayed route openAtRead before
    (fun submitted sent => ⟨0#usize, .Width, queued submitted sent⟩) fifo
    (decode := meaning M (arena final) names)
    (observed := fun tick => Observes M names identify (arena tick) (snapshot tick) destination)
    (by
      intro atTick path phase bounded offeredPublication
      obtain ⟨step, receipt, serviced⟩ :=
        publication atTick delivered.row path phase bounded offeredPublication
      refine ⟨step, receipt, ?_⟩
      cases step with
      | Cell _ _ | Skip _ => exact serviced
      | Finish =>
        intro σ covered
        exact serviced ((meaning_stable (arenaPrefix atTick bounded)
          (captured atTick delivered.row path phase bounded offeredPublication) σ).mpr covered))
    (fun atTick bounded σ found => grows atTick bounded σ found) owner (owns delivered.row) idle
  exact covers (same.symm ▸ denotation)

open RuntimePublication (ScopedReady ScopeKeyAt ScopedPublicationRun ScopedPublicationQueued scopedConsumer)
open RwLogAnswers.JoinAssembly (NativeView)
open RwLogAnswers.ScopeAssembly (TransferMeaningInterp)

/-- Reuse the exact historical consume for either scoped route. Its
ready solver callback and owned continuations publish the same assignment
at the component's idle boundary. -/
theorem scoped_row_at_component {State S Reg Matching Read Work : Type}
    {input : InputRegistration} {target root : Usize} {tables : TableSnapshot}
    {marked : Usize → U64} {stamp : U64} {checked : Set Usize}
    (component : ComponentSeal tables marked root stamp checked)
    (active : target ∈ checked) (openTarget : tables.closed target = false)
    (registration : input ∈ registered tables target)
    {read : RuntimeRelay.ReadView State NativeAnswer} {relay : RuntimeRelay.Effects State NativeAnswer}
    {state running : Nat → State} {agenda : Nat → List (queue.Ticketed Work)}
    {offered : Nat → Option Work} {project : Work → GlobalJob} {start final : Nat}
    {route : rwlog_answers.assemble.PortMap}
    (history : RelayHistory input (scopedConsumer target route) read relay state running offered project start final)
    (within : start ≤ final)
    (cursor : ∃ reader, (read.readers (state final) input.source).val[input.reader.val]? = some reader ∧
      reader.next = tables.cursor input)
    (rowCount : (read.rows (state final) input.source).val.length = (tables.rows input.source).val)
    {model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read NativeAnswer}
    {M : Interp} {term : NativeAnswer → NativeView → Pat} {ready : Nat → S → Option NativeAnswer → Prop}
    (handoff : ∀ tick delivered arrival, start ≤ tick → tick < final →
      delivered.route = scopedConsumer target route →
      RuntimeRelay.RelayedAt relay (beforeRelay input read state running tick delivered)
        input.source input.reader delivered arrival (state (tick + 1)) →
      ScopedReady model M delivered.row route (term delivered.row) ready tick final)
    {owner : Work → Option Usize} {key : DemandSemantics.Bindings} {observed : Nat → Set Assignment}
    {external : Assignment}
    (run : ScopedPublicationRun agenda offered owner target final external observed)
    (continues : ∀ tick after candidate, tick < final → ready tick after (some candidate) →
      (model.decode after candidate).ValidInterp M external → ScopeKeyAt route key external →
      ∃ queuedAt, tick < queuedAt ∧ queuedAt ≤ final ∧
        (ScopedPublicationQueued run.ticket ((agenda queuedAt).map (·.work)) run.decode external ∨
          ∃ job ∈ (agenda queuedAt).map (·.work), run.tracked job))
    (fifo : FifoBefore (fun tick => (agenda tick).map (·.work)) offered final)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (accounted : (tables.rowWork target).val = RuntimeProducer.Owed owner target (agenda final) none)
    {row : NativeAnswer} (retained : row ∈ (read.rows (state final) input.source).val)
    (meaning : TransferMeaningInterp M route (inputRow row (term row)) external)
    (keyed : ScopeKeyAt route key external) :
    external ∈ observed final := by
  obtain ⟨current, _⟩ := (component.readers target active openTarget).2 input registration
  have idle : RuntimeProducer.Owed owner target (agenda final) none = 0 := by
    simpa [component.idle target active] using accounted.symm
  obtain ⟨tick, delivered, arrival, since, before, _, routeAt, exactRow, relayed⟩ :=
    history.retained_row_relayed within current cursor rowCount retained
  subst row
  exact RuntimePublication.scoped_payload_at_drain (handoff tick delivered arrival since before routeAt relayed)
    meaning keyed run (fun atTick after candidate _ => continues atTick after candidate) fifo grows idle

/-- This is the choice field of component progress. The two successful
subscribe callbacks may name the same source producer, but each supplies
its own physical Forward receipt and payload coverage. -/
theorem choice_progress_at_component {State Token : Type}
    {tables : TableSnapshot} {checked : Set Usize}
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat} {identify : Usize → GTerm}
    {valid : Usize → Prop} {target pc : Usize} {key : RuntimeDemand.Key}
    {effects : RuntimeActivation.Effects State Token} {before after : State}
    {event : rwlog_graph.activation.Activation} {issued : rwlog_graph.activation.Installed Token}
    (activated : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : RuntimeActivation.InstalledAt effects before target key event issued after)
    {left right : Nat} (instruction : plan.nodes[pc.val]? = some (.choice left right))
    (demand : Usize → Demand) (rows : Demand → Assignment → Prop) (inputOf : Token → InputRegistration)
    (forwarded : ∀ prior next edge token, effects.subscribe prior target edge token next →
      edge.route = .Forward →
      let input := inputOf token
      (input.source ∈ checked ∨ tables.closed input.source = true) ∧
        demand input.source = ⟨edge.demand.instruction.val, RuntimeDemand.decodeBindings identify edge.demand.key⟩ ∧
        ∀ σ, rows (demand input.source) σ → rows ⟨pc.val, RuntimeDemand.decodeBindings identify key⟩ σ) :
    EmptyDemand plan M ⟨pc.val, RuntimeDemand.decodeBindings identify key⟩ ∨
      ((∃ id, (id ∈ checked ∨ tables.closed id = true) ∧
          demand id = ⟨left, RuntimeDemand.decodeBindings identify key⟩) ∧
       (∃ id, (id ∈ checked ∨ tables.closed id = true) ∧
          demand id = ⟨right, RuntimeDemand.decodeBindings identify key⟩) ∧
       ∀ _earlier : Nat, ∃ _later : Nat, ∀ σ,
         rows ⟨left, RuntimeDemand.decodeBindings identify key⟩ σ ∨
           rows ⟨right, RuntimeDemand.decodeBindings identify key⟩ σ →
         rows ⟨pc.val, RuntimeDemand.decodeBindings identify key⟩ σ) := by
  cases event with
  | Empty => exact .inl activated
  | Unit | Equation _ _ | Domain _ | Join _ _ =>
    simp [RuntimeActivation.ActivationAt, instruction] at activated
  | Subscribe lhs rhs =>
    cases rhs with
    | none =>
      cases route : lhs.route <;> simp [RuntimeActivation.ActivationAt, route, instruction] at activated
    | some rhs =>
      obtain ⟨leftForward, rightForward, leftKey, rightKey, lookup⟩ := activated
      have equal := Option.some.inj (lookup.symm.trans instruction)
      injection equal with leftPc rightPc
      cases issued with
      | Independent | Join _ _ => exact False.elim installed
      | Forward leftReader rightReader =>
        cases rightReader with
        | none => exact False.elim installed
        | some rightReader =>
          obtain ⟨between, leftAt, rightAt⟩ := installed
          obtain ⟨availableL, demandL, deliversL⟩ := forwarded before between lhs leftReader leftAt leftForward
          obtain ⟨availableR, demandR, deliversR⟩ := forwarded between after rhs rightReader rightAt rightForward
          have first : demand (inputOf leftReader).source = ⟨left, RuntimeDemand.decodeBindings identify key⟩ := by
            simpa [leftPc, leftKey] using demandL
          have second : demand (inputOf rightReader).source = ⟨right, RuntimeDemand.decodeBindings identify key⟩ := by
            simpa [rightPc, rightKey] using demandR
          refine .inr ⟨⟨(inputOf leftReader).source, availableL, first⟩, ⟨(inputOf rightReader).source, availableR, second⟩,
            fun earlier => ⟨earlier, fun σ premise => ?_⟩⟩
          exact premise.elim (fun found => deliversL σ (first.symm ▸ found))
            (fun found => deliversR σ (second.symm ▸ found))

end Relay

section ScopedProgress

open RuntimeComponent (TableSnapshot InputRegistration)
open RuntimePublication (ProductionAt ScopeKeyAt)
open RuntimeDemand (Key)
open RwLogAnswers.ScopeAssembly (TransferMeaningInterp)
open RwLogAnswers.JoinAssembly (NativeView)

variable {State Token : Type} {tables : TableSnapshot} {checked : Set Usize}
variable {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat} {identify : Usize → GTerm}
variable {valid : Usize → Prop} {target pc : Usize} {key : Key}
variable {effects : RuntimeActivation.Effects State Token} {before after : State}
variable {event : rwlog_graph.activation.Activation} {issued : rwlog_graph.activation.Installed Token}

/-- Match the actual checked activation and installed token of a scoped
instruction, including the case where checked activation refutes its key. -/
private theorem scoped_subscription
    {op : DecodedInstruction} (instruction : plan.nodes[pc.val]? = some op)
    (kind : match op with | .hide _ _ | .call _ _ _ => True | _ => False)
    (activated : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : RuntimeActivation.InstalledAt effects before target key event issued after) :
    EmptyDemand plan M ⟨pc.val, decodeBindings identify key⟩ ∨
      ∃ edge token, effects.subscribe before target edge token after ∧
        RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok (.Subscribe edge none)) := by
  cases event with
  | Empty => exact .inl activated
  | Unit | Equation _ _ | Domain _ | Join _ _ =>
    cases op <;> simp_all [RuntimeActivation.ActivationAt]
  | Subscribe edge optional =>
    cases optional with
    | some second => cases op <;> simp_all [RuntimeActivation.ActivationAt]
    | none =>
      cases issued with
      | Independent | Join _ _ => exact installed.elim
      | Forward token optional =>
        cases optional with
        | none => exact .inr ⟨edge, token, installed, activated⟩
        | some => exact installed.elim

/-- The exact registered physical source is available to the component.
Every witness of the native route in the selected source snapshot has
reached the receiving table by its idle boundary. -/
def ScopedReadAtComponent (tables : TableSnapshot) (checked : Set Usize)
    (M : Interp) (pattern : Nat → Pat) (identify : Usize → GTerm) (pc : Usize) (key : Key)
    (demand : Usize → Demand) (rows : Demand → Assignment → Prop)
    (edge : rwlog_graph.activation.Subscription) (input : InputRegistration) : Prop :=
  (input.source ∈ checked ∨ tables.closed input.source = true) ∧
  demand input.source = ⟨edge.demand.instruction.val, decodeBindings identify edge.demand.key⟩ ∧
  ∀ σ, ProductionAt M pattern identify rows key (.Subscribe edge none) σ →
    rows ⟨pc.val, decodeBindings identify key⟩ σ

/-- The Hide clause of component progress follows the retained source
row at an extension of the same outer assignment. -/
theorem hide_progress_at_component
    (activated : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : RuntimeActivation.InstalledAt effects before target key event issued after)
    {count body : Nat} (instruction : plan.nodes[pc.val]? = some (.hide count body))
    (demand : Usize → Demand) (rows : Demand → Assignment → Prop) (inputOf : Token → InputRegistration)
    (reads : ∀ edge token, effects.subscribe before target edge token after →
      ScopedReadAtComponent tables checked M pattern identify pc key demand rows edge (inputOf token)) :
    EmptyDemand plan M ⟨pc.val, decodeBindings identify key⟩ ∨
      ∃ bodyKey, DemandSemantics.Shifted count (decodeBindings identify key) bodyKey ∧
        (∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demand id = ⟨body, bodyKey⟩) ∧
        ∀ _earlier : Nat, ∃ _later : Nat, ∀ σ (locals : Fin count → GTerm),
          rows ⟨body, bodyKey⟩ (σ.enter locals) → rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  rcases scoped_subscription instruction trivial activated installed with
    pruned | ⟨edge, token, registered, active⟩
  · exact .inl pruned
  cases route : edge.route with
  | Forward | Transport _ _ =>
    simp [RuntimeActivation.ActivationAt, route, instruction] at active
  | Hide width =>
    simp only [RuntimeActivation.ActivationAt, route] at active
    obtain ⟨lookup, _, _, shifted⟩ := active
    have same := Option.some.inj (lookup.symm.trans instruction)
    injection same with widthAt bodyAt
    subst count
    subst body
    obtain ⟨available, demandAt, delivered⟩ := reads edge token registered
    exact .inr ⟨_, shifted, ⟨(inputOf token).source, available, demandAt⟩,
      fun earlier => ⟨earlier, fun σ locals observed =>
        delivered σ (by simpa only [ProductionAt, route] using Exists.intro locals observed)⟩⟩

/-- The Call clause uses the exact installed restriction of the caller
key to the callee ports. The resumed answer still needs the full outer
key, including pins unrelated to either port. -/
theorem call_progress_at_component
    (activated : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : RuntimeActivation.InstalledAt effects before target key event issued after)
    {callee left right : Nat} (instruction : plan.nodes[pc.val]? = some (.call callee left right))
    (demand : Usize → Demand) (rows : Demand → Assignment → Prop) (inputOf : Token → InputRegistration)
    (reads : ∀ edge token, effects.subscribe before target edge token after →
      ScopedReadAtComponent tables checked M pattern identify pc key demand rows edge (inputOf token)) :
    EmptyDemand plan M ⟨pc.val, decodeBindings identify key⟩ ∨
      ∃ bodyKey, DemandSemantics.ProjectsCall (decodeBindings identify key) bodyKey left right ∧
        (∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demand id = ⟨callee, bodyKey⟩) ∧
        ∀ _earlier : Nat, ∃ _later : Nat, ∀ σ τ, DemandSemantics.Holds (decodeBindings identify key) σ →
          τ 0 = σ left → τ 1 = σ right →
          rows ⟨callee, bodyKey⟩ τ → rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  rcases scoped_subscription instruction trivial activated installed with
    pruned | ⟨edge, token, registered, active⟩
  · exact .inl pruned
  cases route : edge.route with
  | Forward | Hide _ =>
    simp [RuntimeActivation.ActivationAt, route, instruction] at active
  | Transport lhs rhs =>
    simp only [RuntimeActivation.ActivationAt, route] at active
    obtain ⟨lookup, _, _, projects⟩ := active
    have same := Option.some.inj (lookup.symm.trans instruction)
    injection same with calleeAt leftAt rightAt
    subst callee
    subst left
    subst right
    obtain ⟨available, demandAt, delivered⟩ := reads edge token registered
    refine .inr ⟨_, projects, ⟨(inputOf token).source, available, demandAt⟩,
      fun earlier => ⟨earlier, fun σ τ pins fromLeft fromRight observed => delivered σ ?_⟩⟩
    rw [ProductionAt, route]
    exact ⟨pins, τ, observed, fromLeft, fromRight⟩

/-- The per-row transfer receipt used by the shared scoped publication
proof covers the entire required production once the physical buffer
supplies a row for the source witness. -/
theorem scoped_rows_cover_production {edge : rwlog_graph.activation.Subscription}
    (rows : Demand → Assignment → Prop) (buffer : List NativeAnswer) (term : NativeAnswer → NativeView → Pat)
    (source : ∀ σ, rows ⟨edge.demand.instruction.val, decodeBindings identify edge.demand.key⟩ σ →
      ObservesRows (fun row => (inputRow row (term row)).ValidInterp M) buffer σ)
    (published : ∀ row ∈ buffer, ∀ σ, match edge.route with
      | .Forward => True
      | .Hide count =>
        TransferMeaningInterp M (.Hide count) (inputRow row (term row)) σ →
        rows ⟨pc.val, decodeBindings identify key⟩ σ
      | .Transport left right =>
        TransferMeaningInterp M (.Transport left right) (inputRow row (term row)) σ →
        ScopeKeyAt (.Transport left right) (decodeBindings identify key) σ →
        rows ⟨pc.val, decodeBindings identify key⟩ σ) :
    ∀ σ, ProductionAt M pattern identify rows key (.Subscribe edge none) σ →
      rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  intro σ witnessed
  cases route : edge.route with
  | Forward =>
    simp [ProductionAt, route] at witnessed
  | Hide count =>
    rw [ProductionAt, route] at witnessed
    obtain ⟨locals, observed⟩ := witnessed
    obtain ⟨row, member, holds⟩ := source _ observed
    have projected := published row member σ
    rw [route] at projected
    exact projected ⟨σ.enter locals, holds, Optimized.Assignment.enter_outer σ locals⟩
  | Transport left right =>
    rw [ProductionAt, route] at witnessed
    obtain ⟨keyed, inner, observed, portLeft, portRight⟩ := witnessed
    obtain ⟨row, member, holds⟩ := source _ observed
    have projected := published row member σ
    rw [route] at projected
    exact projected ⟨inner, holds, portLeft, portRight⟩ keyed

end ScopedProgress

section PrimitiveProgress

open RuntimeActivation (ActivationAt Effects InstalledAt)
open RuntimeDemand (Key)
open DemandSemantics (Holds)
open RuntimePrimitiveService (PrimitiveOp)
open RwLogAnswers.JoinAssembly (NativeView)

variable {State Token : Type} {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
variable {identify : Usize → GTerm} {valid : Usize → Prop} {target pc : Usize} {key : Key}
variable {effects : Effects State Token} {before after : State}
variable {event : rwlog_graph.activation.Activation} {issued : rwlog_graph.activation.Installed Token}

/-- Read the completed Unit publication at the selected seal. Checked
pruning rules out every keyed Unit witness at the same instruction. -/
theorem unit_progress_at_component
    (activated : ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : InstalledAt effects before target key event issued after)
    (instruction : plan.nodes[pc.val]? = some .unit)
    (rows : Demand → Assignment → Prop)
    (published : effects.unit before target key after →
      ∀ σ, Allowed plan M ⟨pc.val, decodeBindings identify key⟩ 0 σ →
        rows ⟨pc.val, decodeBindings identify key⟩ σ) :
    ∃ _later : Nat, ∀ σ, Holds (decodeBindings identify key) σ →
      rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  refine ⟨0, fun σ keyed => ?_⟩
  have source : Allowed plan M ⟨pc.val, decodeBindings identify key⟩ 0 σ :=
    ⟨keyed, .unit instruction⟩
  cases event with
  | Empty => exact (activated 0 σ source).elim
  | Unit =>
    cases issued with
    | Independent => exact published installed σ source
    | Forward _ _ | Join _ _ => exact installed.elim
  | Equation _ _ | Domain _ | Join _ _ =>
    simp [ActivationAt, instruction] at activated
  | Subscribe edge optional =>
    cases optional with
    | some => simp [ActivationAt, instruction] at activated
    | none => cases route : edge.route <;> simp [ActivationAt, route, instruction] at activated

/-- The exact two installed equation handles are decoded by the shared
solver. Its keyed publication supplies the equation clause at the seal. -/
theorem equation_progress_at_component
    (activated : ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : InstalledAt effects before target key event issued after)
    {lhs rhs : Pat} (instruction : plan.nodes[pc.val]? = some (.equation lhs rhs))
    (rows : Demand → Assignment → Prop)
    (published : ∀ left right, effects.equation before target left right after →
      ∃ term : NativeView → Pat, term ⟨left, 0#usize⟩ = pattern left.val ∧
        term ⟨right, 0#usize⟩ = pattern right.val ∧
        ∀ σ, Holds (decodeBindings identify key) σ → (PrimitiveOp.equation left right).Holds term M σ →
          rows ⟨pc.val, decodeBindings identify key⟩ σ) :
    ∃ _later : Nat, ∀ σ, Holds (decodeBindings identify key) σ → lhs.bind σ = rhs.bind σ →
      rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  refine ⟨0, fun σ keyed equality => ?_⟩
  cases event with
  | Empty => exact (activated 0 σ ⟨keyed, .equation instruction equality⟩).elim
  | Equation left right =>
    have exactInstruction : plan.nodes[pc.val]? = some (.equation (pattern left.val) (pattern right.val)) :=
      activated
    have source := Option.some.inj (exactInstruction.symm.trans instruction)
    injection source with leftAt rightAt
    cases issued with
    | Independent =>
      obtain ⟨term, leftRead, rightRead, covered⟩ := published left right installed
      exact covered σ keyed (by simpa [PrimitiveOp.Holds, leftRead, rightRead, leftAt, rightAt] using equality)
    | Forward _ _ | Join _ _ => exact installed.elim
  | Unit | Domain _ | Join _ _ =>
    simp [ActivationAt, instruction] at activated
  | Subscribe edge optional =>
    cases optional with
    | some => simp [ActivationAt, instruction] at activated
    | none => cases route : edge.route <;> simp [ActivationAt, route, instruction] at activated

/-- The installed Domain preserves its original guard under the shared
solver's source interpretation and the actual destination key. -/
theorem domain_progress_at_component
    (activated : ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : InstalledAt effects before target key event issued after)
    {constraint : Pat} (instruction : plan.nodes[pc.val]? = some (.domain constraint))
    (rows : Demand → Assignment → Prop)
    (published : ∀ guard, effects.domain before target guard after →
      ∃ term : NativeView → Pat, term ⟨guard, 0#usize⟩ = pattern guard.val ∧
        ∀ σ, Holds (decodeBindings identify key) σ → (PrimitiveOp.domain guard).Holds term M σ →
          rows ⟨pc.val, decodeBindings identify key⟩ σ) :
    ∃ _later : Nat, ∀ σ, Holds (decodeBindings identify key) σ → constraint.bind σ ∈ M →
      rows ⟨pc.val, decodeBindings identify key⟩ σ := by
  refine ⟨0, fun σ keyed accepted => ?_⟩
  cases event with
  | Empty => exact (activated 0 σ ⟨keyed, .domain instruction accepted⟩).elim
  | Domain guard =>
    have exactInstruction : plan.nodes[pc.val]? = some (.domain (pattern guard.val)) := activated
    have source := Option.some.inj (exactInstruction.symm.trans instruction)
    injection source with guardAt
    cases issued with
    | Independent =>
      obtain ⟨term, guardRead, covered⟩ := published guard installed
      exact covered σ keyed (by simpa [PrimitiveOp.Holds, guardRead, guardAt] using accepted)
    | Forward _ _ | Join _ _ => exact installed.elim
  | Unit | Equation _ _ | Join _ _ =>
    simp [ActivationAt, instruction] at activated
  | Subscribe edge optional =>
    cases optional with
    | some => simp [ActivationAt, instruction] at activated
    | none => cases route : edge.route <;> simp [ActivationAt, route, instruction] at activated

end PrimitiveProgress

end RwLogVerified.RuntimeSnapshot
