import RwLog.Runtime.ScopedPublication
import RwLogAnswers.ScopeAssembly
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeConsume
import RwLogVerified.RuntimeFairDelivery
import RwLogVerified.RuntimeKeyRestriction
import RwLogVerified.RuntimePublicationKey
import RwLogVerified.RuntimeProducer
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeRowArena

namespace RwLogVerified.RuntimePublication

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog RwLog.Optimized RwLog.Runtime
open ScopedEngineCorrect RuntimePublicationKey
open Aeneas.Std.alloc.vec (Vec)
open publication (PublishPhase)

def ObservesRows {Row : Type} (decode : Row → Assignment → Prop)
    (rows : List Row) (σ : Assignment) : Prop :=
  ∃ row ∈ rows, decode row σ

def nativeRowKey (row : rwlog_answers.Answer) : List publication.KeyCell :=
  remaining ⟨row.width, row.columns.val, row.constraints.val⟩ .Width

/-- Equal native publication keys preserve the denotation of a retained
row under the same append-only arena interpretation. -/
theorem native_key_denotation (M : Interp) (term : Usize → RwLogAnswers.JoinAssembly.NativeView → Pat)
    {first second : rwlog_answers.Answer} (same : nativeRowKey first = nativeRowKey second)
    (σ : Assignment) :
    (RwLogAnswers.ScopeAssembly.inputRow first (term first.width)).ValidInterp M σ ↔
      (RwLogAnswers.ScopeAssembly.inputRow second (term second.width)).ValidInterp M σ := by
  have shape : RowKey.mk first.width first.columns.val first.constraints.val =
      RowKey.mk second.width second.columns.val second.constraints.val := row_key_injective same
  have width := congrArg RowKey.width shape
  have cols := congrArg RowKey.columns shape
  have guards := congrArg RowKey.constraints shape
  change first.width = second.width at width
  change first.columns.val = second.columns.val at cols
  change first.constraints.val = second.constraints.val at guards
  simp only [RwLogAnswers.ScopeAssembly.inputRow, width, cols, guards]

def Updated {Row : Type} (before : Demand → Assignment → Prop) (target : Demand)
    (rows : List Row) (decode : Row → Assignment → Prop) (demand : Demand) (σ : Assignment) : Prop :=
  (demand = target ∧ ObservesRows decode rows σ) ∨ (demand ≠ target ∧ before demand σ)

/-- A row observed after the native commit was already retained or carries
the candidate's keyed inference receipt. -/
theorem commit_publication_step {Row : Type} (plan : DecodedPlan) (M : Interp)
    (before : Demand → Assignment → Prop) (target : Demand) (decode : Row → Assignment → Prop)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row) (readers : Usize)
    (row : Row) (debt : Outstanding) (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path)
    (retained : ∀ σ, ObservesRows decode rows.val σ → before target σ)
    (justified : ∀ σ, decode row σ → Publication plan M before target σ) :
    publication.commit_leaf leaves path rows readers row debt ⦃ result =>
      PublicationStep plan M before (Updated before target result.2.2.val decode) ⦄ := by
  apply WP.spec_mono (commit_indexed_spec edges keyOf leaves path rows readers row debt ordered root indexed walk)
  rintro ⟨result, updatedLeaves, updatedRows⟩ checked demand σ observed
  rcases observed with ⟨same, stored, member, semantics⟩ | ⟨_, old⟩
  · subst demand
    have inRows : stored ∈ updatedRows.val := member
    have origin : stored ∈ rows.val ∨ stored = row := by
      cases result with
      | Err _ =>
        have old : updatedRows.val = rows.val := checked.2
        exact Or.inl (old ▸ inRows)
      | Ok record =>
        have rowsChanged : match record.publication with
          | .Duplicate => updatedRows.val = rows.val ∧ ∃ old ∈ rows.val, keyOf old = keyOf row
          | .Appended index _ => updatedRows.val = rows.val ++ [row] ∧ index.val = rows.val.length :=
          checked.2
        cases applied : record.publication with
        | Duplicate =>
          rw [applied] at rowsChanged
          exact Or.inl (rowsChanged.1 ▸ inRows)
        | Appended index limit =>
          rw [applied] at rowsChanged
          rw [rowsChanged.1, List.mem_append, List.mem_singleton] at inRows
          exact inRows
    rcases origin with old | rfl
    · exact Or.inl (retained σ ⟨stored, old, semantics⟩)
    · exact Or.inr (justified σ semantics)
  · exact Or.inl old

private theorem committed_denotation {Row : Type} (decode : Row → Assignment → Prop)
    (keyOf : Row → List publication.KeyCell)
    (sameDenotation : ∀ first second, keyOf first = keyOf second →
      ∀ σ, decode first σ ↔ decode second σ)
    {old new : List Row} {row : Row} {record : delivery.Committed}
    (changed : CommitRows keyOf old new row (.Ok record)) (σ : Assignment) :
    ObservesRows decode new σ ↔ ObservesRows decode old σ ∨ decode row σ := by
  simp only [CommitRows] at changed
  cases event : record.publication with
  | Duplicate =>
    rw [event] at changed
    obtain ⟨retained, previous, member, keyEq⟩ := changed
    rw [retained]
    exact ⟨Or.inl, fun accepted => accepted.elim id
      (fun fresh => ⟨previous, member, (sameDenotation previous row keyEq σ).mpr fresh⟩)⟩
  | Appended index limit =>
    rw [event] at changed
    rw [changed.1]
    constructor
    · rintro ⟨stored, member, holds⟩
      rcases List.mem_append.mp member with earlier | added
      · exact Or.inl ⟨stored, earlier, holds⟩
      · rcases List.mem_singleton.mp added with rfl
        exact Or.inr holds
    · rintro (⟨stored, earlier, holds⟩ | added)
      · exact ⟨stored, List.mem_append.mpr (.inl earlier), holds⟩
      · exact ⟨row, List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)), added⟩

/-- Successful publication covers the full candidate denotation. A
duplicate uses the retained row selected by the trie. -/
theorem commit_covers {Row : Type} (decode : Row → Assignment → Prop)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (sameDenotation : ∀ first second, keyOf first = keyOf second →
      ∀ σ, decode first σ ↔ decode second σ)
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row) (readers : Usize)
    (row : Row) (debt : Outstanding) (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path) :
    publication.commit_leaf leaves path rows readers row debt ⦃ result =>
      ∀ record, result.1 = .Ok record → ∀ σ,
        ObservesRows decode result.2.2.val σ ↔ ObservesRows decode rows.val σ ∨ decode row σ ⦄ := by
  apply WP.spec_mono (commit_indexed_spec edges keyOf leaves path rows readers row debt ordered root indexed walk)
  rintro ⟨outcome, _, _⟩ checked record returned σ
  change outcome = .Ok record at returned
  subst outcome
  exact committed_denotation decode keyOf sameDenotation checked.2 σ

/-- The guarded leaf publication has the same indexed row effect as its
commit. A duplicate keeps an existing row with the complete held key. -/
theorem publish_leaf_rows_spec {Row Work Queue : Type}
    (construct : delivery.DeliveryWork Work)
    (project : Work → RwLog.Runtime.DeliveryInvariant.GlobalJob)
    (constructs : RuntimeDeliveryInvariant.WakeWorkAt construct project)
    (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (view : Queue → List (queue.Ticketed Work)) (law : RuntimeQueue.FifoAt fifo view)
    (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding) (target : Usize) (storage : Queue) (issued : U64)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (ordered : Ordered edges leaves.val.length) (_root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path) :
    publication.publish_leaf construct fifo closed leaves path rows readers row debt target storage issued
      ⦃ out => ∀ event, out.1 = .Ok event →
        ∃ record : delivery.Committed, record.publication = event ∧
          CommitRows keyOf rows.val out.2.2.1.val row (.Ok record) ⦄ := by
  apply WP.spec_mono (RuntimeDeliveryInvariant.publish_leaf_service_spec construct project constructs
    fifo view law closed leaves path rows readers row debt target storage issued)
  intro out receipt event returned
  obtain ⟨before, after, record, read, written, committed, same, _, _⟩ := receipt.1.2.2 event returned
  exact ⟨record, same, (indexed_write edges keyOf leaves out.2.1 path rows out.2.2.1 readers row debt
    ordered indexed walk (.Ok record) before after read written committed).2⟩

/-- The projected row describes exactly the same extension as the graph's
finite local environment. -/
private theorem enter_of_agrees (outer inner : Assignment) (count : Nat)
    (agrees : ∀ i, inner (i + count) = outer i) :
    inner = outer.enter (fun i : Fin count => inner i.val) := by
  funext slot
  by_cases localSlot : slot < count
  · simp [Optimized.Assignment.enter, localSlot]
  · have outerSlot : slot - count + count = slot := Nat.sub_add_cancel (Nat.le_of_not_gt localSlot)
    simpa [Optimized.Assignment.enter, localSlot, outerSlot] using agrees (slot - count)

/-- A completed port transfer supplies the precise source premise for a
publication. The call's final key match accounts for its outer restriction. -/
theorem map_publication (plan : DecodedPlan) (M : Interp)
    (before : Demand → Assignment → Prop) (demand : Demand)
    (row : RwLogAnswers.Row) (route : rwlog_answers.assemble.PortMap)
    (installed : match route with
      | .Hide count => ∃ body key, plan.nodes[demand.pc]? = some (.hide count.val body) ∧
        DemandSemantics.Shifted count.val demand.key key ∧
        ∀ τ, row.ValidInterp M τ → before ⟨body, key⟩ τ
      | .Transport left right => ∃ body key, plan.nodes[demand.pc]? = some (.call body left.val right.val) ∧
        ∀ τ, row.ValidInterp M τ → before ⟨body, key⟩ τ)
    {σ : Assignment} (meaning : RwLogAnswers.ScopeAssembly.TransferMeaningInterp M route row σ)
    (keyed : match route with
      | .Hide _ => True
      | .Transport _ _ => DemandSemantics.Holds demand.key σ) :
    Publication plan M before demand σ := by
  cases route with
  | Hide count =>
    obtain ⟨body, key, registered, shift, input⟩ := installed
    obtain ⟨inner, valid, agrees⟩ := meaning
    exact .hide registered shift (enter_of_agrees σ inner count.val agrees ▸ input inner valid)
  | Transport left right =>
    obtain ⟨body, key, registered, input⟩ := installed
    obtain ⟨inner, valid, lhs, rhs⟩ := meaning
    exact .call registered keyed lhs rhs (input inner valid)

open RuntimeDemand (Key decodeBindings)

private def decodedDemand (identify : Usize → GTerm) (demand : rwlog_graph.activation.Demand) : Demand :=
  ⟨demand.instruction.val, decodeBindings identify demand.key⟩

/-- The exact relation a captured producer applies to its operands.
This observation includes ground restrictions and all installed routes. -/
def ProductionAt (M : Interp) (pattern : Nat → Pat) (identify : Usize → GTerm)
    (before : Demand → Assignment → Prop) (key : Key)
    (event : rwlog_graph.activation.Activation) (σ : Assignment) : Prop :=
  match event with
  | .Empty => False
  | .Unit => DemandSemantics.Holds (decodeBindings identify key) σ
  | .Equation left right =>
      DemandSemantics.Holds (decodeBindings identify key) σ ∧ (pattern left.val).bind σ = (pattern right.val).bind σ
  | .Domain term => DemandSemantics.Holds (decodeBindings identify key) σ ∧ (pattern term.val).bind σ ∈ M
  | .Join left right => before (decodedDemand identify left) σ ∧ before (decodedDemand identify right) σ
  | .Subscribe first (some second) => before (decodedDemand identify first.demand) σ ∨
      before (decodedDemand identify second.demand) σ
  | .Subscribe first none =>
    match first.route with
    | .Forward => False
    | .Hide count => ∃ hidden : Fin count.val → GTerm, before (decodedDemand identify first.demand) (σ.enter hidden)
    | .Transport left right => DemandSemantics.Holds (decodeBindings identify key) σ ∧
        ∃ inner, before (decodedDemand identify first.demand) inner ∧
          inner 0 = σ left.val ∧ inner 1 = σ right.val

/-- The real graph activation receipt authorizes the candidate relation for
every producer. Source support follows by induction on native publications. -/
theorem activated_production {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {pc : Usize} {key : Key} {valid : Usize → Prop}
    {event : rwlog_graph.activation.Activation}
    (checked : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    {before : Demand → Assignment → Prop} {σ : Assignment}
    (observed : ProductionAt M pattern identify before key event σ) :
    Publication plan M before ⟨pc.val, decodeBindings identify key⟩ σ := by
  cases event with
  | Empty => exact False.elim observed
  | Unit => exact .unit checked observed
  | Equation left right => exact .equation checked observed.1 observed.2
  | Domain term => exact .domain checked observed.1 observed.2
  | Join left right =>
    obtain ⟨instruction, producers⟩ := checked
    have ⟨_, optional, narrowed, _, _, _⟩ := producers.2.2.2.2.1
    exact .both instruction narrowed observed.1 observed.2
  | Subscribe first optional =>
    cases optional with
    | some second =>
      obtain ⟨_, _, leftKey, rightKey, instruction⟩ := checked
      rcases observed with fromLeft | fromRight
      · exact .choiceLeft instruction (by simpa [decodedDemand, leftKey] using fromLeft)
      · exact .choiceRight instruction (by simpa [decodedDemand, rightKey] using fromRight)
    | none =>
      cases route : first.route with
      | Forward => simp [ProductionAt, route] at observed
      | Hide count =>
        simp only [RuntimeActivation.ActivationAt, route] at checked
        simp only [ProductionAt, route] at observed
        obtain ⟨hidden, row⟩ := observed
        exact .hide checked.1 checked.2.2.2 row
      | Transport left right =>
        simp only [RuntimeActivation.ActivationAt, route] at checked
        simp only [ProductionAt, route] at observed
        obtain ⟨keyed, inner, row, lhs, rhs⟩ := observed
        exact .call checked.1 keyed lhs rhs row

open RuntimeDeliveryInvariant (WakeWorkAt snapshot owed publish_leaf_healthy publish_leaf_service_spec)
open RwLog.Runtime.DeliveryInvariant (GlobalJob Healthy)

/-- The live publish-and-wake operation preserves the trie and reader
invariants, carries source support forward, and covers the entire result
of the row operation on a successful commit. -/
theorem publish_row_operation {Route Row Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (project : Work → GlobalJob)
    (constructs : WakeWorkAt construct project)
    (queueLaw : queue.Fifo Queue (queue.Ticketed Work)) (view : Queue → List (queue.Ticketed Work))
    (law : RuntimeQueue.FifoAt queueLaw view)
    (plan : DecodedPlan) (M : Interp) (before : Demand → Assignment → Prop)
    (target : Demand) (decode : Row → Assignment → Prop) (operation : Assignment → Prop)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Vec (delivery.Reader Route)) (candidate : Row) (debt : Outstanding)
    (source : Usize) (pending : Queue) (ticket : U64)
    (ordered : Ordered edges leaves.val.length) (_root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf candidate) path)
    (sameDenotation : ∀ first second, keyOf first = keyOf second →
      ∀ σ, decode first σ ↔ decode second σ)
    (retained : ∀ σ, ObservesRows decode rows.val σ ↔ before target σ)
    (reduced : ∀ σ, decode candidate σ ↔ operation σ)
    (receipt : ∀ σ, operation σ → Publication plan M before target σ)
    (other : Nat)
    (healthy : Healthy (snapshot rows.val.length readers.val source.val
      ((view pending).map (fun entry => project entry.work))))
    (exactBefore : debt.deliveries.val = owed rows.val.length readers.val + other) :
    publication.publish_leaf construct queueLaw closed leaves path rows readers.len candidate debt source pending ticket ⦃ out =>
      PublicationStep plan M before (Updated before target out.2.2.1.val decode) ∧
      ∀ published, out.1 = .Ok published →
        RowsIndexed edges keyOf out.2.1.val out.2.2.1.val ∧
        out.2.2.2.1.deliveries.val = owed out.2.2.1.val.length readers.val + other ∧
        Healthy (snapshot out.2.2.1.val.length readers.val source.val
          ((view out.2.2.2.2.1).map (fun entry => project entry.work))) ∧
        ∀ σ, ObservesRows decode out.2.2.1.val σ ↔ before target σ ∨ operation σ ⦄ := by
  have service := publish_leaf_service_spec construct project constructs queueLaw view law closed leaves path rows
    readers.len candidate debt source pending ticket
  have readersSafe := publish_leaf_healthy construct project constructs queueLaw view law closed leaves path rows
    readers candidate debt source pending ticket other healthy exactBefore
  refine WP.spec_mono (WP.spec_and service readersSafe) ?_
  rintro ⟨result, installed, finalRows, updated, queued, issued⟩ ⟨⟨run, _⟩, preserved⟩
  constructor
  · intro demand σ seen
    rcases seen with ⟨rfl, row, member, meaning⟩ | ⟨_, prior⟩
    · have present : row ∈ finalRows.val := member
      rcases run.1 with unchanged | appended
      · exact Or.inl ((retained σ).mp ⟨row, unchanged ▸ present, meaning⟩)
      · rw [appended, List.mem_append, List.mem_singleton] at present
        rcases present with old | rfl
        · exact Or.inl ((retained σ).mp ⟨row, old, meaning⟩)
        · exact Or.inr (receipt σ ((reduced σ).mp meaning))
    · exact Or.inl prior
  · intro published returned
    have ⟨old, next, record, read, written, committed, _, _, _⟩ := run.2.2 published returned
    have ⟨trie, changed⟩ := indexed_write edges keyOf leaves installed path rows finalRows readers.len
      candidate debt ordered indexed walk (.Ok record) old next read written committed
    have ⟨debtExact, readersHealthy⟩ := preserved published returned
    refine ⟨trie, debtExact, readersHealthy, fun σ => ?_⟩
    rw [committed_denotation decode keyOf sameDenotation changed σ, retained, reduced]

/-- Read and write effects of one native publication dispatch. -/
structure PublicationEffects (State Row Error : Type) where
  advance : State → Usize → Usize → PublishPhase → Row →
    core.result.Result (Option (Usize × PublishPhase)) Error → State → Prop
  resume : State → Usize → publication.RowPublication Row → core.result.Result Unit Error → State → Prop
  commit : State → Usize → Usize → Row → core.result.Result delivery.Publication Error → State → Prop

structure PublicationHostAt {State Row Error : Type}
    (native : publication.PublicationHost State Row Error) (view : PublicationEffects State Row Error) : Prop where
  advance : ∀ state target path phase row, native.advance_publication_key state target path phase row
    ⦃ (result, after) => view.advance state target path phase row result after ⦄
  resume : ∀ state target next, native.resume_publication state target next
    ⦃ (result, after) => view.resume state target next result after ⦄
  commit : ∀ state target path row, native.commit_publication_leaf state target path row
    ⦃ (result, after) => view.commit state target path row result after ⦄

def PublicationDispatchAt {State Row Error : Type} (view : PublicationEffects State Row Error)
    (before : State) (target : Usize) (state : publication.RowPublication Row)
    (result : core.result.Result publication.PublicationProgress Error) (after : State) : Prop :=
  ∃ advanced stepped, view.advance before target state.path state.phase state.row advanced stepped ∧
    match advanced with
    | .Err error => result = .Err error ∧ after = stepped
    | .Ok (some (path, next)) =>
      ∃ resumed, view.resume stepped target {state with path, phase := next} resumed after ∧
        result = match resumed with
          | .Err error => .Err error
          | .Ok _ => .Ok (.Indexed next)
    | .Ok none =>
      ∃ committed, view.commit stepped target state.path state.row committed after ∧
        result = match committed with
          | .Err error => .Err error
          | .Ok .Duplicate => .Ok .Duplicate
          | .Ok (.Appended index _) => .Ok (.Published index)

/-- The extracted handler resumes the exact row and publication ID with
only the path and phase updated. A completed key instead commits the
held row at the same table and path. -/
theorem service_publication_spec {State Row Error : Type} (native : publication.PublicationHost State Row Error)
    (view : PublicationEffects State Row Error) (laws : PublicationHostAt native view)
    (before : State) (target : Usize) (state : publication.RowPublication Row) :
    publication.service_publication native before target state
      ⦃ (result, after) => PublicationDispatchAt view before target state result after ⦄ := by
  unfold publication.service_publication
  step with laws.advance before target state.path state.phase state.row as ⟨advance, stepped, walked⟩
  cases advance with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      Std.bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨.Err error, stepped, walked, rfl, rfl⟩
  | Ok progress =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases progress with
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      step with laws.resume stepped target {state with path, phase} as ⟨resumed, after, queued⟩
      cases resumed with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          Std.bind_ok, bind_tc_ok, WP.spec_ok]
        exact ⟨.Ok (some (path, phase)), stepped, walked, .Err error, queued, rfl⟩
      | Ok done =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨.Ok (some (path, phase)), stepped, walked, .Ok done, queued, rfl⟩
    | none =>
      step with laws.commit stepped target state.path state.row as ⟨committed, after, published⟩
      cases committed with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          Std.bind_ok, bind_tc_ok, WP.spec_ok]
        exact ⟨.Ok none, stepped, walked, .Err error, published, rfl⟩
      | Ok leaf =>
        cases leaf with
        | Duplicate =>
          simp only [Std.bind_ok, WP.spec_ok]
          exact ⟨.Ok none, stepped, walked, .Ok .Duplicate, published, rfl⟩
        | Appended row readers =>
          simp only [Std.bind_ok, WP.spec_ok]
          exact ⟨.Ok none, stepped, walked, .Ok (.Appended row readers), published, rfl⟩

def PublicationServiceAt {Work : Type} (key : RowKey)
    (ticket : Usize → PublishPhase → Work) (pending : Nat → List Work)
    (candidate : Set Assignment) (observed : Nat → Set Assignment)
    (tick : Nat) (path : Usize) (phase : PublishPhase) : Prop :=
  ∃ step, Receipt key phase step ∧
    match step with
    | .Cell _ next => ∃ child, ticket child next ∈ pending (tick + 1)
    | .Skip next => ticket path next ∈ pending (tick + 1)
    | .Finish => candidate ⊆ observed (tick + 1)

/-- Interpret a successful handler dispatch as the existing FIFO
publication receipt. The scheduler uses the exact resumed payload;
the final leaf commit has the complete held key. -/
theorem PublicationDispatchAt.service_at {State Row Error Index Work : Type}
    {view : PublicationEffects State Row Error} {before after : State}
    {target : Usize} {state : publication.RowPublication Row} {result : publication.PublicationProgress}
    (dispatched : PublicationDispatchAt view before target state (.Ok result) after)
    (key : RowKey) (visited : List publication.KeyCell)
    (edges : Index → Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (rows : List Row) (leaves : State → Vec (Option Usize)) (index : State → Index)
    (ticket : Usize → publication.RowPublication Row → Work) (pending : Nat → List Work)
    (candidate : Set Assignment) (observed : Nat → Set Assignment) (tick : Nat)
    (advanced : ∀ continuation stepped,
      view.advance before target state.path state.phase state.row (.Ok continuation) stepped →
      KeyAdvanceAt edges keyOf rows (leaves before) (index before) state.path key state.phase visited
        (.Ok continuation, leaves stepped, index stepped))
    (queued : ∀ stepped next, view.resume stepped target next (.Ok ()) after → ticket target next ∈ pending (tick + 1))
    (covered : ∀ stepped published, Walk (edges (index stepped)) 0#usize (remaining key .Width) state.path →
      view.commit stepped target state.path state.row (.Ok published) after → candidate ⊆ observed (tick + 1)) :
    PublicationServiceAt key (fun path phase => ticket target {state with path, phase})
      pending candidate observed tick state.path state.phase := by
  obtain ⟨outcome, stepped, walked, routed⟩ := dispatched
  cases outcome with
  | Err error => cases routed.1
  | Ok continuation =>
    have cursor := advanced continuation stepped walked
    cases continuation with
    | none =>
      obtain ⟨leaf, committed, returned⟩ := routed
      cases leaf with
      | Err error => cases returned
      | Ok published =>
        obtain ⟨_, _, _, _, rank, complete, _, _⟩ := cursor
        have terminal : Receipt key state.phase .Finish := by
          cases phase : state.phase <;>
            simp [phase, Receipt, remaining, work, separators] at rank ⊢
        exact ⟨.Finish, terminal, covered stepped published complete committed⟩
    | some next =>
      obtain ⟨path, phase⟩ := next
      obtain ⟨result, resumed, returned⟩ := routed
      cases result with
      | Err error => cases returned
      | Ok done =>
        cases done
        have waiting := queued stepped _ resumed
        obtain ⟨_, _, _, _, consumed, _, _, _, read⟩ := cursor
        cases consumed with
        | none =>
          obtain ⟨skipped, same, _, _⟩ := read
          exact ⟨.Skip phase, skipped, same ▸ waiting⟩
        | some cell => exact ⟨.Cell cell phase, read, path, waiting⟩

/-- Projections of the publication handler and the scheduler's subsequent
retirement and closure check. The key and commit receipts concern only
the target table in the callback. -/
structure PublicationReadout {State Job Reduce Key Effect Error Queue : Type}
    (service : RuntimeProducer.ServiceView State
      (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key) Effect Error)
    (pending : State → List (queue.Ticketed (producer.Work Job
      (publication.RowPublication rwlog_answers.Answer) Reduce Key)))
    (construct : delivery.DeliveryWork (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key))
    (fifo : queue.Fifo Queue (queue.Ticketed (producer.Work Job
      (publication.RowPublication rwlog_answers.Answer) Reduce Key))) where
  Index : Type
  events : PublicationEffects State rwlog_answers.Answer Error
  host : publication.PublicationHost State rwlog_answers.Answer Error
  hostLaws : PublicationHostAt host events
  operations : publication.EdgeIndex Index
  edges : Index → Edge → Option Usize
  edgeLaws : IndexAt operations edges
  index : State → Usize → Index
  leaves : State → Usize → Vec (Option Usize)
  rows : State → Usize → Vec rwlog_answers.Answer
  visited : State → Usize → publication.RowPublication rwlog_answers.Answer → List publication.KeyCell
  project : producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key →
    RwLog.Runtime.DeliveryInvariant.GlobalJob
  constructLaws : RuntimeDeliveryInvariant.WakeWorkAt construct project
  queueView : Queue → List (queue.Ticketed (producer.Work Job
    (publication.RowPublication rwlog_answers.Answer) Reduce Key))
  fifoLaw : RuntimeQueue.FifoAt fifo queueView
  dispatch : ∀ before target held effect after,
    service.dispatched before (.Publish target held) (.Ok effect) after →
    ∃ result, publication.service_publication host before target held = .ok (.Ok result, after)
  advance : ∀ before target held continuation stepped,
    events.advance before target held.path held.phase held.row (.Ok continuation) stepped →
    Ordered (edges (index before target)) (leaves before target).val.length ∧
    RowsIndexed (edges (index before target)) nativeRowKey (leaves before target).val (rows before target).val ∧
    Traversed ⟨held.row.width, held.row.columns.val, held.row.constraints.val⟩ held.phase (visited before target held) ∧
    Walk (edges (index before target)) 0#usize (visited before target held) held.path ∧
    publication.advance_key operations (leaves before target) (index before target) held.path
      held.row.width held.row.columns.deref held.row.constraints.deref held.phase =
      .ok (.Ok continuation, leaves stepped target, index stepped target)
  resume : ∀ before target held after,
    events.resume before target held (.Ok ()) after →
    ∃ issued next owner afterOwner probe afterProbe,
      RuntimeProducer.AdmissionAt (pending before) issued (.Publish target held) owner probe (.Ok ())
        (pending after) afterProbe next afterOwner
  commit : ∀ before target path row event after,
    events.commit before target path row (.Ok event) after →
    Ordered (edges (index before target)) (leaves before target).val.length ∧
    0 < (leaves before target).val.length ∧
    RowsIndexed (edges (index before target)) nativeRowKey (leaves before target).val (rows before target).val ∧
    ∃ closed readers debt waiting issued nextLeaves nextDebt nextWaiting nextIssued,
      publication.publish_leaf construct fifo closed (leaves before target) path (rows before target)
        readers row debt target waiting issued =
        .ok (.Ok event, nextLeaves, rows after target, nextDebt, nextWaiting, nextIssued)
  retireQueue : ∀ before target remaining after, service.installed before target remaining after →
    pending after = pending before
  closeQueue : RuntimeRelay.ClosureQueueAt service.closure pending
  retireRows : ∀ before target remaining after, service.installed before target remaining after →
    (rows after target).val = (rows before target).val
  closeRows : ∀ before target after, service.checked before target (.Ok ()) after →
    (rows before target).val <+: (rows after target).val

/-- A successful native service yields the next queued cursor or a row
whose structural key covers the submitted candidate at the tick boundary. -/
theorem PublicationReadout.serviced {State Job Reduce Key Effect Error Queue : Type}
    {service : RuntimeProducer.ServiceView State
      (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key) Effect Error}
    {pending : State → List (queue.Ticketed (producer.Work Job
      (publication.RowPublication rwlog_answers.Answer) Reduce Key))}
    {construct : delivery.DeliveryWork (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key)}
    {fifo : queue.Fifo Queue (queue.Ticketed (producer.Work Job
      (publication.RowPublication rwlog_answers.Answer) Reduce Key))}
    (readout : PublicationReadout service pending construct fifo)
    {before : State} {state : Nat → State} {tick : Nat}
    {target : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {invalid : Error} {effect : Effect}
    (owns : service.owner (.Publish target held) = some target)
    (ran : RuntimeProducer.ServiceStep service before (.Publish target held) invalid (.Ok effect) (state (tick + 1)))
    (decode : rwlog_answers.Answer → Assignment → Prop) (candidate : Set Assignment) (observed : Nat → Set Assignment)
    (valid : candidate ⊆ decode held.row)
    (sameKey : ∀ first second, nativeRowKey first = nativeRowKey second →
      ∀ σ, decode first σ ↔ decode second σ)
    (retained : ∀ σ, ObservesRows decode (readout.rows (state (tick + 1)) target).val σ → observed (tick + 1) σ) :
    PublicationServiceAt ⟨held.row.width, held.row.columns.val, held.row.constraints.val⟩
      (fun path phase => producer.Work.Publish target {held with path, phase})
      (fun time => (pending (state time)).map (·.work)) candidate observed tick held.path held.phase := by
  generalize resultEq : (core.result.Result.Ok effect : core.result.Result Effect Error) = result at ran
  cases ran with
  | dispatchFailed | missingOwner | underflow => cases resultEq
  | unowned without _ => rw [owns] at without; cases without
  | @retired event dispatched owner _ remaining retired checked after owned sent _ _ installed _ closed =>
    have same := Option.some.inj (owned.symm.trans owns)
    subst owner
    cases checked with
    | Err => simp [RuntimeProducer.afterCheck] at resultEq
    | Ok done =>
      cases done
      obtain ⟨result, called⟩ := readout.dispatch _ _ _ _ _ sent
      have handled := service_publication_spec readout.host readout.events readout.hostLaws before target held
      rw [called, WP.spec_ok] at handled
      refine handled.service_at _ (readout.visited before target held) readout.edges nativeRowKey (readout.rows before target).val
        (fun atState => readout.leaves atState target) (fun atState => readout.index atState target)
        (producer.Work.Publish (Job := Job) (Reduce := Reduce) (Key := Key))
        _ _ _ tick ?_ ?_ ?_
      · intro continuation stepped walked
        obtain ⟨ordered, indexed, traversed, path, ranKey⟩ := readout.advance _ _ _ _ _ walked
        have advanced := advance_key_spec readout.operations readout.edges readout.edgeLaws
          (readout.leaves before target) (readout.index before target) held.path held.row.width
          held.row.columns.deref held.row.constraints.deref held.phase nativeRowKey
          (readout.rows before target).val ordered indexed (by simpa [Vec.deref] using traversed) path
        rw [ranKey, WP.spec_ok] at advanced
        simpa [Vec.deref] using advanced
      · intro stepped next resumed
        obtain ⟨issued, _, _, _, _, _, admitted⟩ := readout.resume _ _ _ _ resumed
        have queued : (⟨issued, producer.Work.Publish target next⟩ : queue.Ticketed _) ∈ pending dispatched := by
          rw [admitted.2.1]
          simp
        have framed := RuntimeRelay.closure_queue_prefix readout.closeQueue closed
        have carried := framed.subset ((readout.retireQueue _ _ _ _ installed).symm ▸ queued)
        exact List.mem_map.mpr ⟨_, carried, rfl⟩
      · intro stepped published path committed σ accepted
        obtain ⟨ordered, root, indexed, sealed, readers, debt, waiting, issued, _, _, _, _, ranLeaf⟩ :=
          readout.commit _ _ _ _ _ _ committed
        have covered := publish_leaf_rows_spec construct readout.project readout.constructLaws fifo
          readout.queueView readout.fifoLaw sealed (readout.leaves stepped target) held.path (readout.rows stepped target)
          readers held.row debt target waiting issued (readout.edges (readout.index stepped target))
          nativeRowKey ordered root indexed path
        rw [ranLeaf, WP.spec_ok] at covered
        obtain ⟨record, _, changed⟩ := covered published rfl
        have covers := (committed_denotation decode nativeRowKey sameKey changed σ).mpr (.inr (valid accepted))
        obtain ⟨row, member, holds⟩ := covers
        have framed := readout.closeRows _ _ _ closed
        exact retained σ ⟨row, framed.subset ((readout.retireRows _ _ _ _ installed).symm ▸ member), holds⟩

section PublicationAgenda

open RuntimeRelay (AgendaStep)
open RuntimeProducer (workOwner)
open RuntimeConsume (PublishDelta StorageAt rowWork)
open RuntimeConsume (NoKernel IsKernelTicket NoReduction IsReductionTicket)

variable {S Job Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key))}
variable {construct : delivery.DeliveryWork (producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key)}
variable {storage : StorageAt service pending}
variable {readout : PublicationReadout service pending construct storage.fifo}
variable {first allocated : S → U64} {rootRows : S → List rwlog_answers.Answer}

/-- Physical queue, table-cell, and root-buffer projections for the
publication host's three callbacks. A missing table returns before
calling the admission or commit kernel. -/
structure PublicationAgendaReadout (storage : StorageAt service pending)
    (readout : PublicationReadout service pending construct storage.fifo)
    (first allocated : S → U64) (rootRows : S → List rwlog_answers.Answer) where
  root : Usize
  readRoot : ∀ state, rootRows state = (readout.rows state root).val
  wake : ∀ table readers, construct.wake table 0#usize readers ⦃ work => work = .Wake table 0#usize readers ⦄
  dispatchError : ∀ before table held error after,
    service.dispatched before (.Publish table held) (.Err error) after →
    publication.service_publication readout.host before table held = .ok (.Err error, after)
  advance : ∀ before table path phase row result after,
    readout.events.advance before table path phase row result after →
    first after = first before ∧ allocated after = allocated before ∧ pending after = pending before ∧
      rootRows after = rootRows before ∧ ∀ target, rowWork service after target = rowWork service before target
  resume : ∀ before table held result after, readout.events.resume before table held result after →
    storage.ResumeAt first allocated rootRows before after table (.Publish table held)
  commit : ∀ before table path row result after, readout.events.commit before table path row result after →
    first after = first before ∧ (∀ target, rowWork service after target = rowWork service before target) ∧
      (root ≠ table → rootRows after = rootRows before) ∧
      ((match result with | .Err _ => after = before | .Ok _ => False) ∨
        ∃ closed readers outcome nextLeaves,
          publication.publish_leaf construct storage.fifo closed (readout.leaves before table) path (readout.rows before table)
            readers row (storage.debt before) table (storage.storage before) (allocated before) =
            .ok (outcome, nextLeaves, readout.rows after table, storage.debt after, storage.storage after, allocated after))

private theorem PublicationAgendaReadout.commit_agenda
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table path : Usize} {row : rwlog_answers.Answer}
    {result : core.result.Result delivery.Publication Error} (committed : readout.events.commit before table path row result after) :
    (AgendaStep pending first allocated (rowWork service) before after ∧ rootRows before <+: rootRows after ∧
      ((readout.rows after table).val = (readout.rows before table).val ∨
        (readout.rows after table).val = (readout.rows before table).val ++ [row])) ∧
    ∃ suffix, pending after = pending before ++ suffix ∧
      ∀ ticket ∈ suffix, ∃ readers, ticket.work = .Wake table 0#usize readers := by
  obtain ⟨sameFirst, sameCounts, otherRows, failedLookup | ⟨closed, readers, outcome, leaves, called⟩⟩ :=
    agenda.commit _ _ _ _ _ _ committed
  · cases result with
    | Err error =>
      subst after
      exact ⟨⟨.stable rfl rfl rfl (fun _ => rfl), List.prefix_rfl, .inl rfl⟩, [], by simp, by simp⟩
    | Ok done => contradiction
  have leaf := publish_leaf_service_spec construct readout.project readout.constructLaws storage.fifo storage.entries
    storage.fifoLaw closed (readout.leaves before table) path (readout.rows before table) readers row (storage.debt before)
    table (storage.storage before) (allocated before)
  rw [called, WP.spec_ok] at leaf
  have queueFrames : AgendaStep pending first allocated (rowWork service) before after ∧
      ∃ suffix, pending after = pending before ++ suffix ∧
        ∀ ticket ∈ suffix, ∃ readers, ticket.work = .Wake table 0#usize readers := by
    have unchanged : ∀ (keep : storage.entries (storage.storage after) = storage.entries (storage.storage before) ∧
          allocated after = allocated before), AgendaStep pending first allocated (rowWork service) before after ∧
            ∃ suffix, pending after = pending before ++ suffix ∧
              ∀ ticket ∈ suffix, ∃ readers, ticket.work = .Wake table 0#usize readers := by
      intro keep
      have same : pending after = pending before := by simpa only [storage.aligned] using keep.1
      exact ⟨.stable sameFirst keep.2 same sameCounts, [], by simpa using same, by simp⟩
    have queue := leaf.2
    change RuntimeDeliveryInvariant.LeafAgendaAt construct table storage.entries (storage.storage before)
      (allocated before) outcome (storage.storage after) (allocated after) at queue
    cases outcome with
    | Err error => exact unchanged queue
    | Ok publication =>
      cases publication with
      | Duplicate => exact unchanged queue
      | Appended _ limit =>
        by_cases readers : 0 < limit.val
        · have ⟨wake, constructed, pendingEq, next⟩ := (show ∃ wake, construct.wake table 0#usize limit = .ok wake ∧
              storage.entries (storage.storage after) = storage.entries (storage.storage before) ++ [⟨allocated before, wake⟩] ∧
              (allocated after).val = (allocated before).val + 1 from by
                simpa only [RuntimeDeliveryInvariant.LeafAgendaAt, ite_eq_left readers] using queue)
          have named := agenda.wake table limit
          rw [constructed, WP.spec_ok] at named
          subst wake
          have appended : pending after = pending before ++ [⟨allocated before, .Wake table 0#usize limit⟩] := by
            simpa only [storage.aligned] using pendingEq
          exact ⟨.enqueue (.Wake table 0#usize limit) sameFirst next appended
            (fun target => by simp [workOwner, sameCounts target]),
            [_], appended, by simp⟩
        · exact unchanged (by simpa only [RuntimeDeliveryInvariant.LeafAgendaAt, ite_eq_right readers] using queue)
  refine ⟨⟨queueFrames.1, ?_, leaf.1.1⟩, queueFrames.2⟩
  by_cases target : agenda.root = table
  · rw [agenda.readRoot before, agenda.readRoot after, target]
    rcases leaf.1.1 with same | appended
    · rw [same]
    · exact ⟨[row], appended.symm⟩
  · rw [otherRows target]

theorem PublicationAgendaReadout.handled
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    ∃ outcome, PublicationDispatchAt readout.events before table held outcome after := by
  have complete : ∃ outcome, publication.service_publication readout.host before table held = .ok (outcome, after) := by
    cases result with
    | Err error => exact ⟨.Err error, agenda.dispatchError _ _ _ _ _ dispatched⟩
    | Ok effect =>
      obtain ⟨progress, called⟩ := readout.dispatch _ _ _ _ _ dispatched
      exact ⟨.Ok progress, called⟩
  obtain ⟨outcome, called⟩ := complete
  have handled := service_publication_spec readout.host readout.events readout.hostLaws before table held
  rw [called, WP.spec_ok] at handled
  exact ⟨outcome, handled⟩

private def publicationSuccessor (table : Usize) (held : publication.RowPublication rwlog_answers.Answer) :
    producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key → Prop
  | .Publish target next => target = table ∧ next.row = held.row
  | .Wake target start _ => target = table ∧ start = 0#usize
  | _ => False

private theorem resume_suffix {before after : S} {target : Usize}
    {task : producer.Work Job (publication.RowPublication rwlog_answers.Answer) Reduce Key}
    (resumed : storage.ResumeAt first allocated rootRows before after target task) :
    pending after = pending before ∨ pending after = pending before ++ [⟨allocated before, task⟩] := by
  rcases resumed with ⟨_, rfl⟩ | ⟨_, _, native, call⟩
  · exact .inl rfl
  · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before) task (storage.cell before target)
    rw [call, WP.spec_ok] at receipt
    cases native with
    | Err error =>
      cases error <;> exact .inl (by simpa only [storage.aligned] using receipt.1)
    | Ok done =>
      cases done
      exact .inr (by simpa only [storage.aligned] using receipt.2.1)

/-- A Publish dispatch keeps the old FIFO tickets and retained root rows.
Its agenda effects are the raw key frame followed by either the exact
owned resume or the guarded leaf's optional unowned wake. -/
private theorem PublicationAgendaReadout.dispatch_effects
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    (Relation.ReflTransGen (AgendaStep pending first allocated (rowWork service)) before after ∧
      rootRows before <+: rootRows after) ∧
    ∃ suffix, pending after = pending before ++ suffix ∧
      ∀ ticket ∈ suffix, publicationSuccessor table held ticket.work := by
  obtain ⟨_, advance, stepped, read, routed⟩ := agenda.handled dispatched
  obtain ⟨sameFirst, sameAllocated, sameQueue, sameRows, sameCounts⟩ := agenda.advance _ _ _ _ _ _ _ read
  have keyFrame : AgendaStep pending first allocated (rowWork service) before stepped :=
    .stable sameFirst sameAllocated sameQueue sameCounts
  cases advance with
  | Err error =>
    obtain ⟨_, rfl⟩ := routed
    exact ⟨⟨Relation.ReflTransGen.single keyFrame, by rw [sameRows]⟩, [], by simpa using sameQueue, by simp⟩
  | Ok next =>
    cases next with
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      obtain ⟨result, resumed, _⟩ := routed
      have resumed := agenda.resume _ _ _ _ _ resumed
      obtain ⟨trace, retained⟩ := storage.resumed (task := .Publish table {held with path, phase}) rfl resumed
      refine ⟨⟨(Relation.ReflTransGen.single keyFrame).trans trace, by rw [retained, sameRows]⟩, ?_⟩
      rcases resume_suffix resumed with unchanged | appended
      · exact ⟨[], by simpa using unchanged.trans sameQueue, by simp⟩
      · exact ⟨[_], by simpa only [sameQueue] using appended, by simp [publicationSuccessor]⟩
    | none =>
      obtain ⟨result, committed, _⟩ := routed
      obtain ⟨⟨frame, retained, _⟩, suffix, appended, tickets⟩ := agenda.commit_agenda committed
      refine ⟨⟨(Relation.ReflTransGen.single keyFrame).tail frame, sameRows ▸ retained⟩,
        suffix, by simpa only [sameQueue] using appended, ?_⟩
      intro ticket present
      obtain ⟨readers, work⟩ := tickets ticket present
      rw [work]
      exact ⟨rfl, rfl⟩

private theorem PublicationAgendaReadout.dispatch_new_tickets
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    RuntimeQueue.NewTickets (pending before) (pending after)
      (fun ticket => publicationSuccessor table held ticket.work) := by
  obtain ⟨suffix, written, allowed⟩ := (agenda.dispatch_effects dispatched).2
  intro ticket present
  rw [written] at present
  exact (List.mem_append.mp present).imp id (allowed ticket)

theorem PublicationAgendaReadout.dispatch_with_publications
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    (Relation.ReflTransGen (AgendaStep pending first allocated (rowWork service)) before after ∧
      rootRows before <+: rootRows after) ∧
    PublishDelta (pending before) (pending after) (fun target row => target = table ∧ row = held.row) := by
  have effects := agenda.dispatch_effects dispatched
  refine ⟨effects.1, ?_⟩
  intro ticket target row queued
  exact agenda.dispatch_new_tickets dispatched ⟨ticket, .Publish target row⟩ queued

theorem PublicationAgendaReadout.dispatch_no_kernels
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    NoKernel (pending before) (pending after) :=
  (agenda.dispatch_new_tickets dispatched).mono (by
    rintro ticket allowed ⟨target, id, job, enforce, names⟩
    rw [names] at allowed
    exact allowed)

theorem PublicationAgendaReadout.dispatch_no_reductions
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    NoReduction (pending before) (pending after) :=
  (agenda.dispatch_new_tickets dispatched).mono (by
    rintro ticket allowed ⟨target, job, names⟩
    rw [names] at allowed
    exact allowed)

theorem PublicationAgendaReadout.publish_quiet_queue
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    RuntimeConsume.QuietQueue (pending before) (pending after) := by
  obtain ⟨suffix, written, allowed⟩ := (agenda.dispatch_effects dispatched).2
  exact ⟨suffix, written, fun id slot present => allowed ⟨id, .Activate slot⟩ present⟩

theorem PublicationAgendaReadout.dispatch_agenda
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    Relation.ReflTransGen (AgendaStep pending first allocated (rowWork service)) before after ∧
      rootRows before <+: rootRows after :=
  (agenda.dispatch_with_publications dispatched).1

/-- A native publication changes only the selected table's retained
rows at its guarded leaf commit. A duplicate or refusal retains the
old buffer, and a new result appends the exact held payload once. -/
theorem PublicationAgendaReadout.dispatch_rows
    (agenda : PublicationAgendaReadout storage readout first allocated rootRows)
    (advanceRows : ∀ before table path phase row result after,
      readout.events.advance before table path phase row result after →
      (readout.rows after table).val = (readout.rows before table).val)
    (resumeRows : ∀ before table held result after,
      readout.events.resume before table held result after →
      (readout.rows after table).val = (readout.rows before table).val)
    {before after : S} {table : Usize} {held : publication.RowPublication rwlog_answers.Answer}
    {result : core.result.Result Effect Error} (dispatched : service.dispatched before (.Publish table held) result after) :
    (readout.rows after table).val = (readout.rows before table).val ∨
      (readout.rows after table).val = (readout.rows before table).val ++ [held.row] := by
  obtain ⟨_, advance, stepped, read, routed⟩ := agenda.handled dispatched
  have unchanged := advanceRows _ _ _ _ _ _ _ read
  cases advance with
  | Err error =>
    obtain ⟨_, rfl⟩ := routed
    exact .inl unchanged
  | Ok next =>
    cases next with
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      obtain ⟨result, resumed, _⟩ := routed
      exact .inl ((resumeRows _ _ _ _ _ resumed).trans unchanged)
    | none =>
      obtain ⟨result, committed, _⟩ := routed
      rcases (agenda.commit_agenda committed).1.2.2 with same | appended
      · exact .inl (same.trans unchanged)
      · exact .inr (appended.trans (congrArg (· ++ [held.row]) unchanged))

end PublicationAgenda

/-- The live publication ticket carries a fixed candidate and a mutable
trie cursor. Each nonterminal dispatch queues that candidate again. -/
structure NativePublicationRun {Work : Type} (key : RowKey)
    (ticket : Usize → PublishPhase → Work) (pending : Nat → List Work)
    (offered : Nat → Option Work) (candidate : Set Assignment)
    (observed : Nat → Set Assignment) : Prop where
  fifo : RwLog.Runtime.SchedulerInvariant.Continues pending offered
  service : ∀ tick path phase, offered tick = some (ticket path phase) →
    PublicationServiceAt key ticket pending candidate observed tick path phase

/-- A queued publication has a finite commit horizon. Interleaved work may
grow the agenda, while each resumed key cursor consumes one unit of its
own remaining work. Duplicate commits cover the same candidate relation. -/
theorem NativePublicationRun.candidate_is_retained {Work : Type} {key : RowKey}
    {ticket : Usize → PublishPhase → Work} {pending : Nat → List Work} {offered : Nat → Option Work}
    {candidate : Set Assignment} {observed : Nat → Set Assignment}
    (run : NativePublicationRun key ticket pending offered candidate observed)
    {start : Nat} {path : Usize} {phase : PublishPhase} (queued : ticket path phase ∈ pending start) :
    ∃ later, start < later ∧ candidate ⊆ observed later := by
  have finish (remaining : Nat) : ∀ start path phase, work key phase = remaining →
      ticket path phase ∈ pending start → ∃ later, start < later ∧ candidate ⊆ observed later := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro start path phase amount queued
      obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
      obtain ⟨step, receipt, serviced⟩ := run.service (start + offset) path phase
        (RwLog.Runtime.SchedulerInvariant.services_position run.fifo start offset atPosition)
      cases step with
      | Finish => exact ⟨start + offset + 1, by omega, serviced⟩
      | Cell cell next =>
        obtain ⟨child, pendingChild⟩ := serviced
        have less := receipt.2
        obtain ⟨later, after, retained⟩ := smaller (work key next) (by omega)
          (start + offset + 1) child next rfl pendingChild
        exact ⟨later, by omega, retained⟩
      | Skip next =>
        have less := receipt.2
        obtain ⟨later, after, retained⟩ := smaller (work key next) (by omega)
          (start + offset + 1) path next rfl serviced
        exact ⟨later, by omega, retained⟩
  exact finish (work key phase) start path phase rfl queued

/-- FIFO service up to a public boundary suffices for work owned by the
table being sealed. Tickets owned elsewhere can remain queued at that boundary. -/
abbrev FifoBefore {Work : Type} (pending : Nat → List Work) (offered : Nat → Option Work)
    (final : Nat) : Prop :=
  ∀ tick, tick < final → ∀ head rest, pending tick = head :: rest →
    offered tick = some head ∧ SchedulerInvariant.FifoStep (pending tick) head (pending (tick + 1))

private theorem tracked_at_drain {Work : Type}
    {pending : Nat → List Work} {offered : Nat → Option Work}
    {tracked : Work → Prop} {accepted : Nat → Prop} {start final : Nat}
    (time : start ≤ final) (queued : ∃ job ∈ pending start, tracked job)
    (fifo : FifoBefore pending offered final)
    (service : ∀ tick, start ≤ tick → tick < final → ∀ job, offered tick = some job → tracked job →
      accepted (tick + 1) ∨ ∃ next ∈ pending (tick + 1), tracked next)
    (grows : ∀ tick, tick < final → accepted tick → accepted (tick + 1))
    (drained : ∀ job ∈ pending final, ¬ tracked job) : accepted final := by
  have keeps (budget : Nat) (bound : start + budget ≤ final) :
      accepted (start + budget) ∨ ∃ job ∈ pending (start + budget), tracked job := by
    induction budget with
    | zero => exact Or.inr queued
    | succ budget ih =>
      let tick := start + budget
      have inRun : tick < final := by omega
      change accepted (tick + 1) ∨ ∃ job ∈ pending (tick + 1), tracked job
      rcases ih (by omega) with retained | ⟨job, present, live⟩
      · exact Or.inl (grows tick inRun retained)
      · change job ∈ pending tick at present
        cases before : pending tick with
        | nil => simp [before] at present
        | cons head rest =>
          obtain ⟨atHead, old, appended, beforeAt, afterAt⟩ := fifo tick inRun head rest before
          have sameRest : old = rest := (List.cons.inj (beforeAt.symm.trans before)).2
          subst old
          rw [before, List.mem_cons] at present
          rcases present with rfl | inRest
          · exact service tick (by omega) inRun job atHead live
          · exact Or.inr ⟨job, afterAt.symm ▸ List.mem_append_left appended inRest, live⟩
  have atEnd := keeps (final - start) (by omega)
  rw [Nat.add_sub_of_le time] at atEnd
  rcases atEnd with retained | ⟨job, left, live⟩
  · exact retained
  · exact (drained job left live).elim

private theorem owned_absent {Work : Type} (owner : Work → Option Usize) (target : Usize)
    {waiting : List (queue.Ticketed Work)}
    (idle : RuntimeProducer.Owed owner target waiting none = 0)
    {job : Work} (owns : owner job = some target) : job ∉ waiting.map (·.work) := by
  intro present
  obtain ⟨ticket, member, actual⟩ := List.mem_map.mp present
  exact (RuntimeProducer.zero_owed owner target waiting).mp idle ticket member (actual ▸ owns)

/-- A drained producer has retained each submitted candidate. This also
applies at a public report where the pump stops with other work pending. -/
theorem publication_retained_at_drain {Work : Type} {key : RowKey}
    {ticket : Usize → PublishPhase → Work} {pending : Nat → List Work} {offered : Nat → Option Work}
    {candidate : Set Assignment} {observed : Nat → Set Assignment}
    {start final : Nat} {path : Usize} {phase : PublishPhase}
    (time : start ≤ final) (queued : ticket path phase ∈ pending start)
    (fifo : FifoBefore pending offered final)
    (service : ∀ tick path phase, start ≤ tick → tick < final → offered tick = some (ticket path phase) →
      PublicationServiceAt key ticket pending candidate observed tick path phase)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (drained : ∀ path phase, ticket path phase ∉ pending final) :
    candidate ⊆ observed final := by
  refine tracked_at_drain (tracked := fun job => ∃ path phase, job = ticket path phase)
    (accepted := fun tick => candidate ⊆ observed tick) time
    ⟨_, queued, path, phase, rfl⟩ fifo ?_ (fun tick before found => found.trans (grows tick before)) ?_
  · rintro tick since before job atHead ⟨current, phase, rfl⟩
    obtain ⟨step, _, workAt⟩ := service tick current phase since before atHead
    cases step with
    | Cell _ next =>
      obtain ⟨child, queuedChild⟩ := workAt
      exact Or.inr ⟨_, queuedChild, child, next, rfl⟩
    | Skip next => exact Or.inr ⟨_, workAt, current, next, rfl⟩
    | Finish => exact Or.inl workAt
  · rintro _ present ⟨cursor, phase, rfl⟩
    exact drained cursor phase present

/-- An ordinary Forward reader submits the same retained payload to the
target's publication index. At a boundary with zero owned work, each such
submission has already committed, including duplicate submissions. -/
theorem forwarded_payload_at_drain {State Row Work : Type}
    {effects : RuntimeRelay.Effects State Row} {state afterRead : State}
    {source reader target : Usize} {delivered : delivery.Delivered delivery.Consumer Row}
    {arrival : Option delivery.Arrival}
    (relayed : RuntimeRelay.RelayedAt effects state source reader delivered arrival afterRead)
    (forwarded : delivered.route = .Forward target) (openTarget : effects.closed state target = false)
    {key : RowKey} {ticket : Usize → PublishPhase → Work}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {event final : Nat} (beforeSeal : event < final)
    (queued : ∀ submitted, effects.forward state target delivered.row submitted →
      ∃ path phase, ticket path phase ∈ (waiting (event + 1)).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    {decode : Row → Set Assignment} {observed : Nat → Set Assignment}
    (publication : ∀ tick path phase, tick < final → offered tick = some (ticket path phase) →
      PublicationServiceAt key ticket (fun tick => (waiting tick).map (·.work))
        (decode delivered.row) observed tick path phase)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (owner : Work → Option Usize) (owns : ∀ path phase, owner (ticket path phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    decode delivered.row ⊆ observed final := by
  obtain ⟨submitted, routed, _⟩ := relayed
  rw [forwarded] at routed
  simp only [RuntimeRelay.SubmittedAt, RuntimeRelay.target, openTarget, Bool.false_eq_true, ite_false] at routed
  obtain ⟨path, phase, submittedAt⟩ := queued submitted routed.2
  apply publication_retained_at_drain (show event + 1 ≤ final by omega) submittedAt fifo (fun tick path phase _ => publication tick path phase) grows
  exact fun cursor phase => owned_absent owner target idle (owns cursor phase)

open rwlog_answers (Answer)
open rwlog_answers.assemble (PortMap Reserve)
open RwLogAnswers.ScopeAssembly (Position Compiled firstPosition)
open RwLogAnswers.JoinAssembly (NativeDraft)

private abbrev AssemblyStep (Pos : Type) :=
  Pos → NativeDraft → Result (core.result.Result Bool rwlog_answers.AnswerError × Pos × NativeDraft)

/-- A successful assembly dispatch either retains the returned cursor
or queues the draft handed to the common solver. -/
def AssemblyServiceAt {Pos Work : Type} (assemble : AssemblyStep Pos)
    (ticket : Pos → NativeDraft → Work) (solveTicket : NativeDraft → Work)
    (pending : Nat → List Work) (tick : Nat) (position : Pos) (draft : NativeDraft) : Prop :=
  ∃ done after updated, assemble position draft = .ok (.Ok done, after, updated) ∧
    (if done then solveTicket updated else ticket after updated) ∈ pending (tick + 1)

private theorem assembly_submitted_at_drain {Pos Work : Type} {assemble : AssemblyStep Pos}
    {compiled : Pos → NativeDraft → NativeDraft → Prop}
    (done : ∀ {position after draft updated}, assemble position draft = .ok (.Ok true, after, updated) →
      compiled position draft updated)
    (next : ∀ {position after draft updated ready}, assemble position draft = .ok (.Ok false, after, updated) →
      compiled after updated ready → compiled position draft ready)
    {first : Pos} {initial : NativeDraft}
    {ticket : Pos → NativeDraft → Work} {solveTicket : NativeDraft → Work}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {start final : Nat} (time : start ≤ final)
    (queued : ticket first initial ∈ (waiting start).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (service : ∀ tick position draft, start ≤ tick → tick < final →
      offered tick = some (ticket position draft) →
      AssemblyServiceAt assemble ticket solveTicket (fun tick => (waiting tick).map (·.work)) tick position draft)
    (owner : Work → Option Usize) (target : Usize)
    (owns : ∀ position draft, owner (ticket position draft) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, start < tick ∧ tick ≤ final ∧ ∃ ready,
      compiled first initial ready ∧ solveTicket ready ∈ (waiting tick).map (·.work) := by
  let tracked : Work → Prop := fun job => ∃ position draft, job = ticket position draft ∧
    ∀ ready, compiled position draft ready →
      compiled first initial ready
  let submitted : Nat → Prop := fun bound => ∃ tick, start < tick ∧ tick ≤ bound ∧ ∃ ready,
    compiled first initial ready ∧
    solveTicket ready ∈ (waiting tick).map (·.work)
  refine tracked_at_drain (tracked := tracked) (accepted := submitted) time
    ⟨_, queued, first, initial, rfl, fun _ exactDraft => exactDraft⟩ fifo ?_ ?_ ?_
  · rintro tick afterStart before job offeredJob ⟨position, draft, rfl, compiledPrefix⟩
    obtain ⟨finished, after, updated, stepped, successor⟩ :=
      service tick position draft afterStart before offeredJob
    cases finished with
    | false =>
      refine Or.inr ⟨ticket after updated, successor, after, updated, rfl, ?_⟩
      exact fun ready tail => compiledPrefix ready (next stepped tail)
    | true =>
      exact Or.inl ⟨tick + 1, by omega, Nat.le_refl _, updated, compiledPrefix updated (done stepped), successor⟩
  · rintro tick _ ⟨atTick, since, bound, retained⟩
    exact ⟨atTick, since, Nat.le_succ_of_le bound, retained⟩
  · rintro _ present ⟨position, draft, rfl, _⟩
    exact owned_absent owner target idle (owns position draft) present

abbrev MapServiceAt {Space Work : Type} (storage : Reserve Space) (row : Answer) (route : PortMap) :=
  AssemblyServiceAt (Work := Work) (rwlog_answers.assemble.map storage row route)

/-- A scope assembly started by delivery has submitted its actual completed
draft by a boundary with no work owned by its destination. -/
theorem scope_assembly_at_drain {Space Work : Type} {storage : Reserve Space}
    {row : Answer} {route : PortMap} {initial : NativeDraft}
    {mapTicket : Position → NativeDraft → Work} {solveTicket : NativeDraft → Work}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {start final : Nat} (time : start ≤ final)
    (queued : mapTicket firstPosition initial ∈ (waiting start).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (service : ∀ tick position draft, start ≤ tick → tick < final →
      offered tick = some (mapTicket position draft) →
      MapServiceAt storage row route mapTicket solveTicket (fun tick => (waiting tick).map (·.work))
        tick position draft)
    (owner : Work → Option Usize) (target : Usize)
    (owns : ∀ position draft, owner (mapTicket position draft) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, start < tick ∧ tick ≤ final ∧ ∃ ready,
      Compiled storage row route firstPosition initial ready ∧
      solveTicket ready ∈ (waiting tick).map (·.work) := by
  exact assembly_submitted_at_drain Compiled.done Compiled.next time queued fifo service owner target owns idle

def scopedConsumer (target : Usize) : PortMap → delivery.Consumer
  | .Hide count => .Hide target count
  | .Transport left right => .Transport target left right

def ScopedSubmission {State : Type} (effects : RuntimeRelay.Effects State Answer)
    (state : State) (target : Usize) (row : Answer) (submitted : State) : PortMap → Prop
  | .Hide count => effects.hide state target count row submitted
  | .Transport left right => effects.transport state target left right row submitted

theorem relayed_scope_submitted {State : Type} {effects : RuntimeRelay.Effects State Answer}
    {state afterRead : State} {source reader target : Usize}
    {delivered : delivery.Delivered delivery.Consumer Answer} {arrival : Option delivery.Arrival}
    (relayed : RuntimeRelay.RelayedAt effects state source reader delivered arrival afterRead)
    {route : PortMap} (routed : delivered.route = scopedConsumer target route)
    (openTarget : effects.closed state target = false) :
    ∃ submitted, ScopedSubmission effects state target delivered.row submitted route := by
  obtain ⟨submitted, sent, _⟩ := relayed
  refine ⟨submitted, ?_⟩
  rw [routed] at sent
  cases route <;>
    simp only [scopedConsumer, RuntimeRelay.SubmittedAt, RuntimeRelay.target, openTarget,
      Bool.false_eq_true, ite_false] at sent <;> exact sent.2

open rwlog_answers.solve (DraftSolver SolvePhase SolveStep)

/-- The callback after a native solve step either transfers the returned
value or queues the returned phase of the same captured draft. -/
def SolveServiceAt {S Reg Matching Read Row Work : Type}
    (native : DraftSolver S Reg Matching Read Row) (state : S)
    (ticket : SolvePhase Reg Matching Read → Work) (pending : Nat → List Work)
    (ready : Nat → S → Option Row → Prop)
    (tick : Nat) (phase : SolvePhase Reg Matching Read) : Prop :=
  ∃ result after, rwlog_answers.solve.step native state phase = .ok (.Ok result, after) ∧
    match result with
    | .Pending next => ticket next ∈ pending (tick + 1)
    | .Ready value => ready tick after value

/-- A settled answer job has called its ready branch with the actual
returned value. Each solve reads the arena at service time. -/
theorem solve_value_at_drain {S Reg Matching Read Row Work : Type}
    {native : DraftSolver S Reg Matching Read Row} {state : Nat → S}
    {ticket : SolvePhase Reg Matching Read → Work}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Row → Prop} {start final : Nat} {first : SolvePhase Reg Matching Read}
    (time : start ≤ final) (queued : ticket first ∈ (waiting start).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (service : ∀ tick phase, start ≤ tick → tick < final → offered tick = some (ticket phase) →
      SolveServiceAt native (state tick) ticket (fun tick => (waiting tick).map (·.work)) ready tick phase)
    (owner : Work → Option Usize) (target : Usize) (owns : ∀ phase, owner (ticket phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, start ≤ tick ∧ tick < final ∧ ∃ phase after value,
      offered tick = some (ticket phase) ∧
      rwlog_answers.solve.step native (state tick) phase = .ok (.Ok (.Ready value), after) ∧
      ready tick after value := by
  let returned : Nat → Prop := fun bound =>
    ∃ tick, start ≤ tick ∧ tick < bound ∧ ∃ phase after value,
      offered tick = some (ticket phase) ∧
      rwlog_answers.solve.step native (state tick) phase = .ok (.Ok (.Ready value), after) ∧
      ready tick after value
  refine tracked_at_drain (tracked := fun job => ∃ phase, job = ticket phase)
    (accepted := returned) time ⟨_, queued, first, rfl⟩ fifo ?_ ?_ ?_
  · rintro tick since before job atHead ⟨phase, rfl⟩
    obtain ⟨result, after, stepped, delivered⟩ := service tick phase since before atHead
    cases result with
    | Pending next => exact Or.inr ⟨ticket next, delivered, next, rfl⟩
    | Ready value =>
      exact Or.inl ⟨tick, since, Nat.lt_succ_self _, phase, after, value, atHead, stepped, delivered⟩
  · rintro tick _ ⟨atTick, since, before, actual⟩
    exact ⟨atTick, since, Nat.lt_succ_of_lt before, actual⟩
  · rintro _ present ⟨phase, rfl⟩
    exact owned_absent owner target idle (owns phase) present

open RwLogAnswers.ScopeAssembly (TransferMeaningInterp inputRow)
open RwLogAnswers.JoinAssembly (NativeView Reserves)
open RwLogAnswers (ColumnFunctional)

/-- Native assembly and a serviced common solver give the exact scoped
relation at the ready handoff. -/
theorem scope_solver_handoff {Space S Reg Matching Read Work : Type}
    {storage : Reserve Space} (reserves : Reserves storage)
    {row : Answer} {route : PortMap} {initial compiledDraft : NativeDraft}
    (compiled : Compiled storage row route firstPosition initial compiledDraft)
    (empty : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧
      initial.terms.constraints.val = [])
    (term : NativeView → Pat) (functional : ColumnFunctional (inputRow row term).columns)
    (native : DraftSolver S Reg Matching Read Answer) (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {state : Nat → S} {ticket : SolvePhase Reg Matching Read → Work}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Answer → Prop} {start final : Nat} {first : SolvePhase Reg Matching Read}
    (time : start ≤ final) (queued : ticket first ∈ (waiting start).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (service : ∀ tick phase, start ≤ tick → tick < final → offered tick = some (ticket phase) →
      SolveServiceAt native (state tick) ticket (fun tick => (waiting tick).map (·.work)) ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (RwLogAnswers.ScopeAssembly.decode term compiledDraft) (state tick) phase)
    (owner : Work → Option Usize) (target : Usize) (owns : ∀ phase, owner (ticket phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, start ≤ tick ∧ tick < final ∧ ∃ after value,
      ready tick after value ∧
      ∀ external, RwLogAnswers.SolveFlow.ObservesInterp model interp after value external ↔
        TransferMeaningInterp interp route (inputRow row term) external := by
  obtain ⟨tick, since, before, phase, after, value, offeredPhase, stepped, delivered⟩ :=
    solve_value_at_drain time queued fifo (fun tick phase since before offeredPhase =>
      (service tick phase since before offeredPhase).1) owner target owns idle
  have atPhase := (service tick phase since before offeredPhase).2
  have meaning := RwLogAnswers.ScopeAssembly.ready_map reserves compiled empty term functional
    native model interp law atPhase .start
  rw [stepped, WP.spec_ok] at meaning
  exact ⟨tick, since, before, after, value, delivered, meaning value rfl⟩

/-- The ready callback returns the scoped relation of the retained row
after its relay and before the destination drains. -/
abbrev ScopedReady {S Reg Matching Read : Type}
    (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (row : Answer) (route : PortMap) (term : NativeView → Pat)
    (ready : Nat → S → Option Answer → Prop) (event final : Nat) : Prop :=
  ∃ tick, event < tick ∧ tick < final ∧ ∃ after value,
    ready tick after value ∧ ∀ external,
      RwLogAnswers.SolveFlow.ObservesInterp model interp after value external ↔
        TransferMeaningInterp interp route (inputRow row term) external

/-- Following one open Hide or Transport relay reaches the actual ready
callback of the answer solver. All obligations are owned by its target. -/
theorem relayed_scope_solver_handoff {State Space S Reg Matching Read Work : Type}
    {effects : RuntimeRelay.Effects State Answer} {state afterRead : State}
    {source reader target : Usize} {delivered : delivery.Delivered delivery.Consumer Answer}
    {arrival : Option delivery.Arrival}
    (relayed : RuntimeRelay.RelayedAt effects state source reader delivered arrival afterRead)
    {route : PortMap} (routed : delivered.route = scopedConsumer target route)
    (openTarget : effects.closed state target = false)
    {storage : Reserve Space} (reserves : Reserves storage) (initial : NativeDraft)
    (empty : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧
      initial.terms.constraints.val = [])
    (term : NativeView → Pat) (functional : ColumnFunctional (inputRow delivered.row term).columns)
    (native : DraftSolver S Reg Matching Read Answer) (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {kernelState : Nat → S} {mapTicket : Position → NativeDraft → Work}
    {solveTicket : NativeDraft → SolvePhase Reg Matching Read → Work}
    (beginSolve : NativeDraft → SolvePhase Reg Matching Read)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Answer → Prop} {event final : Nat} (beforeSeal : event < final)
    (queued : ∀ submitted, ScopedSubmission effects state target delivered.row submitted route →
      mapTicket firstPosition initial ∈ (waiting (event + 1)).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (maps : ∀ tick position draft, event < tick → tick < final →
      offered tick = some (mapTicket position draft) →
      MapServiceAt storage delivered.row route mapTicket (fun draft => solveTicket draft (beginSolve draft))
        (fun tick => (waiting tick).map (·.work)) tick position draft)
    (solves : ∀ tick draft phase, event < tick → tick < final →
      Compiled storage delivered.row route firstPosition initial draft →
      offered tick = some (solveTicket draft phase) →
      SolveServiceAt native (kernelState tick) (solveTicket draft)
        (fun tick => (waiting tick).map (·.work)) ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (RwLogAnswers.ScopeAssembly.decode term draft) (kernelState tick) phase)
    (owner : Work → Option Usize)
    (ownsMap : ∀ position draft, owner (mapTicket position draft) = some target)
    (ownsSolve : ∀ draft phase, owner (solveTicket draft phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ScopedReady model interp delivered.row route term ready event final := by
  obtain ⟨submitted, sent⟩ := relayed_scope_submitted relayed routed openTarget
  obtain ⟨assembledAt, afterDelivery, byFinal, draft, compiled, onQueue⟩ :=
    scope_assembly_at_drain (show event + 1 ≤ final by omega) (queued submitted sent) fifo
      (fun tick position draft since before offeredMap => maps tick position draft (by omega) before offeredMap)
      owner target ownsMap idle
  obtain ⟨tick, since, before, after, value, handedOff, meaning⟩ :=
    scope_solver_handoff reserves compiled empty term functional native model interp law byFinal onQueue fifo
      (fun tick phase since before offeredSolve => solves tick draft phase (by omega) before compiled offeredSolve)
      owner target (ownsSolve draft) idle
  exact ⟨tick, by omega, before, after, value, handedOff, meaning⟩

/-- The native row handed to publication, with the cursor from its actual
queue submission. -/
def ScopedPublicationQueued {Work : Type} (ticket : Answer → Usize → PublishPhase → Work)
    (pending : List Work) (decode : Answer → Set Assignment) (external : Assignment) : Prop :=
  ∃ row path phase, ticket row path phase ∈ pending ∧ external ∈ decode row

/-- Restriction and reduction wrappers retain an owned obligation until
they submit a row covering the assignment being followed. A wrapper's
continuation must name the actual queued work. -/
structure ScopedPublicationRun {Work : Type}
    (waiting : Nat → List (queue.Ticketed Work)) (offered : Nat → Option Work)
    (owner : Work → Option Usize) (target : Usize) (final : Nat)
    (external : Assignment) (observed : Nat → Set Assignment) where
  tracked : Work → Prop
  ticket : Answer → Usize → PublishPhase → Work
  decode : Answer → Set Assignment
  owns : ∀ job, tracked job → owner job = some target
  publishes : ∀ row path phase, owner (ticket row path phase) = some target
  service : ∀ tick, tick < final → ∀ job, offered tick = some job → tracked job →
    ScopedPublicationQueued ticket ((waiting (tick + 1)).map (·.work)) decode external ∨
      ∃ next ∈ (waiting (tick + 1)).map (·.work), tracked next
  publishService : ∀ tick row path phase, tick < final →
    offered tick = some (ticket row path phase) →
    PublicationServiceAt ⟨row.width, row.columns.val, row.constraints.val⟩ (ticket row)
      (fun tick => (waiting tick).map (·.work)) (decode row) observed tick path phase

/-- Once the scoped solver has handed off a satisfying row, a finite
owned drain forces the queued continuation and publication to finish. -/
theorem ScopedPublicationRun.covers_at_drain {Work : Type}
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {owner : Work → Option Usize} {target : Usize} {final : Nat}
    {external : Assignment} {observed : Nat → Set Assignment}
    (run : ScopedPublicationRun waiting offered owner target final external observed)
    {start : Nat} (time : start ≤ final)
    (queued : ScopedPublicationQueued run.ticket ((waiting start).map (·.work)) run.decode external ∨
      ∃ job ∈ (waiting start).map (·.work), run.tracked job)
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    external ∈ observed final := by
  let submitted : Nat → Prop := fun bound => ∃ tick ≤ bound,
    ScopedPublicationQueued run.ticket ((waiting tick).map (·.work)) run.decode external
  have retained : submitted final := by
    rcases queued with published | continuation
    · exact ⟨start, time, published⟩
    · refine tracked_at_drain (accepted := submitted) time continuation fifo ?_ ?_ ?_
      · intro tick _ before job atHead tracked
        rcases run.service tick before job atHead tracked with published | resumed
        · exact Or.inl ⟨tick + 1, Nat.le_refl _, published⟩
        · exact Or.inr resumed
      · rintro tick _ ⟨atTick, bound, published⟩
        exact ⟨atTick, Nat.le_succ_of_le bound, published⟩
      · exact fun job present tracks => owned_absent owner target idle (run.owns job tracks) present
  obtain ⟨tick, bound, row, path, phase, pending, covers⟩ := retained
  exact publication_retained_at_drain bound pending fifo
    (fun atTick path phase _ before offeredJob => run.publishService atTick row path phase before offeredJob)
    grows (fun path phase => owned_absent owner target idle (run.publishes row path phase)) covers

open RwLogAnswers.JoinAssembly (InputsAt decodedDraft)

/-- A queued conjunction kernel with two compatible rows reaches its
actual reduction handoff before the target is idle. -/
theorem ScopedPublicationRun.join_seeds_at_drain {Space S Reg Matching Read Work : Type}
    {storage : Reserve Space} (reserves : Reserves storage)
    {left right : Answer}
    {initial : NativeDraft}
    (empty : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧
      initial.terms.constraints.val = [])
    (lhs rhs : RwLogAnswers.Row) (term : NativeView → Pat) (inputs : InputsAt left right lhs rhs term)
    (native : DraftSolver S Reg Matching Read Answer)
    (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {state : Nat → S} {joinTicket : RwLogAnswers.JoinSelect.Position → NativeDraft → Work}
    {solveTicket : NativeDraft → SolvePhase Reg Matching Read → Work}
    (beginSolve : NativeDraft → SolvePhase Reg Matching Read)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Answer → Prop} {event final : Nat} (beforeSeal : event < final)
    (queued : joinTicket RwLogAnswers.JoinAssembly.firstPosition initial ∈ (waiting (event + 1)).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (joins : ∀ tick position draft, event < tick → tick < final →
      offered tick = some (joinTicket position draft) →
      AssemblyServiceAt (rwlog_answers.assemble.join storage left right) joinTicket
        (fun draft => solveTicket draft (beginSolve draft))
        (fun tick => (waiting tick).map (·.work)) tick position draft)
    (solves : ∀ tick draft phase, event < tick → tick < final →
      RwLogAnswers.JoinAssembly.Compiled storage left right RwLogAnswers.JoinAssembly.firstPosition initial draft →
      offered tick = some (solveTicket draft phase) →
      SolveServiceAt native (state tick) (solveTicket draft) (fun tick => (waiting tick).map (·.work)) ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (decodedDraft term draft) (state tick) phase)
    {owner : Work → Option Usize} {target : Usize} {external : Assignment}
    {observed : Nat → Set Assignment}
    (leftValid : lhs.ValidInterp interp external) (rightValid : rhs.ValidInterp interp external)
    (run : ScopedPublicationRun waiting offered owner target final external observed)
    (reduces : ∀ tick after row, event < tick → tick < final → ready tick after (some row) →
      (model.decode after row).ValidInterp interp external →
      ScopedPublicationQueued run.ticket ((waiting (tick + 1)).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting (tick + 1)).map (·.work), run.tracked job)
    (ownsJoin : ∀ position draft, owner (joinTicket position draft) = some target)
    (ownsSolve : ∀ draft phase, owner (solveTicket draft phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, event < tick ∧ tick ≤ final ∧
      (ScopedPublicationQueued run.ticket ((waiting tick).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting tick).map (·.work), run.tracked job) := by
  obtain ⟨assembledAt, afterEvent, byFinal, draft, compiled, assembled⟩ :=
    assembly_submitted_at_drain RwLogAnswers.JoinAssembly.Compiled.done RwLogAnswers.JoinAssembly.Compiled.next
      (show event + 1 ≤ final by omega) queued fifo
      (fun tick position draft since before atHead => joins tick position draft (by omega) before atHead)
      owner target ownsJoin idle
  have live tick phase (since : assembledAt ≤ tick) (before : tick < final)
      (atHead : offered tick = some (solveTicket draft phase)) :=
    solves tick draft phase (by omega) before compiled atHead
  obtain ⟨tick, since, before, phase, after, value, atHead, stepped, handedOff⟩ :=
    solve_value_at_drain byFinal assembled fifo (fun tick phase since before atHead =>
      (live tick phase since before atHead).1) owner target (ownsSolve draft) idle
  have meaning := RwLogAnswers.JoinAssembly.ready_assembled_join reserves compiled empty lhs rhs term inputs
    native model interp law (live tick phase since before atHead).2 .start
  rw [stepped, WP.spec_ok] at meaning
  have supports := (meaning value rfl external).mpr ⟨leftValid, rightValid⟩
  cases value with
  | none => exact False.elim supports
  | some row =>
    exact ⟨tick + 1, by omega, by omega, reduces tick after row (by omega) before handedOff supports⟩

/-- From the Transport restriction callback, follow the join with the
actual installed key row until its surviving result reaches reduction. -/
theorem ScopedPublicationRun.restriction_seeds_at_drain {Space S Reg Matching Read Work : Type}
    {storage : Reserve Space} (reserves : Reserves storage)
    {key : Key} {left right : Answer}
    (built : rwlog_answers.assemble.restriction storage key.first key.second = .ok (.Ok right))
    {initial : NativeDraft}
    (empty : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧
      initial.terms.constraints.val = [])
    (lhs : RwLogAnswers.Row) (term : NativeView → Pat) (identify : Usize → GTerm)
    (inputs : InputsAt left right lhs (inputRow right term) term)
    (ground : ∀ cell ∈ RuntimeDemand.cells key, ∀ witness : Assignment,
      (term (RwLogAnswers.ScopeAssembly.localView cell.2)).bind witness = identify cell.2)
    (native : DraftSolver S Reg Matching Read Answer)
    (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {state : Nat → S} {joinTicket : RwLogAnswers.JoinSelect.Position → NativeDraft → Work}
    {solveTicket : NativeDraft → SolvePhase Reg Matching Read → Work}
    (beginSolve : NativeDraft → SolvePhase Reg Matching Read)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Answer → Prop} {event final : Nat} (beforeSeal : event < final)
    (queued : joinTicket RwLogAnswers.JoinAssembly.firstPosition initial ∈ (waiting (event + 1)).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (joins : ∀ tick position draft, event < tick → tick < final →
      offered tick = some (joinTicket position draft) →
      AssemblyServiceAt (rwlog_answers.assemble.join storage left right) joinTicket
        (fun draft => solveTicket draft (beginSolve draft))
        (fun tick => (waiting tick).map (·.work)) tick position draft)
    (solves : ∀ tick draft phase, event < tick → tick < final →
      RwLogAnswers.JoinAssembly.Compiled storage left right RwLogAnswers.JoinAssembly.firstPosition initial draft →
      offered tick = some (solveTicket draft phase) →
      SolveServiceAt native (state tick) (solveTicket draft) (fun tick => (waiting tick).map (·.work)) ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (decodedDraft term draft) (state tick) phase)
    {owner : Work → Option Usize} {target : Usize} {external : Assignment}
    {observed : Nat → Set Assignment}
    (valid : lhs.ValidInterp interp external)
    (keyed : DemandSemantics.Holds (decodeBindings identify key) external)
    (run : ScopedPublicationRun waiting offered owner target final external observed)
    (reduces : ∀ tick after row, event < tick → tick < final → ready tick after (some row) →
      (model.decode after row).ValidInterp interp external →
      ScopedPublicationQueued run.ticket ((waiting (tick + 1)).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting (tick + 1)).map (·.work), run.tracked job)
    (ownsJoin : ∀ position draft, owner (joinTicket position draft) = some target)
    (ownsSolve : ∀ draft phase, owner (solveTicket draft phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, event < tick ∧ tick ≤ final ∧
      (ScopedPublicationQueued run.ticket ((waiting tick).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting tick).map (·.work), run.tracked job) := by
  have rightSpec := RuntimeKeyRestriction.restriction_spec storage reserves key.first key.second
  rw [built, WP.spec_ok] at rightSpec
  have rightValid := (RuntimeKeyRestriction.restriction_den (rightSpec right rfl) interp term identify ground external).mpr keyed
  exact run.join_seeds_at_drain reserves empty lhs (inputRow right term) term inputs native model interp law
    beginSolve beforeSeal queued fifo joins solves valid rightValid reduces ownsJoin ownsSolve idle

def ScopeKeyAt (route : PortMap) (key : DemandSemantics.Bindings) (external : Assignment) : Prop :=
  match route with
  | .Hide _ => True
  | .Transport _ _ => DemandSemantics.Holds key external

/-- Supply the ready receipt from `relayed_scope_solver_handoff`. A
transported assignment must satisfy the target key. Following the ready
callback through any restriction reaches reduction or publication. -/
theorem scoped_payload_at_drain {S Reg Matching Read Work : Type}
    {model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer} {interp : Interp}
    {row : Answer} {route : PortMap} {term : NativeView → Pat}
    {ready : Nat → S → Option Answer → Prop} {event final : Nat}
    (handoff : ScopedReady model interp row route term ready event final)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {owner : Work → Option Usize} {target : Usize} {observed : Nat → Set Assignment}
    {key : DemandSemantics.Bindings} {external : Assignment}
    (meaning : TransferMeaningInterp interp route (inputRow row term) external)
    (keyed : ScopeKeyAt route key external)
    (run : ScopedPublicationRun waiting offered owner target final external observed)
    (continues : ∀ tick after candidate, event < tick → tick < final → ready tick after (some candidate) →
      (model.decode after candidate).ValidInterp interp external → ScopeKeyAt route key external →
      ∃ queuedAt, tick < queuedAt ∧ queuedAt ≤ final ∧
        (ScopedPublicationQueued run.ticket ((waiting queuedAt).map (·.work)) run.decode external ∨
          ∃ job ∈ (waiting queuedAt).map (·.work), run.tracked job))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    external ∈ observed final := by
  obtain ⟨tick, since, before, after, value, delivered, exactMeaning⟩ := handoff
  have observedCandidate := (exactMeaning external).mpr meaning
  cases value with
  | none => exact False.elim observedCandidate
  | some candidate =>
    obtain ⟨_, _, byFinal, queued⟩ := continues tick after candidate since before delivered observedCandidate keyed
    exact run.covers_at_drain byFinal queued fifo grows idle

/-- Rebase the retained operands into the actual joined draft's shared
arena scope before following its native solver and reduction handoff. -/
theorem ScopedPublicationRun.captured_join_seeds_at_drain {Space S Reg Matching Read Work : Type}
    {storage : Reserve Space} (reserves : Reserves storage)
    {left right : Answer}
    {initial : NativeDraft}
    (empty : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧
      initial.terms.constraints.val = [])
    {nodes : Slice rwlog_term.view.Node} {names : Nat → Sym}
    (leftCaptured : RuntimeRowArena.Captured nodes names left) (rightCaptured : RuntimeRowArena.Captured nodes names right)
    (widthFits : left.width.val + right.width.val ≤ 2 ^ UScalarTy.Usize.numBits)
    (native : DraftSolver S Reg Matching Read Answer)
    (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {state : Nat → S} {joinTicket : RwLogAnswers.JoinSelect.Position → NativeDraft → Work}
    {solveTicket : NativeDraft → SolvePhase Reg Matching Read → Work}
    (beginSolve : NativeDraft → SolvePhase Reg Matching Read)
    {waiting : Nat → List (queue.Ticketed Work)} {offered : Nat → Option Work}
    {ready : Nat → S → Option Answer → Prop} {event final : Nat} (beforeSeal : event < final)
    (queued : joinTicket RwLogAnswers.JoinAssembly.firstPosition initial ∈ (waiting (event + 1)).map (·.work))
    (fifo : FifoBefore (fun tick => (waiting tick).map (·.work)) offered final)
    (joins : ∀ tick position draft, event < tick → tick < final →
      offered tick = some (joinTicket position draft) →
      AssemblyServiceAt (rwlog_answers.assemble.join storage left right) joinTicket
        (fun draft => solveTicket draft (beginSolve draft))
        (fun tick => (waiting tick).map (·.work)) tick position draft)
    (solves : ∀ tick draft phase, event < tick → tick < final →
      RwLogAnswers.JoinAssembly.Compiled storage left right RwLogAnswers.JoinAssembly.firstPosition initial draft →
      offered tick = some (solveTicket draft phase) →
      SolveServiceAt native (state tick) (solveTicket draft) (fun tick => (waiting tick).map (·.work)) ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (decodedDraft (RuntimeRowArena.decode nodes names (left.width.val + right.width.val)) draft) (state tick) phase)
    {owner : Work → Option Usize} {target : Usize} {external : Assignment}
    {observed : Nat → Set Assignment}
    (leftValid : external ∈ RuntimeRowArena.meaning interp nodes names left)
    (rightValid : external ∈ RuntimeRowArena.meaning interp nodes names right)
    (run : ScopedPublicationRun waiting offered owner target final external observed)
    (reduces : ∀ tick after row, event < tick → tick < final → ready tick after (some row) →
      (model.decode after row).ValidInterp interp external →
      ScopedPublicationQueued run.ticket ((waiting (tick + 1)).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting (tick + 1)).map (·.work), run.tracked job)
    (ownsJoin : ∀ position draft, owner (joinTicket position draft) = some target)
    (ownsSolve : ∀ draft phase, owner (solveTicket draft phase) = some target)
    (idle : RuntimeProducer.Owed owner target (waiting final) none = 0) :
    ∃ tick, event < tick ∧ tick ≤ final ∧
      (ScopedPublicationQueued run.ticket ((waiting tick).map (·.work)) run.decode external ∨
        ∃ job ∈ (waiting tick).map (·.work), run.tracked job) := by
  let term := RuntimeRowArena.decode nodes names (left.width.val + right.width.val)
  have leftFrame := leftCaptured.decode_stable (RwLogAnswers.PrefixAt.refl nodes)
    left.width.val (left.width.val + right.width.val) (by omega) (by omega) (by omega) widthFits
  have rightFrame := rightCaptured.decode_stable (RwLogAnswers.PrefixAt.refl nodes)
    right.width.val (left.width.val + right.width.val) (by omega) (by omega) (by omega) widthFits
  have validL : (inputRow left term).ValidInterp interp external :=
    leftFrame ▸ leftValid
  have validR : (inputRow right term).ValidInterp interp external :=
    rightFrame ▸ rightValid
  exact run.join_seeds_at_drain reserves empty (inputRow left term) (inputRow right term) term
    (RuntimeRowArena.join_inputs leftCaptured rightCaptured widthFits)
    native model interp law beginSolve beforeSeal queued fifo joins solves
    validL validR reduces ownsJoin ownsSolve idle

end RwLogVerified.RuntimePublication
