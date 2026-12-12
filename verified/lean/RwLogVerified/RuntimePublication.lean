import RwLog.Runtime.ScopedPublication
import RwLogAnswers.ScopeAssembly
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeFairDelivery
import RwLogVerified.RuntimePublicationKey
import RwLogVerified.RuntimeProducer
import RwLogVerified.RuntimeRelay

namespace RwLogVerified.RuntimePublication

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog RwLog.Optimized RwLog.Runtime
open ScopedEngineCorrect RuntimePublicationKey
open alloc.vec (Vec)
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
        exact .hide checked.1 checked.2.2 row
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
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Vec (delivery.Reader Route)) (candidate : Row) (debt : Outstanding)
    (source : Usize) (pending : Queue) (ticket : U64)
    (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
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
    publication.publish_leaf construct queueLaw leaves path rows readers.len candidate debt source pending ticket ⦃ out =>
      PublicationStep plan M before (Updated before target out.2.2.1.val decode) ∧
      ∀ published, out.1 = .Ok published →
        RowsIndexed edges keyOf out.2.1.val out.2.2.1.val ∧
        out.2.2.2.1.deliveries.val = owed out.2.2.1.val.length readers.val + other ∧
        Healthy (snapshot out.2.2.1.val.length readers.val source.val
          ((view out.2.2.2.2.1).map (fun entry => project entry.work))) ∧
        ∀ σ, ObservesRows decode out.2.2.1.val σ ↔ before target σ ∨ operation σ ⦄ := by
  have inside : path.val < leaves.val.length := walk.in_bounds ordered (by simpa using root)
  have service := publish_leaf_service_spec construct project constructs queueLaw view law leaves path rows
    readers.len candidate debt source pending ticket inside
  have readersSafe := publish_leaf_healthy construct project constructs queueLaw view law leaves path rows
    readers candidate debt source pending ticket inside other healthy exactBefore
  refine WP.spec_mono (WP.spec_and service readersSafe) ?_
  rintro ⟨result, installed, finalRows, updated, queued, issued⟩ ⟨run, preserved⟩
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

def PublicationServiceAt {Work : Type} (key : RowKey)
    (ticket : Usize → PublishPhase → Work) (pending : Nat → List Work)
    (candidate : Set Assignment) (observed : Nat → Set Assignment)
    (tick : Nat) (path : Usize) (phase : PublishPhase) : Prop :=
  ∃ step, Receipt key phase step ∧
    match step with
    | .Cell _ next => ∃ child, ticket child next ∈ pending (tick + 1)
    | .Skip next => ticket path next ∈ pending (tick + 1)
    | .Finish => candidate ⊆ observed (tick + 1)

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

/-- A drained producer has retained each submitted candidate. This also
applies at a public report where the pump stops with other work pending. -/
theorem publication_retained_at_drain {Work : Type} {key : RowKey}
    {ticket : Usize → PublishPhase → Work} {pending : Nat → List Work} {offered : Nat → Option Work}
    {candidate : Set Assignment} {observed : Nat → Set Assignment}
    {start final : Nat} {path : Usize} {phase : PublishPhase}
    (time : start ≤ final) (queued : ticket path phase ∈ pending start)
    (fifo : ∀ tick, tick < final → ∀ head rest, pending tick = head :: rest →
      offered tick = some head ∧ RwLog.Runtime.SchedulerInvariant.FifoStep (pending tick) head (pending (tick + 1)))
    (service : ∀ tick path phase, tick < final → offered tick = some (ticket path phase) →
      PublicationServiceAt key ticket pending candidate observed tick path phase)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (drained : ∀ path phase, ticket path phase ∉ pending final) :
    candidate ⊆ observed final := by
  have keeps (budget : Nat) (bound : start + budget ≤ final) :
      candidate ⊆ observed (start + budget) ∨
        ∃ path phase, ticket path phase ∈ pending (start + budget) := by
    induction budget with
    | zero => exact Or.inr ⟨path, phase, queued⟩
    | succ budget ih =>
      let tick := start + budget
      have inRun : tick < final := by omega
      change candidate ⊆ observed (tick + 1) ∨ ∃ path phase, ticket path phase ∈ pending (tick + 1)
      rcases ih (by omega) with retained | ⟨current, phase, present⟩
      · exact Or.inl (retained.trans (grows tick inRun))
      · change ticket current phase ∈ pending tick at present
        cases before : pending tick with
        | nil => simp [before] at present
        | cons head rest =>
          obtain ⟨atHead, old, appended, beforeAt, afterAt⟩ := fifo tick inRun head rest before
          have sameRest : old = rest := (List.cons.inj (beforeAt.symm.trans before)).2
          subst old
          rw [before, List.mem_cons] at present
          rcases present with rfl | inRest
          · obtain ⟨step, _, workAt⟩ := service tick current phase inRun atHead
            cases step with
            | Cell _ next =>
              obtain ⟨child, queuedChild⟩ := workAt
              exact Or.inr ⟨child, next, queuedChild⟩
            | Skip next => exact Or.inr ⟨current, next, workAt⟩
            | Finish => exact Or.inl workAt
          · exact Or.inr ⟨current, phase, afterAt.symm ▸ List.mem_append_left appended inRest⟩
  have atEnd := keeps (final - start) (by omega)
  rw [Nat.add_sub_of_le time] at atEnd
  rcases atEnd with retained | ⟨path, phase, left⟩
  · exact retained
  · exact (drained path phase left).elim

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
    (fifo : ∀ tick, tick < final → ∀ head rest, (waiting tick).map (·.work) = head :: rest →
      offered tick = some head ∧ SchedulerInvariant.FifoStep ((waiting tick).map (·.work)) head
        ((waiting (tick + 1)).map (·.work)))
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
  apply publication_retained_at_drain (show event + 1 ≤ final by omega) submittedAt fifo publication grows
  intro cursor phase present
  obtain ⟨job, member, actual⟩ := List.mem_map.mp present
  exact (RuntimeProducer.zero_owed owner target (waiting final)).mp idle job member (actual ▸ owns cursor phase)

end RwLogVerified.RuntimePublication
