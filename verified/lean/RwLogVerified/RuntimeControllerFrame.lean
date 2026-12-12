import RwLogVerified.RuntimeSnapshot
import RwLogVerified.RuntimeRelay

namespace RwLogVerified.RuntimeControllerFrame

open Aeneas Aeneas.Std rwlog_agenda alloc.vec
open Runtime.Term (Node)
open RuntimeProducer (ServiceView)
open RuntimeSnapshot (RetainedRun TableRead)
open RuntimeRelay (Effects ReadView RelayedAt SubmittedAt CloseNoticeAt)

/-- Work preceding a root check can append arena nodes and publish rows.
It retains closed bits and keeps occupied slots occupied. -/
structure ReadPrefix {S : Type} (arena : S → Slice Node) (tables : S → List TableRead)
    (closed : S → Usize → Bool) (before after : S) : Prop where
  bits : closed after = closed before
  terms : RwLogAnswers.PrefixAt (arena before) (arena after)
  occupied : ∀ id : Usize, ((tables before)[id.val]?).isSome → ((tables after)[id.val]?).isSome

variable {S : Type} {arena : S → Slice Node} {closed : S → Usize → Bool}
  {tables : S → List TableRead}

theorem ReadPrefix.of_unchanged {before after : S}
    (bits : closed after = closed before) (terms : arena after = arena before)
    (slots : tables after = tables before) : ReadPrefix arena tables closed before after := by
  refine ⟨bits, ?_, ?_⟩
  · rw [terms]
    exact RwLogAnswers.PrefixAt.refl _
  · intro id seen
    simpa only [slots] using seen

theorem ReadPrefix.trans {first middle last : S}
    (a : ReadPrefix arena tables closed first middle) (b : ReadPrefix arena tables closed middle last) :
    ReadPrefix arena tables closed first last :=
  ⟨b.bits.trans a.bits, a.terms.trans b.terms, fun id seen => b.occupied id (a.occupied id seen)⟩

/-- A native offer changes only the agenda and ticket cursor. -/
structure OfferFrame (arena : S → Slice Node) (tables : S → List TableRead)
    (closed : S → Usize → Bool) (boundary running : S) : Prop where
  tableRead : tables running = tables boundary
  closedRead : closed running = closed boundary
  arenaRead : arena running = arena boundary

theorem OfferFrame.preRead {boundary running : S}
    (offer : OfferFrame arena tables closed boundary running) :
    ReadPrefix arena tables closed boundary running :=
  .of_unchanged offer.closedRead offer.arenaRead offer.tableRead

variable {Work Effect Error Queue : Type}
  {service : ServiceView S Work Effect Error}
  {construct : delivery.DeliveryWork Work}
  {fifo : queue.Fifo Queue (queue.Ticketed Work)}

open Aeneas.Std.core.result (Result)

/-- A check window retains the actual closure callback and its output.
Any remaining actions of the same ticket preserve the table readout. -/
structure CheckWindow (service : ServiceView S Work Effect Error)
    (arena : S → Slice Node) (tables : S → List TableRead) (closed : S → Usize → Bool)
    (root : Usize) (boundary input next : S) : Prop where
  preRead : ReadPrefix arena tables closed boundary input
  checked : ∃ (result : Result Unit Error) (output : S),
    service.checked input root result output ∧ tables next = tables output

/-- The read-only sealed check leaves the observer at the same input
state, including when the observer itself returns an error. -/
theorem CheckWindow.observer {boundary input next : S} {root : Usize}
    (window : CheckWindow service arena tables closed root boundary input next)
    (rootOpen : service.closure.sealed input root = .Ok false) :
    ∃ answer output, service.closure.observeRoot input root answer output := by
  obtain ⟨_, _, checked, _⟩ := window.checked
  cases checked with
  | sealedFailed failed => rw [rootOpen] at failed; cases failed
  | alreadySealed closedAt => rw [rootOpen] at closedAt; cases closedAt
  | rootFailed _ observed => exact ⟨_, _, observed⟩
  | rootOwns _ observed => exact ⟨_, _, observed⟩
  | localCheck _ observed _ => exact ⟨_, _, observed⟩

/-- Non-observer tickets use their boundary as the unused input.
Observer tickets supply the input of their actual native root check. -/
inductive Entry (service : ServiceView S Work Effect Error)
    (arena : S → Slice Node) (tables : S → List TableRead) (closed : S → Usize → Bool)
    (root : Usize) (boundary input next : S) : Prop where
  | unused : input = boundary → Entry service arena tables closed root boundary input next
  | observed : CheckWindow service arena tables closed root boundary input next →
      Entry service arena tables closed root boundary input next

/-- Field frames for an owned handler and retirement. Slot preservation
comes directly from the native retained-run receipts. -/
structure OwnedFrames (service : ServiceView S Work Effect Error)
    (arena : S → Slice Node) (closed : S → Usize → Bool) : Prop where
  dispatch : ∀ before work owner effect after, service.owner work = some owner →
    service.dispatched before work (.Ok effect) after →
      closed after = closed before ∧ RwLogAnswers.PrefixAt (arena before) (arena after)
  retire : ∀ before owner remaining after, service.installed before owner remaining after →
    closed after = closed before ∧ arena after = arena before

private theorem seen_slot {xs : List TableRead} {id : Usize} (seen : (xs[id.val]?).isSome) :
    ∃ row, xs[id.val]? = some row := by
  cases atId : xs[id.val]? with
  | none => simp [atId] at seen
  | some row => exact ⟨row, rfl⟩

/-- The owned entry uses the handler, retirement and check receipts
from the native service retirement constructor. -/
theorem CheckWindow.retired {state : Nat → S} {boundary running sent input next : S}
    {work : Work} {root remaining : Usize} {effect : Effect} {result : Result Unit Error}
    (run : RetainedRun service construct fifo state tables closed)
    (offer : OfferFrame arena tables closed boundary running)
    (frames : OwnedFrames service arena closed)
    (owner : service.owner work = some root)
    (dispatched : service.dispatched running work (.Ok effect) sent)
    (installed : service.installed sent root remaining input)
    (checked : service.checked input root result next) :
    CheckWindow service arena tables closed root boundary input next := by
  obtain ⟨bits, terms⟩ := frames.dispatch _ _ _ _ _ owner dispatched
  obtain ⟨retiredBits, retiredArena⟩ := frames.retire _ _ _ _ installed
  have dispatchedPrefix : ReadPrefix arena tables closed running sent := by
    refine ⟨bits, terms, ?_⟩
    intro id seen
    obtain ⟨old, atOld⟩ := seen_slot seen
    obtain ⟨new, atNew, _, _⟩ := run.dispatched _ _ _ _ dispatched id old atOld
    rw [atNew]
    rfl
  have retiredPrefix : ReadPrefix arena tables closed sent input :=
    .of_unchanged retiredBits retiredArena (run.retired _ _ _ _ installed)
  exact ⟨(offer.preRead.trans dispatchedPrefix).trans retiredPrefix, result, next, checked, rfl⟩

/-- CheckClose calls the root check directly after the ticket offer. -/
theorem CheckWindow.direct {boundary running next : S} {root : Usize} {result : Result Unit Error}
    (offer : OfferFrame arena tables closed boundary running)
    (checked : service.checked running root result next) :
    CheckWindow service arena tables closed root boundary running next :=
  ⟨offer.preRead, result, next, checked, rfl⟩

/-- The reader payload, its scheduled debt and the submitted row are
handled before the one caught-up check. -/
structure ConsumeFrames {Row : Type} (read : ReadView S Row) (effects : Effects S Row)
    (service : ServiceView S Work Effect Error)
    (arena : S → Slice Node) (tables : S → List TableRead) (closed : S → Usize → Bool) : Prop where
  install : ∀ s source cursors, ReadPrefix arena tables closed s (read.install s source cursors)
  debt : ∀ s remaining, ReadPrefix arena tables closed s (read.recordDebt s remaining)
  submit : ∀ s source index route row arrival after, SubmittedAt effects s source index route row arrival after →
    ReadPrefix arena tables closed s after
  check : ∀ before target after, effects.check before target after →
    ∃ result, service.checked before target result after

/-- Suppressed rows and probes leave the state unchanged. Only the
four native forwarding callbacks need a host field frame. -/
theorem submit_prefix {Row : Type} {effects : Effects S Row}
    (forward : ∀ s id row next, effects.forward s id row next → ReadPrefix arena tables closed s next)
    (transport : ∀ s id l r row next, effects.transport s id l r row next → ReadPrefix arena tables closed s next)
    (hide : ∀ s id count row next, effects.hide s id count row next → ReadPrefix arena tables closed s next)
    (join : ∀ s id source index left row work next,
      effects.join s id source index left row work next → ReadPrefix arena tables closed s next)
    {s next : S} {source index : Usize} {route : delivery.Consumer} {row : Row}
    {arrival : Option delivery.Arrival} (submitted : SubmittedAt effects s source index route row arrival next) :
    ReadPrefix arena tables closed s next := by
  unfold SubmittedAt at submitted
  split at submitted
  · rw [submitted.2]
    exact .of_unchanged rfl rfl rfl
  · cases route with
    | Probe id =>
      rw [submitted.2]
      exact .of_unchanged rfl rfl rfl
    | Forward id => exact forward _ _ _ _ submitted.2
    | Transport id l r => exact transport _ _ _ _ _ _ submitted.2
    | Hide id count => exact hide _ _ _ _ _ submitted.2
    | JoinLeft id =>
      obtain ⟨work, _, entered⟩ := submitted
      exact join _ _ _ _ _ _ work _ entered
    | JoinRight id =>
      obtain ⟨work, _, entered⟩ := submitted
      exact join _ _ _ _ _ _ work _ entered

/-- An exhausted native consume checks its installed target in the exact
submitted state. The branch that requeues the same reader has no check. -/
theorem CheckWindow.consumed {Row : Type} {read : ReadView S Row} {effects : Effects S Row}
    {boundary running next : S} {source reader : Usize} {root : Usize}
    {delivered : delivery.Delivered delivery.Consumer Row} {arrival : Option delivery.Arrival}
    (cursors : Vec (RuntimeDelivery.Reader delivery.Consumer))
    (offer : OfferFrame arena tables closed boundary running)
    (frames : ConsumeFrames read effects service arena tables closed)
    (route : RuntimeRelay.target delivered.route = root)
    (caughtUp : delivered.consumed.position.more = false)
    (relayed : RelayedAt effects (read.recordDebt (read.install running source cursors) delivered.consumed.debt)
      source reader delivered arrival next) :
    ∃ input, CheckWindow service arena tables closed root boundary input next := by
  rcases relayed with ⟨input, submitted, continued⟩
  have checked : effects.check input root next := by
    simpa only [caughtUp, Bool.false_eq_true, ite_false, route] using continued
  obtain ⟨result, stepped⟩ := frames.check _ _ _ checked
  exact ⟨input, (offer.preRead.trans (frames.install _ _ _)).trans
    ((frames.debt _ _).trans (frames.submit _ _ _ _ _ _ _ submitted)), result, next, stepped, rfl⟩

/-- A close-reader ticket checks the route read from its frozen reader prefix
and may enqueue the next close-reader ticket. -/
theorem CheckWindow.closeReader {boundary running output next : S} {source root index limit : Usize}
    {result : Result Unit Error} {resume : Option Usize}
    (readers : S → Usize → Slice (RuntimeDelivery.Reader delivery.Consumer))
    (offer : OfferFrame arena tables closed boundary running)
    (_notice : CloseNoticeAt (readers running source) (closed running source) index limit (some (root, resume)))
    (checked : service.checked running root result output)
    (queuedOnly : tables next = tables output) :
    CheckWindow service arena tables closed root boundary running next :=
  ⟨offer.preRead, result, output, checked, queuedOnly⟩

/-- A component retry releases the outstanding probe request and
checks its root. Its tail may schedule another probe. -/
theorem CheckWindow.retry {boundary running stamped output next : S}
    {root : Usize} {probe : completion.ComponentProbe}
    {requests : RuntimeCompletion.ComponentRequestView S}
    {convert : completion.ComponentError → Error} {result : Result Unit Error}
    (offer : OfferFrame arena tables closed boundary running)
    (stamp : ReadPrefix arena tables closed running stamped)
    (release : ∀ input, requests.released stamped root input → ReadPrefix arena tables closed stamped input)
    (effect : RuntimeCompletion.ComponentEffect requests service.closure convert stamped probe
      (.Ok (.Retry root)) result output)
    (queuedOnly : tables next = tables output) :
    ∃ input, CheckWindow service arena tables closed root boundary input next := by
  obtain ⟨input, released, checked⟩ := effect
  exact ⟨input, (offer.preRead.trans stamp).trans (release _ released), result, output, checked, queuedOnly⟩

variable {state controllerIn : Nat → S} {root : Usize}

/-- The native check preserves every existing slot. Its suffix only
schedules subsequent work. The frozen boundary lookup determines the
input lookup even when the owned handler published a different slot. -/
theorem Entry.reads
    (run : RetainedRun service construct fifo state tables closed) (tick : Nat)
    (entry : Entry service arena tables closed root (state tick) (controllerIn tick) (state (tick + 1))) :
    ReadPrefix arena tables closed (state tick) (controllerIn tick) ∧
      ∀ id : Usize, closed (state tick) id = true →
        (tables (controllerIn tick))[id.val]? = (tables (state tick))[id.val]? := by
  cases entry with
  | unused same =>
    rw [same]
    exact ⟨.of_unchanged rfl rfl rfl, fun _ _ => rfl⟩
  | observed step =>
    refine ⟨step.preRead, ?_⟩
    intro id sealed
    obtain ⟨old, saved⟩ := run.occupied tick id sealed
    have occupied : ((tables (state tick))[id.val]?).isSome := by rw [saved]; rfl
    have afterBoundary := run.frozen tick id sealed
    obtain ⟨result, output, checked, suffix⟩ := step.checked
    have outputAt : (tables output)[id.val]? = (tables (state tick))[id.val]? := by
      rw [← suffix, afterBoundary]
    exact (run.checked _ _ _ _ checked id (step.preRead.occupied id occupied)).symm.trans outputAt

/-- Supplies the controller frame for the exact accepted-layer snapshot. -/
theorem controller_frame
    (run : RetainedRun service construct fifo state tables closed)
    (entries : ∀ tick, Entry service arena tables closed root (state tick) (controllerIn tick) (state (tick + 1))) :
    ∀ tick (id : Usize) table, closed (controllerIn tick) id = true →
      (tables (controllerIn tick))[id.val]? = some table →
      closed (state tick) id = true ∧ (tables (state tick))[id.val]? = some table ∧
        RwLogAnswers.PrefixAt (arena (state tick)) (arena (controllerIn tick)) := by
  intro tick id table sealed found
  obtain ⟨preRead, reads⟩ := (entries tick).reads run tick
  have atBoundary := (congrFun preRead.bits id).symm.trans sealed
  exact ⟨atBoundary, (reads id atBoundary).symm.trans found, preRead.terms⟩

/-- Closed bits agree for all selected sources. For a closed source,
equal frozen rows give equal native frontier counts. -/
theorem reads_frontier
    (run : RetainedRun service construct fifo state tables closed)
    (count : S → Usize → Usize)
    (countRead : ∀ (s : S) (source : Usize) row, (tables s)[source.val]? = some row →
      (count s source).val = row.rows.length)
    (tick : Nat) (source : Usize)
    (entry : Entry service arena tables closed root (state tick) (controllerIn tick) (state (tick + 1))) :
    closed (controllerIn tick) source = closed (state tick) source ∧
      (closed (state tick) source = true → count (controllerIn tick) source = count (state tick) source) := by
  obtain ⟨preRead, reads⟩ := entry.reads run tick
  refine ⟨congrFun preRead.bits source, ?_⟩
  intro sealed
  obtain ⟨row, atBoundary⟩ := run.occupied tick source sealed
  have atInput := (reads source sealed).trans atBoundary
  exact UScalar.val_eq_imp _ _ ((countRead _ _ _ atInput).trans (countRead _ _ _ atBoundary).symm)

/-- The watched-frontier proof needs only the native check windows,
the retained table run, and the word count for each occupied slot. -/
structure FrontierReadout {S Work : Type} (state controllerIn : Nat → S)
    (closed : S → Usize → Bool) (count : S → Usize → Usize)
    (root : Usize) (checked : Nat → Prop) where
  Effect : Type
  Error : Type
  Queue : Type
  service : ServiceView S Work Effect Error
  construct : delivery.DeliveryWork Work
  fifo : queue.Fifo Queue (queue.Ticketed Work)
  arena : S → Slice Node
  tables : S → List TableRead
  retained : RetainedRun service construct fifo state tables closed
  countRead : ∀ s (source : Usize) row, (tables s)[source.val]? = some row →
    (count s source).val = row.rows.length
  checkedAt : ∀ tick, checked tick →
    CheckWindow service arena tables closed root (state tick) (controllerIn tick) (state (tick + 1))

theorem FrontierReadout.reads {checked : Nat → Prop} {count : S → Usize → Usize}
    (readout : FrontierReadout (Work := Work) state controllerIn closed count root checked)
    (tick : Nat) (source : Usize) (due : checked tick) :
    closed (controllerIn tick) source = closed (state tick) source ∧
      (closed (state tick) source = true → count (controllerIn tick) source = count (state tick) source) :=
  reads_frontier readout.retained count readout.countRead tick source (.observed (readout.checkedAt tick due))

/-- A later frontier read uses the original count of the sealed slot. -/
theorem FrontierReadout.sealed_through {checked : Nat → Prop} {count : S → Usize → Usize}
    (readout : FrontierReadout (Work := Work) state controllerIn closed count root checked)
    {start tick : Nat} {source : Usize} (since : start ≤ tick) (sealed : closed (state start) source = true) :
    closed (state tick) source = true ∧ count (state tick) source = count (state start) source := by
  obtain ⟨table, original⟩ := readout.retained.occupied start source sealed
  obtain ⟨stillClosed, retained⟩ := readout.retained.retained_through since sealed original
  exact ⟨stillClosed, UScalar.eq_of_val_eq ((readout.countRead _ _ _ retained).trans
    (readout.countRead _ _ _ original).symm)⟩

end RwLogVerified.RuntimeControllerFrame
