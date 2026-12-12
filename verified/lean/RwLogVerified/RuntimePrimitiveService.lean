import RwLogAnswers.PrimitiveDraft
import RwLogVerified.RuntimePublication
import RwLogVerified.RuntimeActivationDispatch
import RwLogVerified.RuntimeOpenCalls
import Mathlib.Data.Set.Card

/-! Primitive templates use the shared FIFO for their arena scan, ordered
column emission, and handoff to the same native answer job. -/

namespace RwLogVerified.RuntimePrimitiveService

open Aeneas Aeneas.Std Result alloc.vec RwLog rwlog_term
open RwLog.Runtime.SchedulerInvariant RuntimePublication
open rwlog_agenda
open RwLogAnswers.JoinAssembly (NativeDraft NativeView Reserves decodedDraft)
open RwLogAnswers.PrimitiveDraft (RawLocal QueueAt Drained Covers)
open RwLogVerified.Runtime.Term (Node)
open RwLogAnswers (PrefixAt)
open RwLogVerified.Runtime.Term.Locals (StoreAt ScanAt Reaches remainingWork)
open rwlog_answers

inductive PrimitiveOp where
  | equation (left right : Usize)
  | domain (guard : Usize)

def PrimitiveOp.roots : PrimitiveOp → List Usize
  | .equation left right => [right, left]
  | .domain guard => [guard]

/-- Actual successful assembly after the last ordered-local emission. -/
def Attached {Space : Type} (storage : assemble.Reserve Space) (width : Usize → Option Usize)
    (op : PrimitiveOp) (columns assembled : NativeDraft) : Prop :=
  match op with
  | .equation left right =>
      assemble.equation storage columns left right (width left) (width right) = .ok (.Ok (), assembled)
  | .domain guard => assemble.domain storage columns guard (width guard) = .ok (.Ok (), assembled)

structure TemplateTickets (Work Slots : Type) where
  scan : Vec Usize → Slots → NativeDraft → Work
  columns : Slots → NativeDraft → Work
  handoff : NativeDraft → Work

def TemplateTickets.pending {Work Slots : Type} (tickets : TemplateTickets Work Slots) (work : Work) : Prop :=
  (∃ frontier slots draft, work = tickets.scan frontier slots draft) ∨
  (∃ slots draft, work = tickets.columns slots draft)

/-- Each callback reports the native step at the physical offer. The
decoder fixes the operation and job identity in all three ticket forms. -/
structure TemplateRun {Work Slots Space : Type}
    (tickets : TemplateTickets Work Slots) (collector : locals.LocalCollector Slots)
    (storage : assemble.Reserve Space) (heap : assemble.OrderedLocals Slots)
    (op : PrimitiveOp) (original : Slice Node) (capturedAt : Nat) (arena : Nat → Slice Node)
    (width : Nat → Usize → Option Usize) (waiting : Nat → List Work) (offered : Nat → Option Work)
    (final : Nat) : Prop where
  fifo : FifoBefore waiting offered final
  stable : ∀ tick, capturedAt ≤ tick → PrefixAt original (arena tick)
  scan : ∀ tick frontier slots draft, tick < final → offered tick = some (tickets.scan frontier slots draft) →
    ∃ status after updated, locals.step collector (arena tick) frontier slots = .ok (status, after, updated) ∧
      match status with
      | .Pending => tickets.scan after updated draft ∈ waiting (tick + 1)
      | .Done => tickets.columns updated draft ∈ waiting (tick + 1)
      | .Invalid | .Capacity => False
  columns : ∀ tick slots draft, tick < final → offered tick = some (tickets.columns slots draft) →
    ∃ done columns rest, assemble.emit_local storage heap draft slots = .ok (.Ok done, columns, rest) ∧
      if done then ∃ assembled, Attached storage (width tick) op columns assembled ∧
        tickets.handoff assembled ∈ waiting (tick + 1)
      else tickets.columns rest columns ∈ waiting (tick + 1)

variable {Work Slots Space : Type} {tickets : TemplateTickets Work Slots}
variable {collector : locals.LocalCollector Slots} {storage : assemble.Reserve Space}
variable {heap : assemble.OrderedLocals Slots} {op : PrimitiveOp} {original : Slice Node}
variable {capturedAt final : Nat}
variable {arena : Nat → Slice Node} {width : Nat → Usize → Option Usize}
variable {waiting : Nat → List Work} {offered : Nat → Option Work}
variable {visit : Slots → Set Usize} {items : Slots → Set RawLocal}

private theorem TemplateRun.services_position
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered final)
    (drained : ∀ job, tickets.pending job → job ∉ waiting final)
    {job : Work} (owned : tickets.pending job) (start offset : Nat) (time : start ≤ final)
    (placed : (waiting start)[offset]? = some job) :
    start + offset < final ∧ offered (start + offset) = some job := by
  have beforeFinal {tick} (bound : tick ≤ final) (present : job ∈ waiting tick) : tick < final := by
    by_contra! late
    obtain rfl : tick = final := by omega
    exact drained job owned present
  induction offset generalizing start with
  | zero =>
    have before := beforeFinal time (List.mem_of_getElem? placed)
    cases front : waiting start with
    | nil => simp [front] at placed
    | cons first rest =>
      have same : first = job := by simpa [front] using placed
      exact ⟨by omega, by simpa [same] using (run.fifo start before first rest front).1⟩
  | succ offset ih =>
    have before := beforeFinal time (List.mem_of_getElem? placed)
    cases front : waiting start with
    | nil => simp [front] at placed
    | cons first rest =>
      obtain ⟨_, tail, added, prior, next⟩ := run.fifo start before first rest front
      have same : tail = rest := (List.cons.inj (prior.symm.trans front)).2
      subst tail
      have stored : rest[offset]? = some job := by simpa [front] using placed
      have inside := (List.getElem?_eq_some_iff.mp stored).1
      have following : (waiting (start + 1))[offset]? = some job := by
        rw [next, List.getElem?_append_left inside, stored]
      simpa [Nat.add_assoc, Nat.add_comm offset 1] using
        ih (start + 1) (by omega) following

def CapturedSlots (nodes : Slice Node) (roots : List Usize) (slots : Set RawLocal) : Prop :=
  ∀ slot id, (slot, id) ∈ slots ↔ Reaches nodes roots id ∧ nodes.val[id.val]? = some (.Var slot)

/-- Finish the one-step-at-a-time scan even when other tickets extend the
arena. The first column ticket has every reachable variable handle. -/
theorem TemplateRun.scan_is_submitted
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered final)
    (drained : ∀ job, tickets.pending job → job ∉ waiting final)
    (laws : StoreAt collector visit items) (available : Finset Usize)
    (captured : ∀ id, Reaches original op.roots id → id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {start : Nat} {frontier : Vec Usize} {slots : Slots} {draft : NativeDraft}
    (sinceCapture : capturedAt ≤ start) (time : start ≤ final) (queued : tickets.scan frontier slots draft ∈ waiting start)
    (scanning : ScanAt original op.roots frontier.val (visit slots) (items slots)) :
    ∃ tick collected, start < tick ∧ tick ≤ final ∧ tickets.columns collected draft ∈ waiting tick ∧
      CapturedSlots original op.roots (items collected) := by
  let rank (frontier : Vec Usize) (slots : Slots) := remainingWork available (visit slots) frontier.val
  have finishes (fuel : Nat) : ∀ start frontier slots, rank frontier slots = fuel → capturedAt ≤ start → start ≤ final →
      tickets.scan frontier slots draft ∈ waiting start →
      ScanAt original op.roots frontier.val (visit slots) (items slots) →
      ∃ tick collected, start < tick ∧ tick ≤ final ∧ tickets.columns collected draft ∈ waiting tick ∧
        CapturedSlots original op.roots (items collected) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start frontier slots size sinceCapture time queued scanning
      obtain ⟨offset, placed⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      obtain ⟨before, offer⟩ := run.services_position drained (.inl ⟨frontier, slots, draft, rfl⟩) start offset time placed
      obtain ⟨status, after, updated, native, handoff⟩ := run.scan tick frontier slots draft before offer
      have checked := RwLogVerified.Runtime.Term.Locals.step_covers_slots collector original (arena tick)
        op.roots frontier slots visit items laws (run.stable tick (by omega)) available captured scanning
      rw [native] at checked
      have step := (WP.spec_ok _).mp checked
      cases status with
      | Invalid | Capacity => exact handoff.elim
      | Done => exact ⟨tick + 1, updated, by omega, by omega, handoff, step⟩
      | Pending =>
        obtain ⟨known, shrank⟩ := step
        have smallerRank : rank after updated < fuel := size ▸ shrank
        obtain ⟨when, collected, later, inTime, queued, exactSlots⟩ :=
          smaller _ smallerRank (tick + 1) after updated rfl (by omega) (by omega) handoff known
        exact ⟨when, collected, by omega, inTime, queued, exactSlots⟩
  exact finishes _ start frontier slots rfl sinceCapture time queued scanning

private theorem captured_slots_finite {nodes : Slice Node} {roots : List Usize} {slots : Set RawLocal}
    (available : Finset Usize) (stored : ∀ id, Reaches nodes roots id → id ∈ available)
    (captured : CapturedSlots nodes roots slots) : slots.Finite := by
  classical
  let entry (id : Usize) : RawLocal :=
    (match nodes.val[id.val]? with | some (.Var slot) => slot | _ => 0#usize, id)
  apply (available.image entry).finite_toSet.subset
  rintro ⟨slot, id⟩ member
  obtain ⟨reached, read⟩ := (captured slot id).mp member
  change (slot, id) ∈ available.image entry
  exact Finset.mem_image.mpr ⟨id, stored id reached, by simp [entry, read]⟩

/-- A heap pass appends exactly one captured column per pending step. The
empty-heap ticket performs the original equation or guard assembly. -/
theorem TemplateRun.columns_are_submitted
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered final)
    (absent : ∀ job, tickets.pending job → job ∉ waiting final)
    (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    {start : Nat} {slots : Slots} {draft : NativeDraft} (finite : (items slots).Finite)
    (time : start ≤ final) (queued : tickets.columns slots draft ∈ waiting start) :
    ∃ tick columns assembled, start ≤ tick ∧ tick < final ∧ Drained storage heap slots draft columns ∧
      Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
  have finishes (fuel : Nat) : ∀ start slots draft, (items slots).ncard = fuel →
      (items slots).Finite → start ≤ final → tickets.columns slots draft ∈ waiting start →
      ∃ tick columns assembled, start ≤ tick ∧ tick < final ∧ Drained storage heap slots draft columns ∧
        Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start slots draft size finite time queued
      obtain ⟨offset, placed⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      obtain ⟨before, offer⟩ := run.services_position absent (.inr ⟨slots, draft, rfl⟩) start offset time placed
      obtain ⟨done, columns, rest, native, handoff⟩ := run.columns tick slots draft before offer
      cases done with
      | true =>
        obtain ⟨assembled, attached, queued⟩ := handoff
        exact ⟨tick, columns, assembled, by omega, before, .done native, attached, queued⟩
      | false =>
        have checked := RwLogAnswers.PrimitiveDraft.emit_spec storage heap reserves items exactQueue draft slots
        rw [native] at checked
        obtain ⟨entry, popped, removed, _⟩ := (WP.spec_ok _).mp checked
        have shrank : items rest ⊂ items slots := by
          rw [removed]
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, ?_⟩
          intro unchanged
          have still : entry ∈ items slots \ {entry} := unchanged.symm ▸ popped
          exact still.2 rfl
        have fewer : (items rest).ncard < fuel := size ▸ Set.ncard_lt_ncard shrank finite
        obtain ⟨when, finalColumns, assembled, later, inTime, drained, attached, queued⟩ :=
          smaller _ fewer (tick + 1) rest columns rfl (finite.subset shrank.subset) (by omega) handoff
        exact ⟨when, finalColumns, assembled, by omega, inTime, .next native drained, attached, queued⟩
  exact finishes _ start slots draft rfl finite time queued

/-- Every captured variable is emitted before the real primitive assembly
hands the completed draft to the shared solver. -/
theorem TemplateRun.primitive_draft_is_submitted
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered final)
    (absent : ∀ job, tickets.pending job → job ∉ waiting final)
    (laws : StoreAt collector visit items) (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    (available : Finset Usize)
    (captured : ∀ id, Reaches original op.roots id → id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {start : Nat} {frontier : Vec Usize} {slots : Slots} {draft : NativeDraft}
    (sinceCapture : capturedAt ≤ start) (time : start ≤ final) (queued : tickets.scan frontier slots draft ∈ waiting start)
    (scanning : ScanAt original op.roots frontier.val (visit slots) (items slots))
    (initiallyEmpty : draft.terms.columns.val = [])
    {symbol : Nat → Sym} {roots : List (Usize × Pat)} {scope : Nat} (handles : roots.map Prod.fst = op.roots)
    (inputs : ∀ root ∈ roots, Runtime.Term.GuardHead.TermIdAt original symbol scope root.1 root.2)
    (decode : NativeView → Pat)
    (reads : ∀ slot id : Usize, original.val[id.val]? = some (.Var slot) → decode ⟨id, 0#usize⟩ = .var slot.val) :
    ∃ scanDone tick collected columns assembled,
      start < scanDone ∧ scanDone ≤ tick ∧ tick < final ∧ CapturedSlots original op.roots (items collected) ∧
      Drained storage heap collected draft columns ∧ Covers (decodedDraft decode columns).columns
        (roots.flatMap (fun root => root.2.vars)) ∧
      Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
  obtain ⟨scanDone, collected, reached, scanInTime, waiting, exactSlots⟩ :=
    run.scan_is_submitted absent laws available captured sinceCapture time queued scanning
  have finite := captured_slots_finite available (fun id reached => (captured id reached).1) exactSlots
  obtain ⟨tick, columns, assembled, later, inTime, drained, attached, handed⟩ :=
    run.columns_are_submitted absent reserves exactQueue finite scanInTime waiting
  have covered := RwLogAnswers.PrimitiveDraft.drained_covers reserves exactQueue drained initiallyEmpty inputs
    (by simpa only [CapturedSlots, handles] using exactSlots) decode reads
  exact ⟨scanDone, tick, collected, columns, assembled, reached, later, inTime, exactSlots, drained, covered, attached, handed⟩

/-- Decode the original primitive roots in native scan order. -/
def PrimitiveOp.decodedRoots (op : PrimitiveOp) (term : NativeView → Pat) : List (Usize × Pat) :=
  op.roots.map (fun id => (id, term ⟨id, 0#usize⟩))

def PrimitiveOp.Holds (op : PrimitiveOp) (term : NativeView → Pat)
    (interp : Interp) (external : RwLogAnswers.Assignment) : Prop :=
  match op with
  | .equation left right => (term ⟨left, 0#usize⟩).bind external = (term ⟨right, 0#usize⟩).bind external
  | .domain guard => (term ⟨guard, 0#usize⟩).bind external ∈ interp

private theorem Attached.draft_exact {atWidth : Usize → Option Usize} {columns assembled : NativeDraft}
    (attached : Attached storage atWidth op columns assembled) (reserves : Reserves storage)
    (empty : columns.equations.val = [] ∧ columns.terms.constraints.val = [])
    (term : NativeView → Pat) (interp : Interp)
    (covered : Covers (decodedDraft term columns).columns ((op.decodedRoots term).flatMap (·.2.vars))) :
    ∀ external, (decodedDraft term assembled).ValidInterp interp external ↔ op.Holds term interp external := by
  cases op with
  | equation left right =>
    have ready := RwLogAnswers.PrimitiveDraft.equation_draft_exact storage reserves columns left right
      (atWidth left) (atWidth right) term _ _ rfl rfl
      empty (by simpa [Covers, PrimitiveOp.decodedRoots, PrimitiveOp.roots, List.mem_append, or_comm] using covered)
      interp
    rw [show assemble.equation storage columns left right (atWidth left) (atWidth right) =
        .ok (.Ok (), assembled) from attached, WP.spec_ok] at ready
    exact ready rfl
  | domain guard =>
    have ready := RwLogAnswers.PrimitiveDraft.domain_draft_exact storage reserves columns guard (atWidth guard)
      term _ rfl empty (by simpa [PrimitiveOp.decodedRoots, PrimitiveOp.roots] using covered) interp
    rw [show assemble.domain storage columns guard (atWidth guard) = .ok (.Ok (), assembled) from attached,
      WP.spec_ok] at ready
    exact ready rfl

open RwLog.Runtime (DecodedPlan DecodedInstruction)
open RwLog.Runtime.ScopedEngineCorrect (Allowed BackingAt)

/-- A queued primitive draft retains the exact native handoff result and
the columns drained from its scanned local handles. -/
def DraftReceipt (op : PrimitiveOp) (term : NativeView → Pat) (draft : RwLogAnswers.Draft) : Prop :=
  ∃ (Space : Type) (storage : assemble.Reserve Space) (width : Usize → Option Usize) (columns assembled : NativeDraft),
    Reserves storage ∧ Attached storage width op columns assembled ∧
    columns.equations.val = [] ∧ columns.terms.constraints.val = [] ∧
    Covers (decodedDraft term columns).columns ((op.decodedRoots term).flatMap (·.2.vars)) ∧
    draft = decodedDraft term assembled

/-- Ordered-local emission preserves the empty equation and constraint
buffers until the native primitive handoff fills them. -/
theorem DraftReceipt.of_drained {columns assembled initial : NativeDraft}
    {collected : Slots} {widthAt : Usize → Option Usize} (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    (drained : Drained storage heap collected initial columns)
    (empty : initial.equations.val = [] ∧ initial.terms.constraints.val = [])
    (attached : Attached storage widthAt op columns assembled) (term : NativeView → Pat)
    (covered : Covers (decodedDraft term columns).columns ((op.decodedRoots term).flatMap (·.2.vars))) :
    DraftReceipt op term (decodedDraft term assembled) := by
  have frame := drained.exact reserves exactQueue
  exact ⟨Space, storage, widthAt, columns, assembled, reserves, attached,
    by rw [frame.2.1, empty.1], by rw [frame.2.2.1, empty.2], covered, rfl⟩

theorem DraftReceipt.exact {op : PrimitiveOp} {term : NativeView → Pat} {draft : RwLogAnswers.Draft}
    (receipt : DraftReceipt op term draft) (M : Interp) :
    ∀ σ, draft.ValidInterp M σ ↔ op.Holds term M σ := by
  obtain ⟨_, native, _, _, _, reserves, attached, equations, constraints, covers, rfl⟩ := receipt
  exact attached.draft_exact reserves ⟨equations, constraints⟩ term M covers

def PrimitiveOp.activation : PrimitiveOp → rwlog_graph.activation.Activation
  | .equation left right => .Equation left right
  | .domain guard => .Domain guard

/-- The actual activation selects the primitive at the effective source
address. Agreement at the original handles makes the matched primitive a
depth-zero proof of the decoded instruction. -/
theorem PrimitiveOp.derives {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {pc : Usize} {key : rwlog_graph.demand.GroundKey}
    {op : PrimitiveOp} {term : NativeView → Pat} {σ : RwLogAnswers.Assignment}
    (selected : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok op.activation))
    (operands : ∀ id ∈ op.roots, term ⟨id, 0#usize⟩ = pattern id.val)
    (holds : op.Holds term M σ) :
    plan.DerivesWithin M 0 pc.val σ := by
  cases op with
  | equation left right =>
    have lhs := operands left (by simp [PrimitiveOp.roots])
    have rhs := operands right (by simp [PrimitiveOp.roots])
    exact .equation selected (by simpa only [PrimitiveOp.Holds, lhs, rhs] using holds)
  | domain guard =>
    have decoded := operands guard (by simp [PrimitiveOp.roots])
    exact .domain selected (by simpa only [PrimitiveOp.Holds, decoded] using holds)

/-- A valid primitive draft assignment can feed its keyed table. A
resumed instruction uses its checked backing for the original demand. -/
theorem DraftReceipt.allowed {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {pc : Usize} {key : rwlog_graph.demand.GroundKey}
    {op : PrimitiveOp} {term : NativeView → Pat} {draft : RwLogAnswers.Draft}
    {demand : RwLog.Runtime.ScopedEngineCorrect.Demand} {σ : RwLogAnswers.Assignment}
    (receipt : DraftReceipt op term draft)
    (selected : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok op.activation))
    (operands : ∀ id ∈ op.roots, term ⟨id, 0#usize⟩ = pattern id.val)
    (backs : BackingAt plan M demand pc.val σ) (keyed : RwLog.Runtime.DemandSemantics.Holds demand.key σ)
    (holds : draft.ValidInterp M σ) : ∃ depth, Allowed plan M demand depth σ := by
  have found := PrimitiveOp.derives selected operands ((receipt.exact M σ).mp holds)
  obtain ⟨depth, backed⟩ := backs 0 ⟨keyed, found⟩
  exact ⟨depth, keyed, backed⟩

/-- Decode the operands of the selected primitive at their original handles. -/
def PrimitiveOp.instruction (pattern : Nat → Pat) : PrimitiveOp → DecodedInstruction
  | .equation left right => .equation (pattern left.val) (pattern right.val)
  | .domain term => .domain (pattern term.val)

/-- Retain the original handle decoder at activation, the selected
instruction, and the resolution of any local completion probe. -/
structure PrimitiveSelection (plan : DecodedPlan) (M : Interp) (owner : rwlog_graph.activation.Demand)
    (resolved : Option Usize) (op : PrimitiveOp) (pattern : Nat → Pat) : Prop where
  read : plan.nodes[(resolved.getD owner.instruction).val]? = some (op.instruction pattern)
  resumed : ∀ instruction, resolved = some instruction →
    Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction instruction)

theorem PrimitiveSelection.of_prepared {plan : DecodedPlan} {M : Interp}
    {owner : rwlog_graph.activation.Demand} {resolved : Option Usize} {op : PrimitiveOp}
    {identify : Usize → GTerm} (fields : RuntimeActivation.PrepareReadout plan identify)
    (inside : (resolved.getD owner.instruction).val < fields.nodes.val.length)
    (normal : RuntimeDemand.Normal owner.key) (ground : RuntimeMetadata.Grounds fields.valid owner.key)
    (ran : rwlog_graph.activation.prepare fields.nodes fields.empty fields.mandatory fields.slots fields.probes owner resolved =
      .ok (.Ok (.Install op.activation)))
    (resumed : ∀ instruction, resolved = some instruction →
      Nonempty (RuntimeOpenCalls.ResumeAt plan M owner.instruction instruction)) :
    PrimitiveSelection plan M owner resolved op fields.pattern := by
  have selected := (fields.selected (M := M) inside normal ground ran).1
  refine ⟨?_, resumed⟩
  cases op <;> exact selected

theorem PrimitiveSelection.extend {before after : DecodedPlan} {M : Interp}
    {owner : rwlog_graph.activation.Demand} {resolved : Option Usize} {op : PrimitiveOp} {pattern : Nat → Pat}
    (selection : PrimitiveSelection before M owner resolved op pattern)
    (kept : before.nodes.toList <+: after.nodes.toList) :
    PrimitiveSelection after M owner resolved op pattern := by
  constructor
  · obtain ⟨suffix, appended⟩ := kept
    have stored : before.nodes.toList[(resolved.getD owner.instruction).val]? = some (op.instruction pattern) := by
      simpa using selection.read
    have found : after.nodes.toList[(resolved.getD owner.instruction).val]? = some (op.instruction pattern) := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
    simpa using found
  · intro instruction selected
    obtain ⟨resume⟩ := selection.resumed instruction selected
    exact ⟨resume.extend kept⟩

theorem PrimitiveSelection.activationAt {plan : DecodedPlan} {M : Interp}
    {owner : rwlog_graph.activation.Demand} {resolved : Option Usize} {op : PrimitiveOp} {pattern : Nat → Pat}
    (selection : PrimitiveSelection plan M owner resolved op pattern)
    (identify : Usize → GTerm) (valid : Usize → Prop) :
    RuntimeActivation.ActivationAt plan M pattern identify valid (resolved.getD owner.instruction)
      owner.key (.Ok op.activation) := by
  cases op <;> exact selection.read

theorem PrimitiveSelection.backing {plan : DecodedPlan} {M : Interp}
    {owner : rwlog_graph.activation.Demand} {resolved : Option Usize} {op : PrimitiveOp} {pattern : Nat → Pat}
    (selection : PrimitiveSelection plan M owner resolved op pattern)
    (identify : Usize → GTerm) (σ : RwLogAnswers.Assignment) :
    BackingAt plan M ⟨owner.instruction.val, RuntimeDemand.decodeBindings identify owner.key⟩
      (resolved.getD owner.instruction).val σ := by
  cases chosen : resolved with
  | none => exact fun depth allowed => ⟨depth, allowed.2⟩
  | some instruction =>
    obtain ⟨resume⟩ := selection.resumed instruction chosen
    exact resume.backing (RuntimeDemand.decodeBindings identify owner.key) σ

/-- The carried selection supplies the current decoded primitive and
backing. Only the draft operands and the original demand key remain to
be read at the solver result. -/
theorem PrimitiveSelection.allowed {plan : DecodedPlan} {M : Interp}
    {owner : rwlog_graph.activation.Demand} {resolved : Option Usize} {op : PrimitiveOp} {pattern : Nat → Pat}
    (selection : PrimitiveSelection plan M owner resolved op pattern)
    {term : NativeView → Pat} {draft : RwLogAnswers.Draft} (receipt : DraftReceipt op term draft)
    (operands : ∀ id ∈ op.roots, term ⟨id, 0#usize⟩ = pattern id.val)
    {identify : Usize → GTerm} {σ : RwLogAnswers.Assignment}
    (keyed : RwLog.Runtime.DemandSemantics.Holds (RuntimeDemand.decodeBindings identify owner.key) σ)
    (valid : draft.ValidInterp M σ) :
    ∃ depth, Allowed plan M ⟨owner.instruction.val, RuntimeDemand.decodeBindings identify owner.key⟩ depth σ :=
  receipt.allowed (selection.activationAt identify (fun _ => True)) operands
    (selection.backing identify σ) keyed valid

open rwlog_answers.solve (DraftSolver SolvePhase)

/-- The queued equation or domain keeps the same primitive through arena
scan and column emission. Its ready value comes from the common solver and
has exactly the relation of that primitive before destination restriction. -/
theorem TemplateRun.primitive_solver_handoff {S Reg Matching Read : Type}
    {agenda : Nat → List (queue.Ticketed Work)} {owner : Work → Option Usize} {target : Usize}
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width
      (fun tick => (agenda tick).map (·.work)) offered final)
    (laws : StoreAt collector visit items) (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    (available : Finset Usize)
    (captured : ∀ id, Reaches original op.roots id → id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {start : Nat} {frontier : Vec Usize} {slots : Slots} {draft : NativeDraft}
    (sinceCapture : capturedAt ≤ start) (time : start ≤ final)
    (queued : tickets.scan frontier slots draft ∈ (agenda start).map (·.work))
    (scanning : ScanAt original op.roots frontier.val (visit slots) (items slots))
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (term : NativeView → Pat) {symbol : Nat → Sym} {scope : Nat}
    (inputs : ∀ root ∈ op.decodedRoots term, Runtime.Term.GuardHead.TermIdAt original symbol scope root.1 root.2)
    (reads : ∀ slot id : Usize, original.val[id.val]? = some (.Var slot) → term ⟨id, 0#usize⟩ = .var slot.val)
    (native : DraftSolver S Reg Matching Read Answer)
    (model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer)
    (interp : Interp) (law : RwLogAnswers.SolveFlow.SolverAtInterp native model interp)
    {kernel : Nat → S} {solveTicket : NativeDraft → SolvePhase Reg Matching Read → Work}
    (beginSolve : NativeDraft → SolvePhase Reg Matching Read)
    (startsSolve : ∀ assembled, tickets.handoff assembled = solveTicket assembled (beginSolve assembled))
    {ready : Nat → S → Option Answer → Prop}
    (solves : ∀ tick assembled phase, start ≤ tick → tick < final →
      offered tick = some (solveTicket assembled phase) →
      SolveServiceAt native (kernel tick) (solveTicket assembled) (fun tick => (agenda tick).map (·.work))
        ready tick phase ∧
      RwLogAnswers.SolveFlow.PhaseAt model (decodedDraft term assembled) (kernel tick) phase)
    (ownsTemplate : ∀ job, tickets.pending job → owner job = some target)
    (ownsSolve : ∀ assembled phase, owner (solveTicket assembled phase) = some target)
    (idle : RuntimeProducer.Owed owner target (agenda final) none = 0) :
    ∃ tick, start ≤ tick ∧ tick < final ∧ ∃ after value,
      ready tick after value ∧ ∀ external,
        RwLogAnswers.SolveFlow.ObservesInterp model interp after value external ↔ op.Holds term interp external := by
  have absent : ∀ job, tickets.pending job → job ∉ (agenda final).map (·.work) := by
    intro job tracked present
    obtain ⟨entry, retained, same⟩ := List.mem_map.mp present
    exact (RuntimeProducer.zero_owed owner target _).mp idle entry retained (same ▸ ownsTemplate job tracked)
  have handles : (op.decodedRoots term).map Prod.fst = op.roots := by
    simp [PrimitiveOp.decodedRoots, List.map_map, Function.comp_def]
  obtain ⟨scanDone, attachedAt, collected, columns, assembled, scanned, ordered, before,
      _, drained, covered, attached, handed⟩ :=
    run.primitive_draft_is_submitted absent laws reserves exactQueue available captured
      sinceCapture time queued scanning empty.1 handles inputs term reads
  have exactDraft := (DraftReceipt.of_drained reserves exactQueue drained empty.2 attached term covered).exact interp
  rw [startsSolve] at handed
  have serviced tick phase (since : attachedAt + 1 ≤ tick) (bound : tick < final)
      (atHead : offered tick = some (solveTicket assembled phase)) :=
    solves tick assembled phase (by omega) bound atHead
  obtain ⟨tick, since, bound, phase, after, value, atHead, stepped, delivered⟩ :=
    solve_value_at_drain (show attachedAt + 1 ≤ final by omega) handed run.fifo
      (fun tick phase since bound atHead => (serviced tick phase since bound atHead).1)
      owner target (ownsSolve assembled) idle
  have meaning := RwLogAnswers.SolveFlow.ready_observes_interp native model interp _ law
    (serviced tick phase since bound atHead).2 .start (op.Holds term interp) exactDraft
  rw [stepped, WP.spec_ok] at meaning
  exact ⟨tick, by omega, bound, after, value, delivered, meaning value rfl⟩

/-- A satisfying primitive result reaches publication through the same key
restriction and reduction callbacks as recognized by the physical scheduler. -/
theorem primitive_payload_at_drain {S Reg Matching Read : Type}
    {model : RwLogAnswers.SolveFlow.DraftAt S Reg Matching Read Answer} {interp : Interp}
    {term : NativeView → Pat} {ready : Nat → S → Option Answer → Prop} {start : Nat}
    (handoff : ∃ tick, start ≤ tick ∧ tick < final ∧ ∃ after value,
      ready tick after value ∧ ∀ external,
        RwLogAnswers.SolveFlow.ObservesInterp model interp after value external ↔ op.Holds term interp external)
    {agenda : Nat → List (queue.Ticketed Work)} {owner : Work → Option Usize} {target : Usize}
    {external : RwLogAnswers.Assignment} {observed : Nat → Set RwLogAnswers.Assignment}
    (meaning : op.Holds term interp external)
    (run : ScopedPublicationRun agenda offered owner target final external observed)
    (continues : ∀ tick after candidate, start ≤ tick → tick < final → ready tick after (some candidate) →
      (model.decode after candidate).ValidInterp interp external →
      ∃ queuedAt, tick < queuedAt ∧ queuedAt ≤ final ∧
        (ScopedPublicationQueued run.ticket ((agenda queuedAt).map (·.work)) run.decode external ∨
          ∃ job ∈ (agenda queuedAt).map (·.work), run.tracked job))
    (fifo : FifoBefore (fun tick => (agenda tick).map (·.work)) offered final)
    (grows : ∀ tick, tick < final → observed tick ⊆ observed (tick + 1))
    (idle : RuntimeProducer.Owed owner target (agenda final) none = 0) :
    external ∈ observed final := by
  obtain ⟨tick, since, before, after, value, returned, exactMeaning⟩ := handoff
  have valid := (exactMeaning external).mpr meaning
  cases value with
  | none => exact False.elim valid
  | some candidate =>
    obtain ⟨_, _, byFinal, queued⟩ := continues tick after candidate since before returned valid
    exact run.covers_at_drain byFinal queued fifo grows idle

end RwLogVerified.RuntimePrimitiveService

namespace RwLogVerified.RuntimeActivationDispatch

open Aeneas Aeneas.Std rwlog_agenda
open RuntimePrimitiveService (PrimitiveOp)
open RuntimeProducer (ServiceView)
open RuntimeConsume (StorageAt)

variable {S Job Row State Head Effect Error : Type}
variable {service : ServiceView S (Task Job Row State Head) Effect Error}
variable {pending : S → List (queue.Ticketed (Task Job Row State Head))}
variable {first allocated : S → U64} {rows : S → List Row}
variable {storage : StorageAt service pending}
variable {registryPort : RegistryPort service pending first allocated rows storage}

/-- A physical primitive birth identifies the instruction's original
handles and the exact kernel ticket emitted for them. -/
theorem Readout.PrimitiveKernelOrigin.primitive
    {readout : Readout service pending first allocated rows storage registryPort}
    {before : S} {target : Usize} {resolved : Option Usize} {ticket : queue.Ticketed (Task Job Row State Head)}
    (origin : readout.PrimitiveKernelOrigin before target resolved ticket) :
    ∃ (owner : rwlog_graph.activation.Demand) (op : PrimitiveOp), readout.demandOf before target = some owner ∧
      readout.selected before owner resolved (.Install op.activation) ∧
      readout.PrimitiveKernelAt before target op.activation ticket := by
  obtain ⟨owner, event, demandAt, selected, emitted⟩ := origin
  cases event <;> try (change False at emitted; exact emitted.elim)
  case Equation left right => exact ⟨owner, .equation left right, demandAt, selected, emitted⟩
  case Domain term => exact ⟨owner, .domain term, demandAt, selected, emitted⟩

end RwLogVerified.RuntimeActivationDispatch
