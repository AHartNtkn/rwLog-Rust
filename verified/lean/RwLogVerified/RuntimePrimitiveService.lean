import RwLogAnswers.PrimitiveDraft
import RwLog.Runtime.SchedulerInvariant
import Mathlib.Data.Set.Card

/-! Primitive templates use the shared FIFO for their arena scan, ordered
column emission, and handoff to the same native answer job. -/

namespace RwLogVerified.RuntimePrimitiveService

open Aeneas Aeneas.Std Result alloc.vec RwLog rwlog_term
open RwLog.Runtime.SchedulerInvariant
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
    (width : Nat → Usize → Option Usize) (waiting : Nat → List Work) (offered : Nat → Option Work) : Prop where
  fifo : ∀ tick job first rest, tickets.pending job → job ∈ waiting tick → waiting tick = first :: rest →
    offered tick = some first ∧ FifoStep (waiting tick) first (waiting (tick + 1))
  stable : ∀ tick, capturedAt ≤ tick → PrefixAt original (arena tick)
  scan : ∀ tick frontier slots draft, offered tick = some (tickets.scan frontier slots draft) →
    ∃ status after updated, locals.step collector (arena tick) frontier slots = .ok (status, after, updated) ∧
      match status with
      | .Pending => tickets.scan after updated draft ∈ waiting (tick + 1)
      | .Done => tickets.columns updated draft ∈ waiting (tick + 1)
      | .Invalid | .Capacity => False
  columns : ∀ tick slots draft, offered tick = some (tickets.columns slots draft) →
    ∃ done columns rest, assemble.emit_local storage heap draft slots = .ok (.Ok done, columns, rest) ∧
      if done then ∃ assembled, Attached storage (width tick) op columns assembled ∧
        tickets.handoff assembled ∈ waiting (tick + 1)
      else tickets.columns rest columns ∈ waiting (tick + 1)

variable {Work Slots Space : Type} {tickets : TemplateTickets Work Slots}
variable {collector : locals.LocalCollector Slots} {storage : assemble.Reserve Space}
variable {heap : assemble.OrderedLocals Slots} {op : PrimitiveOp} {original : Slice Node}
variable {capturedAt : Nat}
variable {arena : Nat → Slice Node} {width : Nat → Usize → Option Usize}
variable {waiting : Nat → List Work} {offered : Nat → Option Work}
variable {visit : Slots → Set Usize} {items : Slots → Set RawLocal}

private theorem TemplateRun.services_position
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered)
    {job : Work} (owned : tickets.pending job) (start offset : Nat) (placed : (waiting start)[offset]? = some job) :
    offered (start + offset) = some job := by
  induction offset generalizing start with
  | zero =>
    cases front : waiting start with
    | nil => simp [front] at placed
    | cons first rest =>
      have same : first = job := by simpa [front] using placed
      simpa [same] using (run.fifo start job first rest owned (List.mem_of_getElem? placed) front).1
  | succ offset ih =>
    cases front : waiting start with
    | nil => simp [front] at placed
    | cons first rest =>
      obtain ⟨_, tail, added, prior, next⟩ :=
        run.fifo start job first rest owned (List.mem_of_getElem? placed) front
      have same : tail = rest := (List.cons.inj (prior.symm.trans front)).2
      subst tail
      have stored : rest[offset]? = some job := by simpa [front] using placed
      have inside := (List.getElem?_eq_some_iff.mp stored).1
      have following : (waiting (start + 1))[offset]? = some job := by
        rw [next, List.getElem?_append_left inside, stored]
      simpa [Nat.add_assoc, Nat.add_comm offset 1] using ih (start + 1) following

def CapturedSlots (nodes : Slice Node) (roots : List Usize) (slots : Set RawLocal) : Prop :=
  ∀ slot id, (slot, id) ∈ slots ↔ Reaches nodes roots id ∧ nodes.val[id.val]? = some (.Var slot)

/-- Finish the one-step-at-a-time scan even when other tickets extend the
arena. The first column ticket has every reachable variable handle. -/
theorem TemplateRun.scan_is_submitted
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered)
    (laws : StoreAt collector visit items) (available : Finset Usize)
    (captured : ∀ id, Reaches original op.roots id → id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {start : Nat} {frontier : Vec Usize} {slots : Slots} {draft : NativeDraft}
    (sinceCapture : capturedAt ≤ start) (queued : tickets.scan frontier slots draft ∈ waiting start)
    (scanning : ScanAt original op.roots frontier.val (visit slots) (items slots)) :
    ∃ tick collected, start < tick ∧ tickets.columns collected draft ∈ waiting tick ∧
      CapturedSlots original op.roots (items collected) := by
  let rank (frontier : Vec Usize) (slots : Slots) := remainingWork available (visit slots) frontier.val
  have finishes (fuel : Nat) : ∀ start frontier slots, rank frontier slots = fuel → capturedAt ≤ start →
      tickets.scan frontier slots draft ∈ waiting start →
      ScanAt original op.roots frontier.val (visit slots) (items slots) →
      ∃ tick collected, start < tick ∧ tickets.columns collected draft ∈ waiting tick ∧
        CapturedSlots original op.roots (items collected) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start frontier slots size sinceCapture queued scanning
      obtain ⟨offset, placed⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      have offer := run.services_position (.inl ⟨frontier, slots, draft, rfl⟩) start offset placed
      obtain ⟨status, after, updated, native, handoff⟩ := run.scan tick frontier slots draft offer
      have checked := RwLogVerified.Runtime.Term.Locals.step_covers_slots collector original (arena tick)
        op.roots frontier slots visit items laws (run.stable tick (by omega)) available captured scanning
      rw [native] at checked
      have step := (WP.spec_ok _).mp checked
      cases status with
      | Invalid | Capacity => exact handoff.elim
      | Done => exact ⟨tick + 1, updated, by omega, handoff, step⟩
      | Pending =>
        obtain ⟨known, shrank⟩ := step
        have smallerRank : rank after updated < fuel := size ▸ shrank
        obtain ⟨when, collected, later, queued, exactSlots⟩ :=
          smaller _ smallerRank (tick + 1) after updated rfl (by omega) handoff known
        exact ⟨when, collected, by omega, queued, exactSlots⟩
  exact finishes _ start frontier slots rfl sinceCapture queued scanning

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
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered)
    (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    {start : Nat} {slots : Slots} {draft : NativeDraft} (finite : (items slots).Finite)
    (queued : tickets.columns slots draft ∈ waiting start) :
    ∃ tick columns assembled, start ≤ tick ∧ Drained storage heap slots draft columns ∧
      Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
  have finishes (fuel : Nat) : ∀ start slots draft, (items slots).ncard = fuel →
      (items slots).Finite → tickets.columns slots draft ∈ waiting start →
      ∃ tick columns assembled, start ≤ tick ∧ Drained storage heap slots draft columns ∧
        Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start slots draft size finite queued
      obtain ⟨offset, placed⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      have offer := run.services_position (.inr ⟨slots, draft, rfl⟩) start offset placed
      obtain ⟨done, columns, rest, native, handoff⟩ := run.columns tick slots draft offer
      cases done with
      | true =>
        obtain ⟨assembled, attached, queued⟩ := handoff
        exact ⟨tick, columns, assembled, by omega, .done native, attached, queued⟩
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
        obtain ⟨when, finalColumns, assembled, later, drained, attached, queued⟩ :=
          smaller _ fewer (tick + 1) rest columns rfl (finite.subset shrank.subset) handoff
        exact ⟨when, finalColumns, assembled, by omega, .next native drained, attached, queued⟩
  exact finishes _ start slots draft rfl finite queued

/-- Every captured variable is emitted before the real primitive assembly
hands the completed draft to the shared solver. -/
theorem TemplateRun.primitive_draft_is_submitted
    (run : TemplateRun tickets collector storage heap op original capturedAt arena width waiting offered)
    (laws : StoreAt collector visit items) (reserves : Reserves storage) (exactQueue : QueueAt heap items)
    (available : Finset Usize)
    (captured : ∀ id, Reaches original op.roots id → id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {start : Nat} {frontier : Vec Usize} {slots : Slots} {draft : NativeDraft}
    (sinceCapture : capturedAt ≤ start) (queued : tickets.scan frontier slots draft ∈ waiting start)
    (scanning : ScanAt original op.roots frontier.val (visit slots) (items slots))
    (initiallyEmpty : draft.terms.columns.val = [])
    {symbol : Nat → Sym} {roots : List (Usize × Pat)} {scope : Nat} (handles : roots.map Prod.fst = op.roots)
    (inputs : ∀ root ∈ roots, Runtime.Term.GuardHead.TermIdAt original symbol scope root.1 root.2)
    (decode : NativeView → Pat)
    (reads : ∀ slot id : Usize, original.val[id.val]? = some (.Var slot) → decode ⟨id, 0#usize⟩ = .var slot.val) :
    ∃ scanDone tick collected columns assembled,
      start < scanDone ∧ scanDone ≤ tick ∧ CapturedSlots original op.roots (items collected) ∧
      Drained storage heap collected draft columns ∧ Covers (decodedDraft decode columns).columns
        (roots.flatMap (fun root => root.2.vars)) ∧
      Attached storage (width tick) op columns assembled ∧ tickets.handoff assembled ∈ waiting (tick + 1) := by
  obtain ⟨scanDone, collected, reached, waiting, exactSlots⟩ :=
    run.scan_is_submitted laws available captured sinceCapture queued scanning
  have finite := captured_slots_finite available (fun id reached => (captured id reached).1) exactSlots
  obtain ⟨tick, columns, assembled, later, drained, attached, handed⟩ :=
    run.columns_are_submitted reserves exactQueue finite waiting
  have covered := RwLogAnswers.PrimitiveDraft.drained_covers reserves exactQueue drained initiallyEmpty inputs
    (by simpa only [CapturedSlots, handles] using exactSlots) decode reads
  exact ⟨scanDone, tick, collected, columns, assembled, reached, later, exactSlots, drained, covered, attached, handed⟩

end RwLogVerified.RuntimePrimitiveService
