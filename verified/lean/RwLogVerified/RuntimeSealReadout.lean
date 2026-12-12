import RwLogVerified.RuntimeAdvance

/-! Physical seal receipts and the root observer's exact Drain branch. -/

namespace RwLogVerified.RuntimeSealReadout

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)
open RuntimeRootDispatch (ReturnedAt)
open RuntimeRootCompletion (ObserverFrames)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
  {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

variable (root : RuntimeRootDispatch.Readout storage first allocated rows)

def bit (state : S) (table : Usize) : Bool :=
  (((root.subscription.tables state).val[table.val]?).map root.subscription.closedOf).getD false

private abbrev deliveryWork (Job Row Reduce Key : Type) :=
  producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row) Reduce Key

private theorem observed_call {A : Type} {call : Result A} {post : A → Prop}
    (proved : call ⦃ out => post out ⦄) :
    call ⦃ out => call = .ok out ∧ post out ⦄ := by
  cases ran : call using Result.cases with
  | ret out => exact (WP.spec_ok _).mpr ⟨rfl, (WP.spec_ok _).mp (ran ▸ proved)⟩
  | div => exact ((WP.spec_div.mp (ran ▸ proved)).elim)
  | vis event next => exact ((WP.spec_vis _ _).mp (ran ▸ proved)).elim

/-- The Engine writes only the selected table's bit when sealing. Its
controller's other callbacks and returned phase write leave bits alone. -/
structure Physical : Prop where
  sealOther : ∀ before target, root.host.«seal» before target ⦃ out =>
    ∀ other, other ≠ target → bit root out.2 other = bit root before other ⦄
  sealOk : ∀ before target, root.host.«seal» before target ⦃ out =>
    ∀ table sealed,
      (root.subscription.tables before).val[target.val]? = some table →
      (root.subscription.tables out.2).val[target.val]? = some sealed →
      delivery.seal_active (deliveryWork Job Row Reduce Key) storage.fifo
        (root.subscription.closedOf table) (root.subscription.cellOf table).outstanding
        (root.subscription.readersOf table).len target (storage.storage before) (allocated before) =
        .ok (.Ok (), root.subscription.closedOf sealed, storage.storage out.2, allocated out.2) →
      out.1 = .Ok () ⦄
  extend : ∀ before, root.host.extend_layer before ⦃ out => bit root out.2 = bit root before ⦄
  watch : ∀ before target instruction, root.host.watch before target instruction ⦃ out =>
    bit root out.2 = bit root before ⦄
  build : ∀ before, root.host.schedule_build before ⦃ out => bit root out.2 = bit root before ⦄
  copy : ∀ before target, root.host.schedule_copy before target ⦃ out => bit root out.2 = bit root before ⦄
  publish : ∀ before target row, root.publishRow before target row ⦃ out => bit root out.2 = bit root before ⦄
  observedPhase : ∀ before target result after prior next stepped,
    service.closure.observeRoot before target result after →
    root.phase before = some prior →
    completion.observe_root root.host before target prior = .ok (.Ok next, stepped) →
    root.phase after = some next → bit root after = bit root stepped

/-- The actual successful Engine seal and the exact producer cell and
allocation changes returned by the extracted native kernel. -/
structure NativeSealAt (before : S) (target : Usize) (after : S) : Prop where
  openBefore : bit root before target = false
  closedAfter : bit root after target = true
  call : root.host.«seal» before target = .ok (.Ok (), after)
  receipt : ∃ old sealed,
    (root.subscription.tables before).val[target.val]? = some old ∧
    (root.subscription.tables after).val[target.val]? = some sealed ∧
    RuntimeRelay.SealAt producer.Work.CloseReaders target (root.subscription.readersOf old).len
      (root.subscription.cellOf old).outstanding (root.subscription.closedOf old)
      (pending before) (pending after) (allocated before) (allocated after)
      (.Ok ()) (root.subscription.closedOf sealed)

private theorem failed_bit {W : Type} {notice : Usize → Usize → Usize → W} {target readers count : Usize}
    {old new : Bool} {before after : List (queue.Ticketed W)} {start stop : U64} {error : delivery.DeliveryError}
    (receipt : RuntimeRelay.SealAt notice target readers count old before after start stop (.Err error) new) :
    new = old := by
  unfold RuntimeRelay.SealAt at receipt
  split at receipt
  · exact receipt.2.1
  · split at receipt
    · cases receipt.1
    · rename_i _ queued
      cases old with
      | false => exact receipt.2.1
      | true => exact (queued (Or.inl rfl)).elim

theorem seal_bit_spec (physical : Physical root) (before : S) (selected watched : Usize) :
    root.host.«seal» before selected ⦃ out =>
      bit root out.2 watched = bit root before watched ∨
      selected = watched ∧ NativeSealAt root before watched out.2 ⦄ := by
  by_cases same : selected = watched
  · subst selected
    apply WP.spec_mono (observed_call (WP.spec_and (root.sealRoot before watched) (physical.sealOk before watched)))
    rintro ⟨result, after⟩ ⟨outer, ⟨_, _, _, _, old, sealed, native, oldAt, newAt, raw⟩, mapped⟩
    let readers := (root.subscription.readersOf old).len
    let count := (root.subscription.cellOf old).outstanding
    let closed := root.subscription.closedOf old
    have checked := RuntimeRelay.seal_active_spec (deliveryWork Job Row Reduce Key) storage.fifo
      storage.entries storage.fifoLaw producer.Work.CloseReaders readers watched count closed
      (storage.storage before) (allocated before) ((WP.spec_ok _).mpr rfl)
    dsimp only [readers, count, closed] at checked
    rw [raw, WP.spec_ok] at checked
    change RuntimeRelay.SealAt producer.Work.CloseReaders watched readers count closed
      (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
      (allocated before) (allocated after) native (root.subscription.closedOf sealed) at checked
    rw [storage.aligned, storage.aligned] at checked
    have oldBit : bit root before watched = root.subscription.closedOf old := by simp [bit, oldAt]
    have newBit : bit root after watched = root.subscription.closedOf sealed := by simp [bit, newAt]
    cases native with
    | Err error =>
      exact .inl (newBit.trans ((failed_bit checked).trans oldBit.symm))
    | Ok done =>
      cases done
      have sealedBit := newBit.trans checked.closed_after
      cases prior : bit root before watched with
      | true => exact .inl sealedBit
      | false =>
        have success := mapped old sealed oldAt newAt raw
        exact .inr ⟨rfl, prior, sealedBit, success ▸ outer, old, sealed, oldAt, newAt, checked⟩
  · exact WP.spec_mono (physical.sealOther before selected) (fun _ kept => .inl (kept watched (Ne.symm same)))

/-- Only a Drain observer with no outstanding row work can seal.
The wrapper's phase write preserves the result of the actual callback. -/
structure DrainAt (before : S) (target : Usize) (result : core.result.Result Bool Error) (after : S) : Prop where
  rootRead : root.root before = some target
  phase : root.phase before = some .Drain
  idle : root.view.rowWork before target = 0#usize
  observed : service.closure.observeRoot before target result after
  sealed : ∃ output, NativeSealAt root before target output ∧ bit root after = bit root output

theorem observer_bit (physical : Physical root)
    {before after : S} {target : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before target result after) (watched : Usize) :
    bit root after watched = bit root before watched ∨ target = watched ∧ DrainAt root before target result after := by
  have returned := root.observe _ _ _ _ observed
  by_cases isRoot : root.root before = some target
  · rw [ite_eq_left isRoot] at returned
    cases phase : root.phase before with
    | none =>
      rw [phase] at returned
      exact .inl (returned.2 ▸ rfl)
    | some prior =>
      rw [phase] at returned
      let frame := fun a b => bit root b watched = bit root a watched ∨
        target = watched ∧ prior = .Drain ∧ root.view.rowWork before target = 0#usize ∧ NativeSealAt root before watched b
      have frames : ObserverFrames root.host root.view frame before target prior := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro instruction
          exact WP.spec_mono (physical.watch before target instruction) (fun _ kept => .inl (congrFun kept watched))
        · exact WP.spec_mono (physical.build before) (fun _ kept => .inl (congrFun kept watched))
        · exact WP.spec_mono (physical.copy before target) (fun _ kept => .inl (congrFun kept watched))
        · intro isDrain idle
          exact WP.spec_mono (seal_bit_spec root physical before target watched) (fun _ handoff =>
            handoff.imp id (fun ⟨same, sealed⟩ => ⟨same, isDrain, idle, sealed⟩))
      have checked := RuntimeRootCompletion.observe_root_exact_frame_spec root.host root.view root.laws
        before target prior frames (.inl rfl)
      obtain ⟨outcome, stepped, called, installed⟩ := returned
      rw [called, WP.spec_ok] at checked
      have kept : bit root after = bit root stepped := by
        cases outcome with
        | Err error =>
          change result = .Err error ∧ after = stepped at installed
          obtain ⟨_, same⟩ := installed
          exact congrArg (bit root) same
        | Ok next =>
          change (match root.phase stepped with
            | none => result = .Err root.invalid ∧ after = stepped
            | some _ => ∃ value, completion.RootPhase.owns_publication next = .ok value ∧
                result = .Ok value ∧ root.phase after = some next ∧ _) at installed
          cases current : root.phase stepped with
          | none =>
            rw [current] at installed
            obtain ⟨_, same⟩ := installed
            exact congrArg (bit root) same
          | some old =>
            rw [current] at installed
            obtain ⟨_, _, _, outputPhase, _⟩ := installed
            exact physical.observedPhase _ _ _ _ _ _ _ observed phase called outputPhase
      obtain ⟨_, provenance⟩ := checked
      change bit root stepped watched = bit root before watched ∨
        target = watched ∧ prior = .Drain ∧ root.view.rowWork before target = 0#usize ∧
          NativeSealAt root before watched stepped at provenance
      rcases provenance with same | ⟨targetAt, drained, idle, sealed⟩
      · exact .inl ((congrFun kept watched).trans same)
      · have drainedPhase : root.phase before = some .Drain := phase.trans (congrArg some drained)
        exact .inr ⟨targetAt, isRoot, drainedPhase, idle, observed, stepped, targetAt.symm ▸ sealed, kept⟩
  · rw [ite_eq_right isRoot] at returned
    exact .inl (returned.2 ▸ rfl)

end RwLogVerified.RuntimeSealReadout
