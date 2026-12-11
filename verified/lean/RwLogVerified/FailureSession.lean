import RwLogVerified.FailureCapture
import RwLogVerified.FailureReplayEval

/-!
# Retained finite-join failure evidence

The session owns one immutable captured table. Its certificate is borrowed
only while checking a request and can be moved independently of the table.
The stored grade and scope are checked before evidence can answer a request.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized alloc.vec

namespace RwLogVerified.FailureSession

open FailureReplay (SlotsAt SnapshotAt ExclusionAt ProofAt StatusAt)
open FailureReplayEval (EvalStatusAt AttemptAt EvaluationAt initialEval witnessValues)
open Optimized.FailureReplay (Snapshot Certificate Mask Exclusion Covers PossibleIn)

abbrev Pins := Array (Option U32) 2#usize

def pins (raw : Pins) : Mask 2 U32 := fun i => raw.val[i.val]'(raw.property.symm ▸ i.isLt)

private theorem pins_spec (raw : Pins) : SlotsAt raw.to_slice (pins raw) := by
  refine ⟨?_, ?_⟩
  · have h := raw.property
    simp only [Array.val_to_slice]
    scalar_tac
  · intro i
    simp only [Array.val_to_slice, pins]

def CertificateAt (certificate : Slice failure_replay.ProofEntry) (snapshot : Snapshot 2 U32)
    (mask : Mask 2 U32) (grade : Nat) : Prop :=
  ∃ proof : Certificate 2, List.Forall₂ ProofAt certificate.val proof ∧ Covers mask grade snapshot.entries proof

def EvidenceAt (evidence : failure_session.Evidence) (snapshot : Snapshot 2 U32) : Prop :=
  CertificateAt evidence.certificate.deref snapshot (pins evidence.mask) evidence.grade.val

private def proofView (evidence : failure_session.Evidence) (table : failure_replay.Snapshot) : failure_replay.Exclusion :=
  ⟨table, evidence.mask.to_slice, evidence.grade, evidence.certificate.deref⟩

private theorem view_spec (evidence : failure_session.Evidence) (table : failure_replay.Snapshot) :
    failure_session.Evidence.view evidence table ⦃ out => out = proofView evidence table ⦄ := by
  simp [failure_session.Evidence.view, failure_replay.borrow_checked, proofView, lift, bind_ok]

private theorem view_at {evidence : failure_session.Evidence} {table : failure_replay.Snapshot}
    {snapshot : Snapshot 2 U32} (hTable : SnapshotAt table snapshot) (hEvidence : EvidenceAt evidence snapshot) :
    ∃ ex : Exclusion snapshot, ExclusionAt (proofView evidence table) snapshot ex ∧
      ex.mask = pins evidence.mask ∧ ex.grade = evidence.grade.val := by
  obtain ⟨proof, hProof, hChecked⟩ := hEvidence
  exact ⟨⟨pins evidence.mask, evidence.grade.val, proof, hChecked⟩,
    ⟨hTable, pins_spec evidence.mask, hProof, rfl⟩, rfl, rfl⟩

private theorem checked_entries_spec (checked : failure_replay.Evaluation) :
    failure_replay.Evaluation.into_checked checked ⦃ out => out = checked.checked ⦄ := by
  simp [failure_replay.Evaluation.into_checked]

private theorem complete_certificate {checked : failure_replay.Evaluation} {snapshot : Snapshot 2 U32}
    {mask : Mask 2 U32} (h : EvaluationAt checked snapshot mask)
    (hLength : checked.checked.val.length = snapshot.entries.length) :
    CertificateAt checked.checked.deref snapshot mask checked.grade.val := by
  obtain ⟨proof, hProof, hChecked⟩ := h.checked.certificate
  rw [List.take_of_length_le hLength.ge] at hChecked
  exact ⟨proof, by simpa only [Vec.deref, Slice.from_val] using hProof, hChecked⟩

/-- Only `Witness` conveys a positive result after incomplete learning. -/
def DeclineAt (snapshot : Snapshot 2 U32) (mask : Mask 2 U32) (grade : Nat) : failure_session.UpdateStatus → Prop
  | .Stored => False
  | .Witness => PossibleIn snapshot.entries grade mask
  | _ => True

private def ChangeAt (snapshot : Snapshot 2 U32) (mask : Mask 2 U32) (grade : Nat)
    (old : Option (Slice failure_replay.ProofEntry)) : failure_session.Change → Prop
  | .ReuseCertificate => ∃ proof, old = some proof ∧ CertificateAt proof snapshot mask grade
  | .Install proof => CertificateAt proof.deref snapshot mask grade
  | .Declined status => DeclineAt snapshot mask grade status

private theorem from_evaluation_spec (initial : failure_replay.Evaluation) (snapshot : Snapshot 2 U32)
    (mask : Mask 2 U32) (fuel spent : Usize) (status : failure_replay.EvaluationStatus)
    (h : EvalStatusAt initial snapshot mask fuel spent status)
    (old : Option (Slice failure_replay.ProofEntry)) :
    failure_session.from_evaluation status ⦃ ChangeAt snapshot mask initial.grade.val old ⦄ := by
  unfold failure_session.from_evaluation
  cases status with
  | Exhausted checked =>
    obtain ⟨hChecked, ⟨_, _, hGrade⟩, hLength⟩ := h
    step with checked_entries_spec checked as ⟨proof, hProof⟩
    rw [hProof, ← hGrade]
    exact complete_certificate hChecked hLength
  | Witness witness =>
    rw [WP.spec_ok]
    obtain ⟨_, _, hi, hMask, hRow⟩ := h
    exact ⟨_, hMask, _, List.getElem_mem hi, hRow⟩
  | Paused _ => exact (WP.spec_ok _).mpr trivial
  | Invalid => exact h.elim

private def Installs : failure_session.Change → Prop
  | .Install _ | .ReuseCertificate => True
  | .Declined _ => False

private theorem from_attempt_spec (raw : failure_replay.Exclusion) (snapshot : Snapshot 2 U32)
    (old mask : Mask 2 U32) (oldCertificate : Certificate 2) (rawMask : Slice (Option U32)) (fuel : Usize)
    (attempt : failure_replay.Attempt) (h : AttemptAt raw snapshot old mask oldCertificate rawMask fuel attempt) :
    failure_session.from_attempt attempt.status ⦃ change =>
      ChangeAt snapshot mask raw.grade.val (some raw.certificate) change ∧
        (Installs change → Mask.Implies old mask) ⦄ := by
  unfold failure_session.from_attempt
  have hStatus := h.2
  cases hCase : attempt.status with
  | Replayed next =>
    rw [hCase] at hStatus
    obtain ⟨hImplies, model, hProof, hMask, hGrade, _, hCertificate⟩ := hStatus
    rw [WP.spec_ok]
    have hCert := hProof.proof
    change next.certificate = raw.certificate at hCertificate
    change model.grade = raw.grade.val at hGrade
    rw [hCertificate] at hCert
    exact ⟨⟨raw.certificate, rfl, model.certificate, hCert, by simpa only [hMask, hGrade] using model.checked⟩,
      fun _ => hImplies⟩
  | ReplayPaused _ | Inconclusive => exact (WP.spec_ok _).mpr ⟨trivial, False.elim⟩
  | Evaluated status =>
    rw [hCase] at hStatus
    obtain ⟨hImplies, _, allowance, used, _, _, hEval⟩ := hStatus
    refine WP.spec_mono (from_evaluation_spec _ snapshot mask allowance used status hEval (some raw.certificate)) ?_
    exact fun _ hChange => ⟨hChange, fun _ => hImplies⟩

private theorem learn_spec (table : failure_replay.Snapshot) (snapshot : Snapshot 2 U32)
    (hTable : SnapshotAt table snapshot) (requested : Pins) (grade fuel : Usize) :
    failure_session.learn table requested grade fuel ⦃ change spent =>
      spent.val ≤ fuel.val ∧ ChangeAt snapshot (pins requested) grade.val none change ⦄ := by
  unfold failure_session.learn
  simp only [lift, bind_ok]
  step with FailureReplayEval.reevaluate_spec table snapshot hTable requested.to_slice (pins requested)
    (pins_spec requested) grade fuel as ⟨evaluated, hSpent, hStatus⟩
  step with from_evaluation_spec _ snapshot (pins requested) fuel evaluated.charged evaluated.status hStatus none
    as ⟨change, hChange⟩
  exact ⟨hSpent, hChange⟩

private theorem weaken_spec (table : failure_replay.Snapshot) (snapshot : Snapshot 2 U32)
    (hTable : SnapshotAt table snapshot) (evidence : failure_session.Evidence)
    (hEvidence : EvidenceAt evidence snapshot) (requested : Pins) (fuel : Usize) :
    failure_session.weaken table evidence requested fuel ⦃ change spent =>
      spent.val ≤ fuel.val ∧ ChangeAt snapshot (pins requested) evidence.grade.val (some evidence.certificate.deref) change ∧
        (Installs change → Mask.Implies (pins evidence.mask) (pins requested)) ⦄ := by
  unfold failure_session.weaken
  step with view_spec evidence table as ⟨raw, hRaw⟩
  subst raw
  obtain ⟨ex, hAt, hOld, _⟩ := view_at hTable hEvidence
  simp only [lift, bind_ok]
  step with FailureReplayEval.try_weaken_spec _ snapshot ex hAt requested.to_slice (pins requested) (pins_spec requested) fuel
    as ⟨attempt, hAttempt⟩
  step with from_attempt_spec _ snapshot ex.mask (pins requested) ex.certificate requested.to_slice fuel attempt hAttempt
    as ⟨change, hChange, hImplies⟩
  exact ⟨hAttempt.1, hChange, by simpa only [hOld] using hImplies⟩

private def PermitAt (source request : failure_session.Scope) (fuel : Usize) : failure_session.Permit → Prop
  | .Ready remaining => request = source ∧ remaining.val + 1 = fuel.val
  | .Declined update => update.charged.val ≤ fuel.val ∧ update.charged.val ≤ 1 ∧
    ¬(request = source ∧ 0 < fuel.val) ∧
    (update.status = .Inconclusive ∨ update.status = .WrongScope)

private theorem permit_spec (source request : failure_session.Scope) (fuel : Usize) :
    failure_session.permit source request fuel ⦃ PermitAt source request fuel ⦄ := by
  unfold failure_session.permit
  split
  · refine (WP.spec_ok _).mpr ⟨by scalar_tac, by decide, ?_, .inl rfl⟩
    intro ⟨_, hCredit⟩
    scalar_tac
  · rename_i hFuel
    split
    · rename_i hWrong
      refine (WP.spec_ok _).mpr ⟨by scalar_tac, by decide, ?_, .inr rfl⟩
      rintro ⟨rfl, _⟩
      simp at hWrong
    · rename_i hProgram
      split
      · rename_i hWrong
        refine (WP.spec_ok _).mpr ⟨by scalar_tac, by decide, ?_, .inr rfl⟩
        rintro ⟨rfl, _⟩
        simp at hWrong
      · rename_i hQuery
        step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨remaining, hLeft, _⟩
        refine ⟨?_, by scalar_tac⟩
        cases request
        cases source
        congr <;> scalar_tac

/-- The retained evidence, when present, covers precisely this table. -/
structure SessionAt (snapshot : Snapshot 2 U32) (session : failure_session.FailureSession) : Prop where
  table : SnapshotAt (FailureCapture.view session.captured) snapshot
  evidence : ∀ {evidence}, session.evidence = some evidence → EvidenceAt evidence snapshot

/-- This source interpretation belongs to the owned captured table. -/
def SourceAt (encode : Sym → Option U32) (query : Rel) (session : failure_session.FailureSession) : Prop :=
  ∃ snapshot : Snapshot 2 U32, FailureReplaySource.compile encode 0 query = some snapshot ∧ SessionAt snapshot session

theorem new_spec (source : failure_session.Scope) (captured : failure_capture.Captured)
    {encode : Sym → Option U32} {query : Rel} (h : FailureCapture.CapturedAt encode query captured) :
    failure_session.FailureSession.new source captured ⦃ session =>
      session.source = source ∧ session.captured = captured ∧ session.evidence = none ∧ SourceAt encode query session ⦄ := by
  obtain ⟨snapshot, hCompiled, hTable⟩ := h
  exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, snapshot, hCompiled, hTable, fun he => by cases he⟩

private def UpdateEffect (snapshot : Snapshot 2 U32) (before after : failure_session.FailureSession)
    (request : failure_session.Scope) (mask : Pins) (grade : Option Usize) : failure_session.UpdateStatus → Prop
  | .Stored => request = before.source ∧ ∃ evidence, after.evidence = some evidence ∧ evidence.mask = mask ∧
    grade = some evidence.grade ∧ EvidenceAt evidence snapshot
  | .Witness => after.evidence = before.evidence ∧ request = before.source ∧
    ∃ g, grade = some g ∧ PossibleIn snapshot.entries g.val (pins mask)
  | _ => after.evidence = before.evidence

structure UpdateAt (snapshot : Snapshot 2 U32) (before after : failure_session.FailureSession)
    (request : failure_session.Scope) (mask : Pins) (grade : Option Usize) (fuel : Usize)
    (report : failure_session.Update) : Prop where
  budget : report.charged.val ≤ fuel.val
  sameScope : after.source = before.source
  sameTable : after.captured = before.captured
  effect : UpdateEffect snapshot before after request mask grade report.status

private theorem retain_denied {snapshot : Snapshot 2 U32} {before : failure_session.FailureSession}
    {request : failure_session.Scope} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {update : failure_session.Update} (h : PermitAt before.source request fuel (.Declined update)) :
    UpdateAt snapshot before before request mask grade fuel update := by
  refine ⟨h.1, rfl, rfl, ?_⟩
  rcases h.2.2.2 with he | he <;> rw [he] <;> rfl

private theorem retain_decline {snapshot : Snapshot 2 U32} {session : failure_session.FailureSession}
    {request : failure_session.Scope} {mask : Pins} {grade : Option Usize} {g fuel charged : Usize}
    {status : failure_session.UpdateStatus} (hGrade : grade = some g) (hScope : request = session.source)
    (hWork : charged.val ≤ fuel.val) (hDecline : DeclineAt snapshot (pins mask) g.val status) :
    UpdateAt snapshot session session request mask grade fuel ⟨status, charged⟩ := by
  refine ⟨hWork, rfl, rfl, ?_⟩
  cases status
  all_goals try rfl
  · exact hDecline.elim
  · exact ⟨rfl, hScope, g, hGrade, hDecline⟩

theorem UpdateAt.session {snapshot : Snapshot 2 U32} {before after : failure_session.FailureSession}
    {request : failure_session.Scope} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {report : failure_session.Update} (h : UpdateAt snapshot before after request mask grade fuel report)
    (hBefore : SessionAt snapshot before) : SessionAt snapshot after := by
  refine ⟨h.sameTable.symm ▸ hBefore.table, ?_⟩
  intro evidence he
  have hEffect := h.effect
  cases hStatus : report.status <;> rw [hStatus] at hEffect
  case Stored =>
    obtain ⟨_, _, hNew, _, _, hCert⟩ := hEffect
    exact Option.some.inj (he.symm.trans hNew) ▸ hCert
  case Witness => exact hBefore.evidence (hEffect.1.symm.trans he)
  all_goals exact hBefore.evidence (hEffect.symm.trans he)

theorem UpdateAt.source {snapshot : Snapshot 2 U32} {before after : failure_session.FailureSession}
    {request : failure_session.Scope} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {report : failure_session.Update} {encode : Sym → Option U32} {query : Rel}
    (h : UpdateAt snapshot before after request mask grade fuel report)
    (hBefore : SessionAt snapshot before)
    (hCompiled : FailureReplaySource.compile encode 0 query = some snapshot) : SourceAt encode query after :=
  ⟨snapshot, hCompiled, h.session hBefore⟩

/-- A rejected weakening can report a concrete source witness at its
requested premises and the checked grade. -/
theorem UpdateAt.source_witness {snapshot : Snapshot 2 U32} {before after : failure_session.FailureSession}
    {request : failure_session.Scope} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {report : failure_session.Update} {P : Program} {q : Rel}
    {observe : Optimized.FailureReplay.Assignment 2 U32 → GTerm × GTerm}
    (h : UpdateAt snapshot before after request mask grade fuel report) (hWitness : report.status = .Witness)
    (bridge : Optimized.FailureReplay.SourceBridge snapshot P q observe) :
    request = before.source ∧ ∃ g, grade = some g ∧ ∃ v, Mask.Accepts (pins mask) v ∧
      observe v ∈ levelPairs P g.val q := by
  have hEffect := h.effect
  rw [hWitness] at hEffect
  obtain ⟨_, hScope, g, hg, values, hMask, hRows⟩ := hEffect
  exact ⟨hScope, g, hg, values, hMask, (bridge.exactAt _ _).mp hRows⟩

/-- Learning stores a complete checked proof or preserves the old evidence. -/
theorem session_learn_spec (session : failure_session.FailureSession) (snapshot : Snapshot 2 U32)
    (request : failure_session.Scope) (mask : Pins) (grade fuel : Usize) (hs : SessionAt snapshot session) :
    session.learn request mask grade fuel ⦃ update next =>
      UpdateAt snapshot session next request mask (some grade) fuel update ⦄ := by
  unfold failure_session.FailureSession.learn
  step with permit_spec session.source request fuel as ⟨permission, hPermit⟩
  cases permission with
  | Declined denied => exact (WP.spec_ok _).mpr (retain_denied hPermit)
  | Ready remaining =>
    obtain ⟨hScope, hCredit⟩ := hPermit
    step with FailureCapture.snapshot_spec session.captured as ⟨table, hTable⟩
    step with learn_spec table snapshot (hTable ▸ hs.table) mask grade remaining as ⟨change, spent, hBudget, hChange⟩
    step with Usize.add_spec (x := 1#usize) (y := spent) (by scalar_tac) as ⟨charged, hCharge⟩
    have hWork : charged.val ≤ fuel.val := by scalar_tac
    cases change with
    | ReuseCertificate =>
      obtain ⟨_, impossible, _⟩ := hChange
      contradiction
    | Install proof => exact (WP.spec_ok _).mpr ⟨hWork, rfl, rfl, hScope, _, rfl, rfl, rfl, hChange⟩
    | Declined status => exact (WP.spec_ok _).mpr (retain_decline rfl hScope hWork hChange)

/-- Generalizing a premise uses the same grade and table. Incomplete and
witnessed attempts retain the prior evidence. -/
theorem session_weaken_spec (session : failure_session.FailureSession) (snapshot : Snapshot 2 U32)
    (request : failure_session.Scope) (mask : Pins) (fuel : Usize) (hs : SessionAt snapshot session) :
    session.try_weaken request mask fuel ⦃ update next =>
      UpdateAt snapshot session next request mask (session.evidence.map (·.grade)) fuel update ∧
      (update.status = .Stored → ∃ old, session.evidence = some old ∧
        Mask.Implies (pins old.mask) (pins mask)) ⦄ := by
  unfold failure_session.FailureSession.try_weaken
  step with permit_spec session.source request fuel as ⟨permission, hPermit⟩
  cases permission with
  | Declined denied =>
    refine (WP.spec_ok _).mpr ⟨retain_denied hPermit, ?_⟩
    intro hStored
    rcases hPermit.2.2.2 with he | he <;> rw [he] at hStored <;> cases hStored
  | Ready remaining =>
    obtain ⟨hScope, hCredit⟩ := hPermit
    cases he : session.evidence with
    | none => exact (WP.spec_ok _).mpr ⟨⟨by scalar_tac, rfl, rfl, rfl⟩, fun hn => by cases hn⟩
    | some evidence =>
      step with FailureCapture.snapshot_spec session.captured as ⟨table, hTable⟩
      step with weaken_spec table snapshot (hTable ▸ hs.table) evidence (hs.evidence he) mask remaining
        as ⟨change, spent, hBudget, hChange, hImplies⟩
      step with Usize.add_spec (x := 1#usize) (y := spent) (by scalar_tac) as ⟨charged, hCharge⟩
      have hWork : charged.val ≤ fuel.val := by scalar_tac
      cases change with
      | ReuseCertificate =>
        obtain ⟨proof, hProof, hChange⟩ := hChange
        cases hProof
        exact (WP.spec_ok _).mpr ⟨⟨hWork, rfl, rfl, hScope, _, rfl, rfl, rfl, hChange⟩,
          fun _ => ⟨evidence, rfl, hImplies trivial⟩⟩
      | Install proof =>
        exact (WP.spec_ok _).mpr ⟨⟨hWork, rfl, rfl, hScope, _, rfl, rfl, rfl, hChange⟩,
          fun _ => ⟨evidence, rfl, hImplies trivial⟩⟩
      | Declined status =>
        refine (WP.spec_ok _).mpr ⟨retain_decline rfl hScope hWork hChange, ?_⟩
        intro hStored
        change status = .Stored at hStored
        rw [hStored] at hChange
        exact hChange.elim

/-- A returned Boolean decides reuse exactly. With no Boolean, at most
one scope check was charged and the reuse preconditions did not all hold. -/
structure ProbeAt (session : failure_session.FailureSession) (request : failure_session.Scope)
    (mask : Pins) (grade fuel : Usize) (result : failure_replay.Probe) : Prop where
  budget : result.charged.val ≤ fuel.val
  reply : match result.answer with
    | none => result.charged.val ≤ 1 ∧
      ¬(request = session.source ∧ 4 ≤ fuel.val ∧ ∃ evidence, session.evidence = some evidence)
    | some answer => result.charged.val = 4 ∧ request = session.source ∧ 4 ≤ fuel.val ∧
      ∃ evidence, session.evidence = some evidence ∧
        (answer = true ↔ grade.val ≤ evidence.grade.val ∧ Mask.Implies (pins mask) (pins evidence.mask))

/-- The learned proof is reused for the identical scope and a stronger
mask at a compatible grade, for one scope check plus one probe. -/
theorem session_probe_spec (session : failure_session.FailureSession) (snapshot : Snapshot 2 U32)
    (request : failure_session.Scope) (mask : Pins) (grade fuel : Usize) (hs : SessionAt snapshot session) :
    session.probe request mask grade fuel ⦃ ProbeAt session request mask grade fuel ⦄ := by
  unfold failure_session.FailureSession.probe
  step with permit_spec session.source request fuel as ⟨permission, hPermit⟩
  cases permission with
  | Declined update =>
    refine (WP.spec_ok _).mpr ⟨hPermit.1, hPermit.2.1, ?_⟩
    rintro ⟨he, hFuel, _⟩
    exact hPermit.2.2.1 ⟨he, by omega⟩
  | Ready remaining =>
    obtain ⟨hScope, hCredit⟩ := hPermit
    cases he : session.evidence with
    | none =>
      refine (WP.spec_ok _).mpr ⟨by scalar_tac, le_rfl, ?_⟩
      rintro ⟨_, _, _, hSome⟩
      rw [he] at hSome
      contradiction
    | some evidence =>
      step with FailureCapture.snapshot_spec session.captured as ⟨table, hTable⟩
      step with view_spec evidence table as ⟨raw, hRaw⟩
      subst raw
      obtain ⟨ex, hEx, hMask, hGrade⟩ := view_at (hTable ▸ hs.table) (hs.evidence he)
      simp only [lift, bind_ok]
      step with FailureReplay.probe_spec _ snapshot ex hEx mask.to_slice (pins mask) (pins_spec mask) grade remaining
        as ⟨checked, hChecked⟩
      by_cases enough : 2 + 1 ≤ remaining.val
      · rw [ite_eq_left enough] at hChecked
        have hCharge := hChecked.2
        step with Usize.add_spec (x := 1#usize) (y := checked.charged) (by scalar_tac) as ⟨charged, hAdd⟩
        refine ⟨by scalar_tac, ?_⟩
        change (match checked.answer with | none => _ | some answer => _)
        rw [hChecked.1]
        refine ⟨by scalar_tac, hScope, by omega, evidence, he, ?_⟩
        rw [Optimized.FailureReplay.checkReuse_exact, hGrade, hMask]
      · rw [ite_eq_right enough] at hChecked
        have hCharge := hChecked.2
        step with Usize.add_spec (x := 1#usize) (y := checked.charged) (by scalar_tac) as ⟨charged, hAdd⟩
        refine ⟨by scalar_tac, ?_⟩
        change (match checked.answer with | none => _ | some answer => _)
        rw [hChecked.1]
        exact ⟨by scalar_tac, fun ⟨_, hf, _⟩ => enough (by omega)⟩

/-- A positive reuse answer excludes the pinned source slice at the
requested grade. The scope guard cannot substitute a different table. -/
theorem session_probe_source_empty_spec (session : failure_session.FailureSession)
    (request : failure_session.Scope) (mask : Pins) (grade fuel : Usize)
    {encode : Sym → Option U32} {q : Rel} {label : U32 → Sym} (hSource : SourceAt encode q session)
    (hkeys : ∀ n k, encode n = some k → label k = n) (hinj : Function.Injective label) (P : Program) :
    session.probe request mask grade fuel ⦃ result => result.charged.val ≤ fuel.val ∧
      (result.answer = some true → request = session.source ∧
        levelPairs P grade.val q ∩ {pair | ∃ v, Mask.Accepts (pins mask) v ∧ FailureReplaySource.observe label v = pair} = ∅) ⦄ := by
  obtain ⟨snapshot, hCompiled, hs⟩ := hSource
  have bridge := FailureReplaySource.compile_sourceBridge hkeys hinj P q 0 hCompiled
  refine WP.spec_mono (session_probe_spec session snapshot request mask grade fuel hs) ?_
  intro result hResult
  refine ⟨hResult.budget, fun hYes => ?_⟩
  have hReply := hResult.reply
  rw [hYes] at hReply
  obtain ⟨_, hScope, _, evidence, he, hFits⟩ := hReply
  obtain ⟨ex, _, hMask, hGrade⟩ := view_at hs.table (hs.evidence he)
  have compatible := hFits.mp rfl
  have accepted : Optimized.FailureReplay.checkReuse ex (pins mask) grade.val = true := by
    rw [Optimized.FailureReplay.checkReuse_exact, hGrade, hMask]
    exact compatible
  exact ⟨hScope, Optimized.FailureReplay.checkReuse_source_empty bridge accepted⟩

end RwLogVerified.FailureSession
