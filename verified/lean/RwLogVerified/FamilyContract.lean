import RwLog.Optimized.Recurrence
import RwLogVerified.RecurrenceCertificate
import RwLogVerified.FamilyGate

/-! Relational observations of the actual mixed exact-family interface. -/

namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference (PublicContract publishedPairs)
open RwLog.Optimized

def recurrencePairs (spell : Nat → Sym) (claim : recurrence.RecurrenceClaim) : PRel :=
  (Recurrence.Summary.mk 1).pairs ⟨spell claim.zero.val, spell claim.successor.val⟩

def observedPairs (spell : Nat → Sym) (M : Interp) (state : query.Query) : PRel :=
  publishedPairs spell state.protected M ∪
    match state.exact with
    | none => ∅
    | some exact => recurrencePairs spell exact.claim

/-- The protected prefix and the optional exact-family slot jointly form
the public result at each call boundary. -/
private theorem compose_contract (P : Program) (root : Rel) (spell : Nat → Sym)
    (formed : P.WellFormed root) (base : gate.Query) (offer : Option query.FamilyClaim)
    (pending : base.status = .Pending) (empty : base.published.val = [])
    (old : PublicContract P root Gate.PublicRun (fun state => publishedPairs spell state P.sorts.interp)
      (fun state => state.status = .Complete) base)
    (decision : ∀ claim, ∃ yes, recurrence.check base.reference.input base.reference.input.root claim = .ok yes)
    (exactness : ∀ claim, recurrence.check base.reference.input base.reference.input.root claim = .ok true →
      recurrencePairs spell claim = P.pairs root) :
    PublicContract P root Run (observedPairs spell P.sorts.interp)
      (fun state => state.status = .ok .Complete) ⟨base, offer, none⟩ := by
  let started : query.Query := ⟨base, offer, none⟩
  have prefix_sound {after credits} (actual : Run started credits after) :
      publishedPairs spell after.protected P.sorts.interp ⊆ P.pairs root := by
    obtain ⟨_, trace⟩ := actual.protected_trace
    exact old.sound trace
  have proven {after credits exact} (actual : Run started credits after)
      (exposed : after.exact = some exact) : recurrencePairs spell exact.claim = P.pairs root := by
    have accepted := (actual.accepted rfl exposed).1
    rw [actual.keeps_input] at accepted
    exact exactness _ accepted
  have sound {after credits} (actual : Run started credits after) :
      observedPairs spell P.sorts.interp after ⊆ P.pairs root := by
    cases family : after.exact with
    | none => simpa [observedPairs, family] using prefix_sound actual
    | some _ =>
      simp only [observedPairs, family, proven actual family]
      exact Set.union_subset (prefix_sound actual) Set.Subset.rfl
  have honest {after credits} (actual : Run started credits after)
      (complete : after.status = .ok .Complete) : observedPairs spell P.sorts.interp after = P.pairs root := by
    cases family : after.exact with
    | none =>
      obtain ⟨_, trace⟩ := actual.protected_trace
      rw [protected_status family] at complete
      simpa [observedPairs, family] using old.completeReport trace (Result.ok_injective complete)
    | some exact =>
      apply Set.Subset.antisymm (sound actual)
      simp [observedPairs, family, proven actual family]
  have lift_trace {target credits} (ran : Gate.PublicRun base credits target) :
      ∃ after spent, Run started spent after ∧
        publishedPairs spell target P.sorts.interp ⊆ observedPairs spell P.sorts.interp after ∧
        (target.status = .Complete → after.status = .ok .Complete) := by
    have lift_clear {current spent} (path : Run started spent current)
        (kept : current.protected = base) (clear : current.proposal = none) (nothing : current.exact = none) :
        ∃ after spent, Run started spent after ∧
          publishedPairs spell target P.sorts.interp ⊆ observedPairs spell P.sorts.interp after ∧
          (target.status = .Complete → after.status = .ok .Complete) := by
      rw [← kept] at ran
      obtain ⟨after, trace, arrived, _, noExact⟩ := path.follow_protected clear nothing ran
      exact ⟨after, _, trace, by simp [observedPairs, arrived, noExact],
        fun complete => by rw [protected_status noExact, arrived, complete]⟩
    cases candidate : offer with
    | none => exact lift_clear (.start (started := started)) rfl candidate rfl
    | some proposal =>
      cases proposal with
      | Recurrence claim =>
        obtain ⟨accepted, judged⟩ := decision claim
        obtain ⟨after, used, path, kept, clear, exact⟩ := resolve_startup_offer base claim pending empty judged
        have trace : Run started used after := by simpa [started, candidate] using path
        cases accepted with
        | false => exact lift_clear trace kept clear (by simpa using exact)
        | true =>
          have yes : after.exact = some ⟨claim, 0#usize, 1#usize⟩ := by simpa using exact
          have finished := settled_status yes
          exact ⟨after, used, trace, by rw [honest trace finished]; exact old.sound ran,
            fun _ => finished⟩
  have complete (point) (member : point ∈ P.pairs root) :
      ∃ after spent, Run started spent after ∧ point ∈ observedPairs spell P.sorts.interp after := by
    obtain ⟨target, _, ran, seen⟩ := old.complete point member
    obtain ⟨after, spent, trace, retained, _⟩ := lift_trace ran
    exact ⟨after, spent, trace, retained seen⟩
  refine ⟨sound, complete, ?_, ?_, honest, ?_, ?_⟩
  · intro n
    obtain ⟨target, _, ran, covered⟩ := old.symbolic n
    obtain ⟨after, spent, trace, retained, _⟩ := lift_trace ran
    exact ⟨after, spent, trace, covered.trans retained⟩
  · intro span derived
    obtain ⟨target, _, ran, covered⟩ := old.derivations span derived
    obtain ⟨after, spent, trace, retained, _⟩ := lift_trace ran
    exact ⟨after, spent, trace, covered.trans retained⟩
  · intro terminates
    obtain ⟨target, _, ran, complete⟩ := old.preservesTermination terminates
    obtain ⟨after, spent, trace, _, finishes⟩ := lift_trace ran
    exact ⟨after, spent, trace, finishes complete⟩
  · rw [EpochTrace.allEmittedPairs_eq_pairs formed]
    ext point
    constructor
    · rintro ⟨_, _, trace, reported⟩
      exact sound trace reported
    · exact complete point


/-- Successful typed startup and arbitrary calls of the extracted family
gate satisfy the source contract. The unverified proposer may supply any
claim. Only the actual checked source can authorize an exact family. -/
theorem checked_family_contract {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : SourceCertificate.RawProgram} {root : SourceCertificate.RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {base : gate.Query}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup}
    {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.Certificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    {offer : Option query.FamilyClaim} {started : query.Query}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw root before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok base))
    (created : query.Query.new base offer = .ok started) :
    ∃ spell, (DirectReference.GateRoom base →
      PublicContract (DirectReference.sourceProgram raw) (SourceCertificate.sourceRel root) Run
        (observedPairs spell (DirectReference.sourceProgram raw).sorts.interp)
        (fun state => state.status = .ok .Complete) started) := by
  obtain ⟨spell, checked, contract⟩ :=
    DirectReference.checked_public_contract bytesAt structureRun pendingRun finished
  have formed := (Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished).1
  obtain rfl : started = query.Query.mk base offer none := (Result.ok_injective created).symm
  refine ⟨spell, fun room => compose_contract _ _ spell formed base offer checked.pending
    checked.empty (contract room) (fun claim => RecurrenceCertificate.check_total _ _ claim) ?_⟩
  intro claim approved
  rw [checked.root] at approved
  have terms : (Gate.inputTape input claims).terms.val = base.reference.input.terms.val := by
    rw [← Runtime.Term.deref_list, checked.input.terms]
  obtain ⟨zero, successor, zeroAt, successorAt, exactPairs⟩ :=
    RecurrenceCertificate.check_exact_pairs checked.accepted checked.input.instructions.symm
      checked.bodies.symm terms approved
  simpa only [recurrencePairs, checked.input.spells _ _ zeroAt, checked.input.spells _ _ successorAt]
    using exactPairs.symm

end RwLogVerified.FamilyGate
