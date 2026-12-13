import RwLogVerified.FollowProtected
import RwLogVerified.GroundAutomaton
import RwLogVerified.PublicSlots

/-! End-to-end semantics of the public protected and compiled family observations. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference (PublicContract publishedPairs)
open RwLog.Optimized

/-- Ground pairs represented by the partial table claims retained for publication. -/
def partialPairs (decode : Nat → GTerm) (state : query.Query) : PRel :=
  {point | ∃ claim ∈ state.partial.val, ∃ snapshot, claim.table = some snapshot ∧
    point ∈ TableCertificate.unbound_pairs decode snapshot (scopeOf state).input.root}

def observedPairs (tape : source.SourceTape) (spell : Nat → Sym) (decode : Nat → GTerm) (M : Interp) (state : query.Query) : PRel :=
  (publishedPairs spell state.protected M ∪ partialPairs decode state) ∪
    match state.exact, state.family with
    | some exact, some claim =>
      if exact.index < exact.end then FamilyCertificate.pairs tape M spell decode claim.table claim.entries.val exact.root.val
      else ∅
    | _, _ => ∅

private theorem compose_contract (tape : source.SourceTape) (P : Program) (root : Rel) (spell : Nat → Sym)
    (decode : Nat → GTerm)
    (formed : P.WellFormed root) (started : query.Query)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (emptyProtected : started.protected.published.val = [])
    (emptyLedger : publication.Ledger.new = .ok started.ledger)
    (old : PublicContract P root Gate.PublicRun (fun state => publishedPairs spell state P.sorts.interp)
      (fun state => state.status = .Complete) started.protected)
    (lower : ∀ snapshot, TableScan.DerivationsAt (scopeOf started) snapshot →
      TableCertificate.unbound_pairs decode snapshot (scopeOf started).input.root ⊆ P.pairs root)
    (exactness : ∀ claim, FamilyCertificate.CheckedPrefix (scopeOf started) claim .Accepted →
      ∃ final, final + 1 = claim.entries.val.length ∧
        FamilyCertificate.pairs tape P.sorts.interp spell decode claim.table claim.entries.val final = P.pairs root ∧
        (∀ id : Usize, ∃ size, family.publication_size claim id = .ok size ∧
          (size = 1#usize ∨ (size = 0#usize ∧
            FamilyCertificate.pairs tape P.sorts.interp spell decode claim.table claim.entries.val id.val = ∅)))) :
    PublicContract P root Run (observedPairs tape spell decode P.sorts.interp)
      (fun state => state.status = .ok .Complete) started := by
  have protected_run {after credits} (actual : Run started credits after) :
      ∃ used, Gate.PublicRun started.protected used after.protected := by
    obtain ⟨_, _, ⟨used, trace, _⟩, _⟩ :=
      actual.protected_service noFamily unpublished noAdmission emptyPartial
    exact ⟨used, trace⟩
  have prefix_sound {after credits} (actual : Run started credits after) :
      publishedPairs spell after.protected P.sorts.interp ⊆ P.pairs root := by
    obtain ⟨_, trace⟩ := protected_run actual
    exact old.sound trace
  have partial_sound {after credits} (actual : Run started credits after) :
      partialPairs decode after ⊆ P.pairs root := by
    obtain ⟨sameScope, _, _, _⟩ := actual.protected_service noFamily unpublished noAdmission emptyPartial
    rintro point ⟨claim, stored, snapshot, tableAt, member⟩
    obtain ⟨checked, tableAt', valid⟩ :=
      actual.partial_derivations noFamily unpublished noAdmission emptyPartial claim stored
    obtain rfl := Option.some.inj (tableAt'.symm.trans tableAt)
    rw [sameScope] at member
    exact lower _ valid member
  have proven {after credits exact} (actual : Run started credits after) (seen : after.exact = some exact) :
      ∃ claim, after.family = some claim ∧
        (if exact.index < exact.end then FamilyCertificate.pairs tape P.sorts.interp spell decode claim.table claim.entries.val exact.root.val
          else ∅) = P.pairs root := by
    obtain ⟨_, admitted, _, known⟩ := actual.protected_service noFamily unpublished noAdmission emptyPartial
    obtain ⟨claim, familyAt, rootAt, _, size, emitted, endAt⟩ := known exact seen
    obtain ⟨final, last, exactPairs, publication⟩ := exactness claim (admitted claim familyAt)
    have same : exact.root.val = final := by omega
    obtain ⟨width, readWidth, valid⟩ := publication exact.root
    obtain rfl := Result.ok_injective (emitted.symm.trans readWidth)
    refine ⟨claim, familyAt, ?_⟩
    rcases valid with one | ⟨zero, empty⟩
    · have positive : exact.index < exact.end := by rw [one] at endAt; scalar_tac
      rw [ite_eq_left positive, same, exactPairs]
    · have noSlot : ¬ exact.index < exact.end := by rw [zero] at endAt; scalar_tac
      rw [ite_eq_right noSlot, ← empty, same, exactPairs]
  have sound {after credits} (actual : Run started credits after) :
      observedPairs tape spell decode P.sorts.interp after ⊆ P.pairs root := by
    have retained := Set.union_subset (prefix_sound actual) (partial_sound actual)
    cases exposed : after.exact with
    | none => simpa [observedPairs, exposed] using retained
    | some exact =>
      obtain ⟨claim, stored, equal⟩ := proven actual exposed
      simp only [observedPairs, exposed, stored, equal]
      exact Set.union_subset retained Set.Subset.rfl
  have honest {after credits} (actual : Run started credits after)
      (complete : after.status = .ok .Complete) : observedPairs tape spell decode P.sorts.interp after = P.pairs root := by
    cases exposed : after.exact with
    | none =>
      obtain ⟨_, trace⟩ := protected_run actual
      rw [protected_status exposed] at complete
      have exactPairs := old.completeReport trace (Result.ok_injective complete)
      refine Set.Subset.antisymm (sound actual) ?_
      exact fun _ member => Or.inl (Or.inl (exactPairs.symm ▸ member))
    | some exact =>
      obtain ⟨claim, stored, equal⟩ := proven actual exposed
      apply Set.Subset.antisymm (sound actual)
      simp only [observedPairs, exposed, stored, equal]
      exact Set.subset_union_right
  have lift_trace {target credits} (ran : Gate.PublicRun started.protected credits target) :
      ∃ after spent, Run started spent after ∧
        publishedPairs spell target P.sorts.interp ⊆ observedPairs tape spell decode P.sorts.interp after ∧
        (target.status = .Complete → after.status = .ok .Complete) := by
    obtain ⟨total, after, trace, protectedAt, exactAt, _, _⟩ :=
      follow_protected noFamily unpublished noAdmission emptyPartial emptyProtected emptyLedger ran
    refine ⟨after, total, trace, ?_, ?_⟩
    · exact fun _ member => Or.inl (Or.inl (protectedAt.symm ▸ member))
    · intro done
      rw [protected_status exactAt, protectedAt, done]
  have complete (point) (member : point ∈ P.pairs root) :
      ∃ after spent, Run started spent after ∧ point ∈ observedPairs tape spell decode P.sorts.interp after := by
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

/-- The actual gate validates source and optimization claims before exposing
answers. Every successful public advance satisfies the source contract. -/
theorem checked_family_contract {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : SourceCertificate.RawProgram} {root : SourceCertificate.RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {base : gate.AdmittedSource}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup}
    {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    {started : query.Query}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw root before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok base))
    (created : query.Query.new base = .ok started) :
    ∃ spell decode,
      GroundCertificate.ScopeAt (Gate.inputTape input claims) (scopeOf started) spell decode
        (DirectReference.sourceProgram raw).sorts ∧
      GroundAutomaton.AutomatonAt (Gate.inputTape input claims) (scopeOf started).automaton spell
        (DirectReference.sourceProgram raw).sorts ∧
      SourceCertificate.SourceAt raw root (Gate.inputTape input claims) ∧
      (scopeOf started).input.root = (Gate.inputTape input claims).root ∧
      (Gate.inputTape input claims).bodies.val = (scopeOf started).input.bodies.val ∧
      ((scopeOf started).input.term_order.val.map UScalar.val).Perm
        (List.range (scopeOf started).input.terms.val.length) ∧
      ((scopeOf started).input.term_order.val.filterMap
        (fun id => (scopeOf started).input.terms.val[id.val]?)).Pairwise SourceIndex.Before ∧
      SourceIndex.GroundLayout (scopeOf started).input.terms.val (scopeOf started).input.term_ground.val
        claims.symbols.val.length ∧
      (∀ {credits after}, Run started credits after → ∃ slots, SlotLayout after slots) ∧
      (DirectReference.GateRoom base.protected →
        PublicContract (DirectReference.sourceProgram raw) (SourceCertificate.sourceRel root) Run
          (observedPairs (Gate.inputTape input claims) spell decode (DirectReference.sourceProgram raw).sorts.interp)
          (fun state => state.status = .ok .Complete) started) := by
  obtain ⟨spell, checked, contract⟩ :=
    DirectReference.checked_public_contract bytesAt structureRun pendingRun finished
  obtain ⟨formed, sourceRun⟩ := Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨permutation, sorted, decode, decodeInj, groundKeys, exactKeys⟩ :=
    Gate.start_ground_keys bytesAt checked.distinct sourceRun
  obtain ⟨_, _, _, retained, _, _, _, checkedFlags⟩ := Gate.start_source bytesAt sourceRun
  have terms : (Gate.inputTape input claims).terms.val = base.protected.reference.input.terms.val := by
    rw [← Runtime.Term.deref_list, checked.input.terms]
  let scope : ground.Scope := ⟨base.protected.reference.input, base.automaton⟩
  have tapeTerms : base.protected.reference.input.terms.deref = (Gate.inputTape input claims).terms :=
    Slice.ext _ _ (by simpa only [Runtime.Term.deref_list] using terms.symm)
  obtain ⟨sourceProgramAt, _, _⟩ := Gate.checked_structure_source structureRun
  obtain ⟨nm, unique, names, sourceSorts, _, count, installed⟩ :=
    Gate.startup_checked_sorts bytesAt pendingRun finished
  have guardIndex : GuardPrefix.IndexAt scope := by
    rcases installed with ⟨_, empty⟩ | ⟨owned, column, certificate, limits, _, _, _, prepared, _, _⟩
    · exact GuardPrefix.empty_index empty
    · exact GuardPrefix.prepared_index prepared
  have sortsAt : Runtime.Sorts.SortDecision.SortsAt nm pending.encoded.declarations.deref
      (DirectReference.sourceProgram raw).sorts := by
    change Runtime.Sorts.SortDecision.SortsAt nm pending.encoded.declarations.deref (SortEncode.typedSorts raw)
    rwa [sourceProgramAt] at sourceSorts
  have layout : SourceIndex.GroundLayout (Gate.inputTape input claims).terms.val
      scope.input.term_ground.val (Gate.inputTape input claims).symbols.val.length := by
    change SourceIndex.GroundLayout (Gate.inputTape input claims).terms.val
      scope.input.term_ground.val claims.symbols.val.length
    have symbolCount : claims.symbols.len.val = claims.symbols.val.length := rfl
    simpa only [scope, retained, terms, Runtime.Term.deref_list, symbolCount] using
      SourceIndex.check_ground_exact checkedFlags
  have modelAt : GroundAutomaton.AutomatonAt (Gate.inputTape input claims) scope.automaton spell
      (DirectReference.sourceProgram raw).sorts := by
    rcases installed with ⟨emptyDecl, emptyMachine⟩ | ⟨owned, column, certificate, limits,
      _, _, opened, stored, accepted, _⟩
    · have noSorts : (DirectReference.sourceProgram raw).sorts = [] := by
        simpa [Runtime.Sorts.SortDecision.SortsAt, Runtime.Term.deref_list, emptyDecl] using sortsAt.symm
      exact GroundAutomaton.empty_model emptyMachine noSorts
    · have declarationNames := SortEncode.encoded_names unique (Gate.pending_source pendingRun).2.1
      have bounded : pending.symbol_count.val = (Gate.inputTape input claims).symbols.val.length := by
        rw [count]
        rfl
      exact GroundAutomaton.prepared_model unique names checked.input.spells layout bounded tapeTerms sortsAt
        (by simpa only [Runtime.Term.deref_list] using declarationNames) opened accepted stored
  have groundAt : GroundCertificate.ScopeAt (Gate.inputTape input claims) scope spell decode
      (DirectReference.sourceProgram raw).sorts := by
    refine ⟨checked.input.instructions.symm, terms, checked.input.guards.symm,
      checked.input.spells, checked.distinct, decodeInj,
      by simpa only [scope, retained] using groundKeys,
      guardIndex, by simpa only [scope, retained] using exactKeys, ?_, ?_⟩
    · intro code marked
      apply checked.accepted.disequalityName code
      simpa only [scope, retained, Gate.inputTape] using marked
    · intro sortId argument label term answer spelled typed read σ
      obtain ⟨_, actual⟩ := modelAt
      exact actual.member spelled typed read σ
  obtain rfl := created_family created
  refine ⟨spell, decode, groundAt, modelAt, checked.accepted, checked.root, checked.bodies.symm,
    ?_, ?_, terms ▸ layout, ?_, fun room => compose_contract (Gate.inputTape input claims) _ _ spell decode formed _ rfl rfl rfl
    rfl checked.empty rfl (contract room) ?_ ?_⟩
  · simpa only [scopeOf, retained] using permutation
  · simpa only [scopeOf, retained] using sorted
  · intro _ _ trace
    exact trace.public_slots rfl rfl rfl rfl checked.empty rfl
  · intro snapshot verified
    change TableCertificate.unbound_pairs decode snapshot scope.input.root ⊆ _
    have rootAt : scope.input.root = (Gate.inputTape input claims).root := checked.root
    rw [rootAt]
    exact TableCertificate.lower_pairs checked.accepted groundAt checked.bodies.symm verified
  · intro claim approved
    exact FamilyCertificate.check_exact checked.accepted groundAt checked.bodies.symm checked.root approved

end RwLogVerified.FamilyGate
