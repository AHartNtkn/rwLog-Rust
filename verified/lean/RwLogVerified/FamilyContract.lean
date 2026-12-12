import RwLogVerified.FamilyGate

/-! End-to-end semantics of the public protected and compiled family observations. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference (PublicContract publishedPairs)
open RwLog.Optimized

def observedPairs (spell : Nat → Sym) (M : Interp) (state : query.Query) : PRel :=
  publishedPairs spell state.protected M ∪
    match state.exact, state.family with
    | some exact, some claim =>
      if exact.index < exact.end then FamilyCertificate.pairs spell claim.table claim.entries.val exact.root.val
      else ∅
    | _, _ => ∅

private theorem compose_contract (P : Program) (root : Rel) (spell : Nat → Sym)
    (formed : P.WellFormed root) (started : query.Query)
    (unpublished : started.exact = none)
    (pending : started.protected.status = .Pending) (empty : started.protected.published.val = [])
    (old : PublicContract P root Gate.PublicRun (fun state => publishedPairs spell state P.sorts.interp)
      (fun state => state.status = .Complete) started.protected)
    (exactness : ∀ claim, started.family = some claim →
      ∃ final, final + 1 = claim.entries.val.length ∧
        FamilyCertificate.pairs spell claim.table claim.entries.val final = P.pairs root) :
    PublicContract P root Run (observedPairs spell P.sorts.interp)
      (fun state => state.status = .ok .Complete) started := by
  have protected_run {after credits} (actual : Run started credits after) :
      ∃ used, Gate.PublicRun started.protected used after.protected := by
    obtain ⟨_, ⟨used, trace, _⟩, _⟩ := actual.protected_service
    exact ⟨used, trace⟩
  have prefix_sound {after credits} (actual : Run started credits after) :
      publishedPairs spell after.protected P.sorts.interp ⊆ P.pairs root := by
    obtain ⟨_, trace⟩ := protected_run actual
    exact old.sound trace
  have proven {after credits exact} (actual : Run started credits after) (seen : after.exact = some exact) :
      ∃ claim, after.family = some claim ∧
        (if exact.index < exact.end then FamilyCertificate.pairs spell claim.table claim.entries.val exact.root.val
          else ∅) = P.pairs root := by
    obtain ⟨kept, _, known⟩ := actual.protected_service
    obtain ⟨claim, familyAt, rootAt, _, size, emitted, endAt⟩ := known exact seen unpublished
    obtain ⟨final, last, exactPairs⟩ := exactness claim (kept ▸ familyAt)
    have same : exact.root.val = final := by omega
    obtain ⟨width, readWidth, valid⟩ := FamilyCertificate.publication_size spell claim exact.root
    obtain rfl := Result.ok_injective (emitted.symm.trans readWidth)
    refine ⟨claim, familyAt, ?_⟩
    rcases valid with one | ⟨zero, empty⟩
    · have positive : exact.index < exact.end := by rw [one] at endAt; scalar_tac
      rw [ite_eq_left positive, same, exactPairs]
    · have noSlot : ¬ exact.index < exact.end := by rw [zero] at endAt; scalar_tac
      rw [ite_eq_right noSlot, ← empty, same, exactPairs]
  have sound {after credits} (actual : Run started credits after) :
      observedPairs spell P.sorts.interp after ⊆ P.pairs root := by
    cases exposed : after.exact with
    | none => simpa [observedPairs, exposed] using prefix_sound actual
    | some exact =>
      obtain ⟨claim, stored, equal⟩ := proven actual exposed
      simp only [observedPairs, exposed, stored, equal]
      exact Set.union_subset (prefix_sound actual) Set.Subset.rfl
  have honest {after credits} (actual : Run started credits after)
      (complete : after.status = .ok .Complete) : observedPairs spell P.sorts.interp after = P.pairs root := by
    cases exposed : after.exact with
    | none =>
      obtain ⟨_, trace⟩ := protected_run actual
      rw [protected_status exposed] at complete
      simpa [observedPairs, exposed] using old.completeReport trace (Result.ok_injective complete)
    | some exact =>
      obtain ⟨claim, stored, equal⟩ := proven actual exposed
      apply Set.Subset.antisymm (sound actual)
      simp only [observedPairs, exposed, stored, equal]
      exact Set.subset_union_right
  have lift_trace {target credits} (ran : Gate.PublicRun started.protected credits target) :
      ∃ after spent, Run started spent after ∧
        publishedPairs spell target P.sorts.interp ⊆ observedPairs spell P.sorts.interp after ∧
        (target.status = .Complete → after.status = .ok .Complete) := by
    cases available : started.family with
    | none =>
      exact ⟨⟨target, none, none⟩, credits, follow_protected available unpublished ran,
        by simp [observedPairs], fun done => by simp [query.Query.status, core.option.Option.is_some,
          gate.Query.impl.status, done]⟩
    | some claim =>
      obtain ⟨final, last, _⟩ := exactness claim available
      obtain ⟨after, exact, ranFamily, published, _⟩ := publish_startup available unpublished pending empty last
      have done := settled_status published
      exact ⟨after, 1, ranFamily, by rw [honest ranFamily done]; exact old.sound ran, fun _ => done⟩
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

/-- The actual gate validates source and optimization claims before exposing
answers. Every successful public advance satisfies the source contract. -/
theorem checked_family_contract {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : SourceCertificate.RawProgram} {root : SourceCertificate.RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {base : gate.AdmittedSource}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup}
    {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.Certificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    {offer : Option family.FamilyClaim} {started : query.Query}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw root before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok base))
    (created : query.Query.new base offer = .ok started) :
    ∃ spell, (DirectReference.GateRoom base.protected →
      PublicContract (DirectReference.sourceProgram raw) (SourceCertificate.sourceRel root) Run
        (observedPairs spell (DirectReference.sourceProgram raw).sorts.interp)
        (fun state => state.status = .ok .Complete) started) := by
  obtain ⟨spell, checked, contract⟩ :=
    DirectReference.checked_public_contract bytesAt structureRun pendingRun finished
  obtain ⟨formed, sourceRun⟩ := Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨atBase, unpublished, admitted⟩ := created_family created
  refine ⟨spell, fun room => compose_contract _ _ spell formed started unpublished (atBase ▸ checked.pending)
    (atBase ▸ checked.empty) (atBase ▸ contract room) ?_⟩
  intro claim offered
  have approved := (admitted claim offered).2
  have terms : (Gate.inputTape input claims).terms.val = base.protected.reference.input.terms.val := by
    rw [← Runtime.Term.deref_list, checked.input.terms]
  let scope : ground.Scope := ⟨base.protected.reference.input, base.declarations.deref⟩
  have sortsAt : scope.sorts.val.map
      (SortEncode.sourceDeclaration (GroundCertificate.decodeName spell)) =
        (DirectReference.sourceProgram raw).sorts := by
    change base.declarations.deref.val.map _ = SortEncode.typedSorts raw
    rw [Runtime.Term.deref_list]
    refine SortEncode.owned_meaning ?_ (Gate.start_sorts bytesAt sourceRun)
    intro i label found
    have below := (List.getElem?_eq_some_iff.mp found).choose
    let id : Usize := .ofNatCore i (by have bound := claims.symbols.len.hmax; scalar_tac)
    exact checked.input.spells id label found
  have groundAt : GroundCertificate.ScopeAt (Gate.inputTape input claims) scope spell
      (DirectReference.sourceProgram raw).sorts :=
    ⟨checked.input.instructions.symm, terms, checked.input.guards.symm, checked.input.spells, checked.distinct, sortsAt⟩
  obtain ⟨final, last, exactPairs⟩ := FamilyCertificate.check_exact checked.accepted
    groundAt checked.bodies.symm checked.root approved
  exact ⟨final, last, exactPairs⟩

end RwLogVerified.FamilyGate
