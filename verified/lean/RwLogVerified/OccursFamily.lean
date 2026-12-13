import RwLogVerified.RelationalConverse

/-! ACASE04 on admitted source and actual mixed public traces. -/

namespace RwLogVerified.OccursFamily

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open SourceCertificate (RawTerm RawSpan RawExpr RawProgram rawPattern sourceSpan sourceRel)
open DirectReference (sourceProgram)
open RelationalConverse (CheckedService mixedPairs mixedComplete)
open RwLog.Optimized

/-- The left boundary repeats one variable in both positions. -/
def repeated (slot : Usize) : RawTerm :=
  .App (.App (.Sym "pair") (.Var slot)) (.Var slot)

/-- The right boundary repeats its own variable under the unary constructor. -/
def nested (slot : Usize) : RawTerm :=
  .App (.App (.Sym "pair") (.Var slot)) (.App (.Sym "f") (.Var slot))

def leftSpan (input : RawTerm) (slot : Usize) : RawSpan :=
  ⟨input, repeated slot, alloc.vec.Vec.new _⟩

def rightSpan (output : RawTerm) (slot : Usize) : RawSpan :=
  ⟨nested slot, output, alloc.vec.Vec.new _⟩

/-- Either orientation of the same two-span source composition. -/
def query (input output : RawTerm) (left right : Usize) (backward : Bool) : RawExpr :=
  let forward : RawExpr := .Seq (.Span (leftSpan input left)) (.Span (rightSpan output right))
  if backward then .Conv forward else forward

private theorem no_self_application {V : Type} (term : Term V) :
    term ≠ .app (.sym "f") term := by
  intro same
  have height := congrArg Term.height same
  simp only [Term.height, Nat.zero_le, max_eq_right] at height
  omega

/-- The two source variable environments are independent, even when their
numeric slots happen to have the same value. -/
theorem no_ground_match (left right : Usize) (σ τ : Nat → GTerm) :
    (rawPattern (repeated left)).bind σ ≠ (rawPattern (nested right)).bind τ := by
  intro same
  change Term.app (Term.app (.sym "pair") (σ left.val)) (σ left.val) =
    Term.app (Term.app (.sym "pair") (τ right.val)) (.app (.sym "f") (τ right.val)) at same
  obtain ⟨first, second⟩ := Term.app.inj same
  have firstValue := (Term.app.inj first).2
  exact no_self_application (τ right.val) (firstValue.symm.trans second)

private theorem compose_none_of_no_ground_match {left right : Span}
    (noMatch : ∀ σ τ : Nat → GTerm, left.r.bind σ ≠ right.l.bind τ) : left.compose right = none := by
  unfold Span.compose
  cases answered : solve [(Pat.left left.r, Pat.right right.l)] with
  | none => rfl
  | some matching =>
    have unified := (solve_some answered).1 (Pat.left left.r, Pat.right right.l) (by simp)
    let finish : Nat ⊕ Nat → GTerm := fun _ => .sym ""
    have grounded := congrArg (Term.bind finish) unified
    simp only [Term.bind_bind, left_bind, right_bind] at grounded
    exact (noMatch _ _ grounded).elim

/-- The pinned span operation rejects the composition in either direction. -/
theorem compose_rejects (input output : RawTerm) (left right : Usize) :
    (sourceSpan (leftSpan input left)).compose (sourceSpan (rightSpan output right)) = none ∧
    (sourceSpan (rightSpan output right)).swap.compose (sourceSpan (leftSpan input left)).swap = none := by
  constructor
  · exact compose_none_of_no_ground_match (no_ground_match left right)
  · apply compose_none_of_no_ground_match
    intro σ τ same
    exact no_ground_match left right τ σ same.symm

private theorem forward_empty (program : Program) (interpretation : Interp)
    (input output : RawTerm) (left right : Usize) :
    program.semAt interpretation (sourceRel (query input output left right false)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro point member
  change ∃ middle, (point.1, middle) ∈ (sourceSpan (leftSpan input left)).denAt interpretation ∧
    (middle, point.2) ∈ (sourceSpan (rightSpan output right)).denAt interpretation at member
  obtain ⟨_, ⟨σ, _, outgoing, _⟩, ⟨τ, incoming, _, _⟩⟩ := member
  exact no_ground_match left right σ τ (outgoing.symm.trans incoming)

/-- The source composition is empty in every interpretation. -/
theorem semAt_empty (program : Program) (interpretation : Interp)
    (input output : RawTerm) (left right : Usize) (backward : Bool) :
    program.semAt interpretation (sourceRel (query input output left right backward)) = ∅ := by
  cases backward with
  | false => exact forward_empty program interpretation input output left right
  | true =>
    change program.semAt interpretation (sourceRel (.Conv (query input output left right false))) = ∅
    rw [RelationalConverse.source_converse_at, forward_empty]
    rfl

/-- Round zero is already final and emits no spans. Its conclusion is the same
for both directions and does not depend on the program's definitions. -/
theorem round_zero (program : Program) (input output : RawTerm) (left right : Usize) (backward : Bool) :
    EpochNormalize.roundSpans program (sourceRel (query input output left right backward)) 0 = [] ∧
    EpochNormalize.roundFinal program (sourceRel (query input output left right backward)) 0 = true := by
  obtain ⟨forward, reverse⟩ := compose_rejects input output left right
  have empty : EpochNormalize.products program (sourceRel (query input output left right backward)) 0 = [] := by
    cases backward with
    | false => simp [EpochNormalize.products, EpochNormalize.unfoldN, query, sourceRel,
        EpochNormalize.norm, EpochNormalize.joinSeq, forward]
    | true => simp [EpochNormalize.products, EpochNormalize.unfoldN, query, sourceRel,
        EpochNormalize.norm, EpochNormalize.joinSeq, reverse]
  simp [EpochNormalize.roundSpans, EpochNormalize.roundFinal, empty]

theorem pinned_terminates (program : Program) (input output : RawTerm)
    (left right : Usize) (backward : Bool) :
    Epoch1.Reference.Terminates (Epoch1.ofProgram program)
      (Epoch1.ofRel (sourceRel (query input output left right backward))) := by
  apply (EpochTrace.terminates_iff_reference _ _).mpr
  exact EpochTrace.terminates_iff_finalRound.mpr ⟨0, (round_zero program input output left right backward).2⟩

structure EmptyCompletion (raw : RawProgram) (spell : Nat → Sym) (started : CombinedService.State) : Prop where
  empty : ∀ {after spent}, CombinedService.Run started spent after → mixedPairs raw spell after = ∅
  finite : ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after →
    required ≤ spent → mixedComplete after ∧ mixedPairs raw spell after = ∅

/-- Every actual successful mixed trace observes an empty relation. The pinned
final round gives a finite completion threshold in total charged service slots. -/
theorem mixed_occurs_family {raw : RawProgram} {input output : RawTerm} {left right : Usize}
    {backward : Bool} {spell : Nat → Sym} {started : CombinedService.State}
    (checked : CheckedService raw (query input output left right backward) spell started) :
    EmptyCompletion raw spell started := by
  have sourceEmpty : (sourceProgram raw).pairs (sourceRel (query input output left right backward)) = ∅ :=
    semAt_empty _ _ input output left right backward
  have emptyTrace {after spent} (actual : CombinedService.Run started spent after) :
      mixedPairs raw spell after = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    simpa only [sourceEmpty] using checked.sound actual.protected_run
  obtain ⟨required, completes⟩ := checked.preservesTermination
    (pinned_terminates (sourceProgram raw) input output left right backward)
  exact ⟨fun actual => emptyTrace actual, ⟨required, fun actual enough =>
    ⟨completes actual.protected_run enough, emptyTrace actual⟩⟩⟩

/-- The acceptance statement starts at checked raw source admission and the
actual extracted cursor constructor. -/
theorem checked_occurs_family {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {outerLeft outerRight : RawTerm} {left right : Usize} {backward : Bool}
    {input : machine.Input} {claims : gate.SourceClaims} {admitted : gate.AdmittedSource}
    {started : CombinedService.State} {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup}
    {work leftWork : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw (query outerLeft outerRight left right backward) before =
      .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), leftWork))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : rwlog_driver.Cursor.start CombinedService.protectedPort CombinedService.relationalPort
      ⟨admitted⟩ = .ok started)
    (room : DirectReference.GateRoom (CombinedService.protectedState started)) :
    ∃ spell, EmptyCompletion raw spell started := by
  obtain ⟨spell, _, checked⟩ :=
    RelationalConverse.checked_mixed_start bytesAt structureRun pendingRun finished initialized room
  exact ⟨spell, mixed_occurs_family checked⟩

end RwLogVerified.OccursFamily
