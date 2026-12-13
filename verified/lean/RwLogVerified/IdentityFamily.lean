import RwLogVerified.RelationalConverse
import RwLogVerified.DirectReference.Readout

/-! The checked public identity family and the zero query. -/

namespace RwLogVerified.IdentityFamily

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open SourceCertificate (RawExpr RawProgram RawSpan rawPattern sourceSpan)
open DirectReference (CheckedGate ConcreteRowAt GateRoom RowSpanAt sourceProgram sourceRel)
open RelationalConverse (CheckedService mixedComplete mixedPairs)
open Optimized.EpochNormalize (roundFinal roundSpans)

/-- The source span whose two endpoints are the same variable, guarded by the named sort. -/
def identitySpan (sort : Name) : RawSpan :=
  let endpoint : SourceCertificate.RawTerm := .Var 0#usize
  ⟨endpoint, endpoint, alloc.vec.Vec.from [.App (.Sym sort) endpoint]
    (by change 1 ≤ Usize.max; scalar_tac)⟩

def identity (sort : Name) : RawExpr := .Span (identitySpan sort)

/-- The diagonal on the members of one source sort. -/
def diagonal (sorts : Sorts) (sort : Name) : PRel :=
  {point | point.1 = point.2 ∧ sorts.Mem sort point.1}

theorem identity_denotation (sorts : Sorts) (sort : Name) :
    (sourceSpan (identitySpan sort)).denAt sorts.interp = diagonal sorts sort := by
  ext point
  obtain ⟨left, right⟩ := point
  simp only [identitySpan, sourceSpan, alloc.vec.Vec.from_val, rawPattern, List.map_cons,
    List.map_nil, Span.denAt, Set.mem_ofPred_eq, Term.bind_var, Term.bind_app, Term.bind_sym,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq, Sorts.interp, Sorts.Holds, diagonal]
  constructor
  · rintro ⟨valuation, sameLeft, sameRight, satisfies⟩
    exact ⟨sameLeft.trans sameRight.symm, sameLeft.symm ▸ satisfies⟩
  · rintro ⟨rfl, satisfies⟩
    exact ⟨fun _ => left, rfl, rfl, satisfies⟩

theorem identity_pairs (raw : RawProgram) (sort : Name) :
    (sourceProgram raw).pairs (sourceRel (identity sort)) = diagonal (sourceProgram raw).sorts sort :=
  identity_denotation _ _

theorem diagonal_infinite {sorts : Sorts} {sort : Name}
    (infinite : {term : GTerm | sorts.Mem sort term}.Infinite) : (diagonal sorts sort).Infinite := by
  apply Set.infinite_of_injOn_mapsTo (f := fun term : GTerm => (term, term)) _ _ infinite
  · intro first _ second _ equal
    exact congrArg Prod.fst equal
  · exact fun _ member => ⟨rfl, member⟩

private theorem identity_final (raw : RawProgram) (sort : Name) :
    roundFinal (sourceProgram raw) (sourceRel (identity sort)) 0 = true := rfl

private theorem zero_final (raw : RawProgram) :
    roundFinal (sourceProgram raw) (sourceRel .Zero) 0 = true := rfl

private theorem terminates_at_zero {P : Program} {q : Rel} (final : roundFinal P q 0 = true) :
    Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q) :=
  (Optimized.EpochTrace.terminates_iff_reference P q).mpr
    (Optimized.EpochTrace.terminates_iff_finalRound.mpr ⟨0, final⟩)

theorem identity_reference_terminates (raw : RawProgram) (sort : Name) :
    Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw))
      (Epoch1.ofRel (sourceRel (identity sort))) := terminates_at_zero (identity_final raw sort)

theorem zero_reference_terminates (raw : RawProgram) :
    Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw))
      (Epoch1.ofRel (sourceRel .Zero)) := terminates_at_zero (zero_final raw)

/-- A single threshold serves the whole sort diagonal on every successful public
mixed run. It is independent of the number of ground members of the sort. -/
theorem identity_symbolic {raw : RawProgram} {sort : Name} {spell : Nat → Sym}
    {started : CombinedService.State} (checked : CheckedService raw (identity sort) spell started) :
    ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after → required ≤ spent →
      mixedPairs raw spell after = diagonal (sourceProgram raw).sorts sort := by
  have derived : Derives (sourceProgram raw) (sourceRel (identity sort))
      (sourceSpan (identitySpan sort)) := .span _
  obtain ⟨required, covers⟩ := checked.derivations _ derived
  refine ⟨required, fun actual enough => Set.Subset.antisymm ?_ ?_⟩
  · rw [← identity_pairs]
    exact checked.sound actual.protected_run
  · rw [← identity_denotation]
    exact covers actual.protected_run enough

theorem identity_completion {raw : RawProgram} {sort : Name} {spell : Nat → Sym}
    {started : CombinedService.State} (checked : CheckedService raw (identity sort) spell started) :
    ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after → required ≤ spent →
      mixedComplete after ∧ mixedPairs raw spell after = diagonal (sourceProgram raw).sorts sort := by
  obtain ⟨required, terminates⟩ := checked.preservesTermination (identity_reference_terminates raw sort)
  refine ⟨required, fun actual enough => ?_⟩
  have complete := terminates actual.protected_run enough
  exact ⟨complete, (checked.completeReport actual.protected_run complete).trans (identity_pairs raw sort)⟩

theorem zero_pairs (raw : RawProgram) : (sourceProgram raw).pairs (sourceRel .Zero) = ∅ := rfl

theorem zero_observations {raw : RawProgram} {spell : Nat → Sym} {started after : CombinedService.State}
    {spent : Nat} (checked : CheckedService raw .Zero spell started)
    (actual : CombinedService.Run started spent after) : mixedPairs raw spell after = ∅ := by
  have sound := checked.sound actual.protected_run
  rw [zero_pairs] at sound
  exact Set.Subset.antisymm sound (Set.empty_subset _)

theorem zero_completion {raw : RawProgram} {spell : Nat → Sym} {started : CombinedService.State}
    (checked : CheckedService raw .Zero spell started) :
    ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after → required ≤ spent →
      mixedComplete after ∧ mixedPairs raw spell after = ∅ := by
  obtain ⟨required, terminates⟩ := checked.preservesTermination (zero_reference_terminates raw)
  exact ⟨required, fun actual enough =>
    ⟨terminates actual.protected_run enough, zero_observations checked actual⟩⟩

/-- Compare a public trace to the already verified native first-round plan.
The rows here are concrete arena rows rather than source expressions. -/
private theorem first_round_plan {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query} (checked : CheckedGate raw query tape spell started)
    (room : DirectReference.RoomAlong started.reference)
    (closed : roundFinal (sourceProgram raw) (sourceRel query) 0 = true) :
    ∃ target steps rows, Gate.ReferenceRun started.reference steps rows .Complete target ∧
      List.Forall₂ (ConcreteRowAt spell target) rows (roundSpans (sourceProgram raw) (sourceRel query) 0) := by
  obtain ⟨capacity, depthRoom⟩ := room (.pause _) checked.initial
  obtain ⟨target, steps, rows, status, planned, observed⟩ :=
    DirectReference.finish_protected_round checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena capacity depthRoom
  have ended := observed.exit
  rw [checked.depth, ite_eq_left closed] at ended
  exact ⟨target, steps, rows, ended.1 ▸ planned, by simpa only [checked.depth] using observed.emitted⟩

private theorem first_round_completed {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started after : gate.Query} {spent : Nat}
    (checked : CheckedGate raw query tape spell started)
    (room : DirectReference.RoomAlong started.reference)
    (closed : roundFinal (sourceProgram raw) (sourceRel query) 0 = true)
    (actual : Gate.BudgetRun started spent after) (complete : after.status = .Complete) :
    List.Forall₂ (ConcreteRowAt spell after.reference) after.published.val
      (roundSpans (sourceProgram raw) (sourceRel query) 0) := by
  obtain ⟨target, _, _, planned, decoded⟩ := first_round_plan checked room closed
  obtain ⟨_, traced, _, _⟩ := actual.to_public
  obtain ⟨_, _, publicRows, reached | pendingPrefix⟩ := traced.compare checked.pending planned (.inr rfl)
  · obtain ⟨_, rowsAt, _, referenceAt⟩ := reached
    simpa only [referenceAt, publicRows, checked.empty, List.nil_append, rowsAt] using decoded
  · have pending := pendingPrefix.2.1
    rw [complete] at pending
    contradiction

/-- There is a successful sequence of actual public gate calls to a final first
round under the capacity premises, with all its materialized rows. -/
theorem first_round_public {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query} (checked : CheckedGate raw query tape spell started)
    (room : GateRoom started) (closed : roundFinal (sourceProgram raw) (sourceRel query) 0 = true) :
    ∃ after spent, Gate.BudgetRun started spent after ∧ after.status = .Complete ∧
      List.Forall₂ (ConcreteRowAt spell after.reference) after.published.val
        (roundSpans (sourceProgram raw) (sourceRel query) 0) := by
  obtain ⟨_, _, _, planned, decoded⟩ := first_round_plan checked room.native closed
  obtain ⟨after, actual, referenceAt, complete, publishedAt⟩ :=
    planned.realize_public checked.pending (room.publication planned)
  obtain ⟨spent, traced, _⟩ := actual.to_budget
  exact ⟨after, spent, traced, complete, by
    simpa only [referenceAt, publishedAt, checked.empty, List.nil_append] using decoded⟩

/-- Completion of checked sorted identity stores one authorized arena row.
The actual public reader materializes its two columns and residual guard
window, with exact ground-pair membership in the whole sort diagonal. -/
theorem identity_readout {raw : RawProgram} {sort : Name} {tape : source.SourceTape} {spell : Nat → Sym}
    {started after : CombinedService.State} {spent : Nat}
    (checked : CheckedGate raw (identity sort) tape spell (CombinedService.protectedState started))
    (room : GateRoom (CombinedService.protectedState started))
    (actual : CombinedService.Run started spent after) (complete : mixedComplete after) :
    let state := CombinedService.protectedState after
    ∃ id, state.published.val = [id] ∧
      state.read_answer 0#usize ⦃ result => ∃ row dense output,
        result = some output ∧ output.columns.val = [(0#usize, row.left), (1#usize, row.right)] ∧
        output.constraints.val =
          DirectReference.window state.reference.guards.val row.first_guard.val row.end_guard.val ∧
        RowSpanAt state.reference.nodes.deref spell state.reference.guards.val row dense ∧
        dense.denAt (sourceProgram raw).sorts.interp = diagonal (sourceProgram raw).sorts sort ⦄ := by
  let state := CombinedService.protectedState after
  have decoded : List.Forall₂ (ConcreteRowAt spell state.reference) state.published.val
      [sourceSpan (identitySpan sort)] :=
    first_round_completed checked room.native (identity_final raw sort) actual.protected_run complete
  obtain ⟨id, published, rowAt⟩ : ∃ id, state.published.val = [id] ∧
      ConcreteRowAt spell state.reference id (sourceSpan (identitySpan sort)) := by
    generalize state.published.val = rows at decoded ⊢
    cases decoded with
    | cons first rest => cases rest; exact ⟨_, rfl, first⟩
  have authorized : state.published.val[(0#usize).val]? = some id := by simp [published]
  refine ⟨id, published, ?_⟩
  apply WP.spec_mono (DirectReference.read_answer_decoded authorized rowAt)
  rintro result ⟨row, dense, output, found, _, _, columns, guards, wellScoped, exactDen⟩
  exact ⟨row, dense, output, found, columns, guards, wellScoped,
    (exactDen _).trans (identity_denotation _ _)⟩

/-- The zero query publishes no row handles when the actual mixed path completes. -/
theorem zero_no_rows {raw : RawProgram} {tape : source.SourceTape} {spell : Nat → Sym}
    {started after : CombinedService.State} {spent : Nat}
    (checked : CheckedGate raw .Zero tape spell (CombinedService.protectedState started))
    (room : GateRoom (CombinedService.protectedState started))
    (actual : CombinedService.Run started spent after) (complete : mixedComplete after) :
    (CombinedService.protectedState after).published.val = [] := by
  have decoded : List.Forall₂ (ConcreteRowAt spell (CombinedService.protectedState after).reference)
      (CombinedService.protectedState after).published.val [] :=
    first_round_completed checked room.native (zero_final raw) actual.protected_run complete
  exact List.length_eq_zero_iff.mp decoded.length_eq

end RwLogVerified.IdentityFamily
