import RwLogVerified.RelationalConverse

/-! ACASE05 and ACASE07 on admitted source and actual mixed public traces. -/

namespace RwLogVerified.FiniteFamilies

open Aeneas Aeneas.Std Result rwlog_certificate RwLog RwLog.Optimized
open SourceCertificate (RawTerm RawSpan RawExpr RawProgram rawPattern sourceSpan sourceRel)
open DirectReference (sourceProgram)
open RelationalConverse (CheckedService mixedPairs mixedComplete)

private def unguarded (left right : RawTerm) : RawExpr :=
  .Span ⟨left, right, alloc.vec.Vec.new _⟩

private def fact (left right : Sym) : RawExpr := unguarded (.Sym left) (.Sym right)
private def varying (right : Sym) : RawExpr := unguarded (.Var 0#usize) (.Sym right)
private def choices : RawExpr := .Or (varying "0") (varying "1")
private def shared (dest : Sym) : RawExpr := .Seq choices (.And (fact "0" dest) (fact "1" dest))

/-- Choosing a different intermediate value per arm does admit solutions. -/
def splitQuery (dest : Sym) : RawExpr := .And (.Seq choices (fact "0" dest)) (.Seq choices (fact "1" dest))

private def zero : GTerm := .sym "0"
private def one : GTerm := .sym "1"
private theorem zero_ne_one : zero ≠ one := by decide

/-- The diagonal and its complement inside the Boolean square. -/
def diagonal : PRel := {(zero, zero)} ∪ {(one, one)}
def survivors : PRel := {(zero, one)} ∪ {(one, zero)}
def square : PRel := diagonal ∪ survivors

private def rawDiagonal : RawExpr := .Or (fact "0" "0") (fact "1" "1")
private def rawSurvivors : RawExpr := .Or (fact "0" "1") (fact "1" "0")
private def rawBits (allPairs : Bool) : RawExpr := if allPairs then .Or rawDiagonal rawSurvivors else rawDiagonal

private def unequalGuard : RawTerm := .App (.App (.Sym neSym) (.Var 0#usize)) (.Var 1#usize)
private def unequalSpan : RawSpan :=
  ⟨.Var 0#usize, .Var 1#usize, alloc.vec.Vec.from [unequalGuard] (by
    change 1 ≤ Usize.max
    scalar_tac)⟩

inductive Case where
  | sharedWitness (dest : Sym)
  | disequality (allPairs : Bool)

private def Case.forward : Case → RawExpr
  | .sharedWitness dest => shared dest
  | .disequality allPairs => .And (rawBits allPairs) (.Span unequalSpan)

def Case.query (fixture : Case) (backward : Bool) : RawExpr :=
  if backward then .Conv fixture.forward else fixture.forward

def Case.answers : Case → PRel
  | .sharedWitness _ => ∅
  | .disequality allPairs => if allPairs then survivors else ∅

private theorem fact_den (M : Interp) (ρ : Name → PRel) (left right : Sym) :
    denoteAt M ρ (sourceRel (fact left right)) = {(.sym left, .sym right)} := by
  ext point
  constructor
  · rintro ⟨_, observedLeft, observedRight, _⟩
    exact Set.mem_singleton_iff.mpr (Prod.ext observedLeft observedRight)
  · intro member
    obtain rfl := Set.mem_singleton_iff.mp member
    exact ⟨fun _ => .sym "", rfl, rfl, fun _ absent => by cases absent⟩

private theorem varying_den (M : Interp) (ρ : Name → PRel) (right : Sym) :
    denoteAt M ρ (sourceRel (varying right)) = {p | p.2 = .sym right} := by
  ext point
  constructor
  · rintro ⟨_, _, observedRight, _⟩
    exact observedRight
  · exact fun member => ⟨fun _ => point.1, rfl, member, fun _ absent => by cases absent⟩

private theorem choices_den (M : Interp) (ρ : Name → PRel) :
    denoteAt M ρ (sourceRel choices) = {p | p.2 = zero ∨ p.2 = one} := by
  change denoteAt M ρ (sourceRel (varying "0")) ∪ denoteAt M ρ (sourceRel (varying "1")) = _
  rw [varying_den, varying_den]
  rfl

/-- The same intermediate point would have to be both Boolean atoms. -/
theorem shared_witness_empty (P : Program) (M : Interp) (dest : Sym) :
    P.semAt M (sourceRel (shared dest)) = ∅ := by
  let ρ := P.meaningAt M
  change (denoteAt M ρ (sourceRel choices)).comp
    (denoteAt M ρ (sourceRel (fact "0" dest)) ∩ denoteAt M ρ (sourceRel (fact "1" dest))) = ∅
  rw [fact_den, fact_den]
  apply Set.eq_empty_of_forall_notMem
  rintro point ⟨middle, _, ha, hb⟩
  have first : middle = zero := (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).1
  have second : middle = one := (Prod.mk.inj (Set.mem_singleton_iff.mp hb)).1
  exact zero_ne_one (first.symm.trans second)

private theorem chosen_arm (M : Interp) (ρ : Name → PRel) (bit dest : Sym)
    (included : (.sym bit : GTerm) = zero ∨ (.sym bit : GTerm) = one) :
    (denoteAt M ρ (sourceRel choices)).comp (denoteAt M ρ (sourceRel (fact bit dest))) =
      {p | p.2 = .sym dest} := by
  rw [choices_den, fact_den]
  ext point
  constructor
  · rintro ⟨middle, _, atFact⟩
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp atFact)).2
  · intro final
    exact ⟨.sym bit, included, Set.mem_singleton_iff.mpr (Prod.ext rfl final)⟩

theorem split_witnesses (P : Program) (M : Interp) (dest : Sym) :
    P.semAt M (sourceRel (splitQuery dest)) = {p | p.2 = .sym dest} := by
  let ρ := P.meaningAt M
  change ((denoteAt M ρ (sourceRel choices)).comp (denoteAt M ρ (sourceRel (fact "0" dest)))) ∩
    ((denoteAt M ρ (sourceRel choices)).comp (denoteAt M ρ (sourceRel (fact "1" dest)))) = _
  rw [chosen_arm M ρ "0" dest (.inl rfl), chosen_arm M ρ "1" dest (.inr rfl), Set.inter_self]

/-- The unfiltered diagonal and square have identical endpoint projections
and different relations. -/
theorem equal_projections : Prod.fst '' diagonal = Prod.fst '' square ∧
    Prod.snd '' diagonal = Prod.snd '' square ∧ diagonal ≠ square := by
  refine ⟨?_, ?_, ?_⟩
  · simp [square, diagonal, survivors, Set.union_comm]
  · simp [square, diagonal, survivors, Set.union_comm]
  · intro equal
    have cross : (zero, one) ∈ square := .inr (.inl rfl)
    have same : (zero, one) ∈ diagonal := equal.symm ▸ cross
    rcases same with first | second
    · exact zero_ne_one ((Prod.mk.inj first).2.symm)
    · exact zero_ne_one ((Prod.mk.inj second).1)

private theorem bits_den (M : Interp) (ρ : Name → PRel) (allPairs : Bool) :
    denoteAt M ρ (sourceRel (rawBits allPairs)) = if allPairs then square else diagonal := by
  cases allPairs with
  | false =>
    change denoteAt M ρ (sourceRel (fact "0" "0")) ∪ denoteAt M ρ (sourceRel (fact "1" "1")) = diagonal
    rw [fact_den, fact_den]
    rfl
  | true =>
    change (denoteAt M ρ (sourceRel (fact "0" "0")) ∪ denoteAt M ρ (sourceRel (fact "1" "1"))) ∪
      (denoteAt M ρ (sourceRel (fact "0" "1")) ∪ denoteAt M ρ (sourceRel (fact "1" "0"))) = square
    rw [fact_den, fact_den, fact_den, fact_den]
    rfl

private theorem unequal_den (sorts : Sorts) :
    (sourceSpan unequalSpan).denAt sorts.interp = {p | p.1 ≠ p.2} := by
  have store : (sourceSpan unequalSpan).c = [rawPattern unequalGuard] := rfl
  ext point
  constructor
  · rintro ⟨σ, observedLeft, observedRight, checked⟩
    have present := checked (rawPattern unequalGuard) (by rw [store]; simp)
    have different : σ 0 ≠ σ 1 := present.2
    exact fun same => different (observedLeft.symm.trans (same.trans observedRight))
  · intro different
    let σ : Nat → GTerm := fun slot => if slot = 0 then point.1 else point.2
    have leftAt : σ 0 = point.1 := rfl
    have rightAt : σ 1 = point.2 := rfl
    refine ⟨σ, leftAt.symm, rightAt.symm, ?_⟩
    intro guard present
    rw [store] at present
    obtain rfl := List.mem_singleton.mp present
    change neSym = neSym ∧ σ 0 ≠ σ 1
    exact ⟨rfl, fun same => different (leftAt.symm.trans (same.trans rightAt))⟩

private theorem diagonal_rejected : diagonal ∩ {p : GTerm × GTerm | p.1 ≠ p.2} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro point ⟨diagonalAt, different⟩
  rcases diagonalAt with first | second
  · obtain rfl : point = (zero, zero) := first
    exact different rfl
  · obtain rfl : point = (one, one) := second
    exact different rfl

private theorem square_restricted : square ∩ {p : GTerm × GTerm | p.1 ≠ p.2} = survivors := by
  ext point
  constructor
  · rintro ⟨atSquare, neq⟩
    change point ∈ diagonal ∨ point ∈ survivors at atSquare
    rcases atSquare with same | cross
    · have impossible : point ∈ diagonal ∩ {p : GTerm × GTerm | p.1 ≠ p.2} := ⟨same, neq⟩
      rw [diagonal_rejected] at impossible
      exact impossible.elim
    · exact cross
  · intro cross
    refine ⟨Or.inr cross, ?_⟩
    rcases cross with first | second
    · obtain rfl : point = (zero, one) := first
      exact zero_ne_one
    · obtain rfl : point = (one, zero) := second
      exact zero_ne_one.symm

/-- The diagonal loses both rows and the square keeps exactly the two swapped
Boolean pairs under the checked source disequality interpretation. -/
theorem disequality_survivors (P : Program) (allPairs : Bool) :
    P.pairs (sourceRel ((Case.disequality allPairs).forward)) = (Case.disequality allPairs).answers := by
  change denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) (sourceRel (rawBits allPairs)) ∩
    (sourceSpan unequalSpan).denAt P.sorts.interp = _
  rw [bits_den, unequal_den]
  cases allPairs
  · exact diagonal_rejected
  · exact square_restricted

private theorem answers_converse (fixture : Case) : fixture.answers.inv = fixture.answers := by
  cases fixture with
  | sharedWitness => rfl
  | disequality allPairs =>
    cases allPairs
    · rfl
    · ext ⟨left, right⟩
      simp [Case.answers, survivors, PRel.inv, Prod.mk.injEq, and_comm, or_comm]

theorem source_exact (P : Program) (fixture : Case) (backward : Bool) :
    P.pairs (sourceRel (fixture.query backward)) = fixture.answers := by
  have base : P.pairs (sourceRel fixture.forward) = fixture.answers := by
    cases fixture with
    | sharedWitness dest => exact shared_witness_empty P P.sorts.interp dest
    | disequality allPairs => exact disequality_survivors P allPairs
  cases backward with
  | false => exact base
  | true =>
    change (P.pairs (sourceRel fixture.forward)).inv = fixture.answers
    rw [base, answers_converse]

private theorem meet_closed {p q r : List Rel} (joined : EpochNormalize.mkAnd p q = some r)
    (left : (EpochNormalize.toRel p).calls = []) (right : (EpochNormalize.toRel q).calls = []) :
    (EpochNormalize.toRel r).calls = [] := by
  unfold EpochNormalize.mkAnd at joined
  split at joined
  · obtain ⟨span, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    rfl
  · obtain rfl := Option.some.inj joined
    change (EpochNormalize.toRel p).calls ++ (EpochNormalize.toRel q).calls = []
    rw [left, right]
    rfl

private theorem norm_callfree (expr : Rel) (backward : Bool) (p : List Rel)
    (member : p ∈ EpochNormalize.norm backward expr) (closed : expr.calls = []) :
    (EpochNormalize.toRel p).calls = [] := by
  induction expr generalizing backward p with
  | zero => simp [EpochNormalize.norm] at member
  | span span =>
    obtain rfl := List.mem_singleton.mp member
    rfl
  | or a b left right =>
    obtain ⟨ca, cb⟩ := List.append_eq_nil_iff.mp closed
    rcases List.mem_append.mp member with inA | inB
    · exact left _ _ inA ca
    · exact right _ _ inB cb
  | and a b left right =>
    obtain ⟨ca, cb⟩ := List.append_eq_nil_iff.mp closed
    simp only [EpochNormalize.norm, List.mem_flatMap, List.mem_filterMap] at member
    obtain ⟨l, li, r, ri, joined⟩ := member
    exact meet_closed joined (left _ _ li ca) (right _ _ ri cb)
  | seq a b left right =>
    obtain ⟨ca, cb⟩ := List.append_eq_nil_iff.mp closed
    cases backward <;> simp only [EpochNormalize.norm, List.mem_flatMap, List.mem_filterMap] at member
    · obtain ⟨l, li, r, ri, joined⟩ := member
      rw [EpochNormalize.joinSeq_preserves_calls joined, left _ _ li ca, right _ _ ri cb]
      rfl
    · obtain ⟨r, ri, l, li, joined⟩ := member
      rw [EpochNormalize.joinSeq_preserves_calls joined, right _ _ ri cb, left _ _ li ca]
      rfl
  | conv inner ih => exact ih _ _ member closed
  | call label => simp [RelOf.calls] at closed

private theorem source_callfree (fixture : Case) (backward : Bool) :
    (sourceRel (fixture.query backward)).calls = [] := by
  have forward : (sourceRel fixture.forward).calls = [] := by
    cases fixture with
    | sharedWitness =>
      rfl
    | disequality allPairs =>
      cases allPairs <;> rfl
  cases backward
  · exact forward
  · exact forward

theorem round_zero_final (P : Program) (fixture : Case) (backward : Bool) :
    EpochNormalize.roundFinal P (sourceRel (fixture.query backward)) 0 = true := by
  apply EpochNormalize.roundFinal_iff.mpr
  intro p member
  exact norm_callfree _ false p (by simpa [EpochNormalize.products, EpochNormalize.unfoldN] using member)
    (source_callfree fixture backward)

theorem pinned_terminates (P : Program) (fixture : Case) (backward : Bool) :
    Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel (sourceRel (fixture.query backward))) := by
  apply (EpochTrace.terminates_iff_reference _ _).mpr
  exact EpochTrace.terminates_iff_finalRound.mpr ⟨0, round_zero_final P fixture backward⟩

structure Observations (raw : RawProgram) (spell : Nat → Sym) (started : CombinedService.State)
    (answers : PRel) : Prop where
  sound : ∀ {after spent}, CombinedService.Run started spent after → mixedPairs raw spell after ⊆ answers
  complete : ∀ {after spent}, CombinedService.Run started spent after → mixedComplete after →
    mixedPairs raw spell after = answers
  finite : ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after →
    required ≤ spent → mixedComplete after ∧ mixedPairs raw spell after = answers

/-- Every successful mixed trace is sound, and every completed or sufficiently
charged trace has the exact relation for its selected finite source fixture. -/
theorem mixed_finite_families {raw : RawProgram} {fixture : Case} {backward : Bool}
    {spell : Nat → Sym} {started : CombinedService.State}
    (checked : CheckedService raw (fixture.query backward) spell started) :
    Observations raw spell started fixture.answers := by
  have expected := source_exact (sourceProgram raw) fixture backward
  have completed {after spent} (actual : CombinedService.Run started spent after)
      (terminal : mixedComplete after) : mixedPairs raw spell after = fixture.answers :=
    (checked.completeReport actual.protected_run terminal).trans expected
  obtain ⟨required, completes⟩ := checked.preservesTermination (pinned_terminates (sourceProgram raw) fixture backward)
  refine ⟨?_, fun actual terminal => completed actual terminal, ⟨required, ?_⟩⟩
  · intro after spent actual
    simpa only [expected] using checked.sound actual.protected_run
  · intro after spent actual enough
    have terminal := completes actual.protected_run enough
    exact ⟨terminal, completed actual terminal⟩

/-- The ACASE05 and ACASE07 observations from checked raw admission and the
actual extracted mixed driver. -/
theorem checked_finite_families {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {fixture : Case} {backward : Bool} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {started : CombinedService.State} {structureAt : gate.CheckedStructure}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw (fixture.query backward) before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : rwlog_driver.Cursor.start CombinedService.protectedPort CombinedService.relationalPort
      ⟨admitted⟩ = .ok started)
    (room : DirectReference.GateRoom (CombinedService.protectedState started)) :
    ∃ spell, Observations raw spell started fixture.answers := by
  obtain ⟨spell, _, checked⟩ :=
    RelationalConverse.checked_mixed_start bytesAt structureRun pendingRun finished initialized room
  exact ⟨spell, mixed_finite_families checked⟩

end RwLogVerified.FiniteFamilies
