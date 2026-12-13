import RwLogVerified.RelationalConverse

/-! Injective variable transport acts separately on the two matched operands. -/
namespace RwLogVerified.ScopeFamily

open RwLog
open SourceCertificate (RawExpr RawProgram sourceRel sourceSpan)
open DirectReference (sourceProgram)
open RelationalConverse (CheckedService mixedPairs mixedComplete)

def renameSpan (f : Nat → Nat) (span : Span) : Span :=
  ⟨span.l.rename f, span.r.rename f, span.c.map (Term.rename f)⟩

private theorem bind_renamed (f : Nat → Nat) (values : Nat → GTerm) (term : Pat) :
    (term.rename f).bind values = term.bind (values ∘ f) := by
  simp [Term.rename, Function.comp_def]

/-- One valuation transports both endpoints and every guard in the span. -/
theorem span_denote {f : Nat → Nat} (injective : Function.Injective f) (M : Interp)
    (span : Span) : (renameSpan f span).denAt M = span.denAt M := by
  ext point
  change (∃ values : Nat → GTerm,
      point.1 = (span.l.rename f).bind values ∧ point.2 = (span.r.rename f).bind values ∧
        ∀ guard ∈ span.c.map (Term.rename f), guard.bind values ∈ M) ↔
    ∃ values : Nat → GTerm, point.1 = span.l.bind values ∧ point.2 = span.r.bind values ∧
      ∀ guard ∈ span.c, guard.bind values ∈ M
  constructor
  · rintro ⟨values, left, right, guards⟩
    rw [bind_renamed] at left right
    refine ⟨values ∘ f, left, right, fun guard used => ?_⟩
    rw [← bind_renamed]
    exact guards (guard.rename f) (List.mem_map.mpr ⟨guard, used, rfl⟩)
  · rintro ⟨values, left, right, guards⟩
    let transported := values ∘ Function.invFun f
    have recovered : transported ∘ f = values :=
      funext fun i => congrArg values (Function.leftInverse_invFun injective i)
    refine ⟨transported, ?_, ?_, ?_⟩
    · rwa [bind_renamed, recovered]
    · rwa [bind_renamed, recovered]
    · intro guard used
      obtain ⟨original, atSource, rfl⟩ := List.mem_map.mp used
      rw [bind_renamed, recovered]
      exact guards original atSource

/-- Raw syntax retains its operators and call names. Only variable labels in
each span are transported, using the same map for the endpoints and guards. -/
inductive ExprRenamed (f : Nat → Nat) : RawExpr → RawExpr → Prop
  | zero : ExprRenamed f .Zero .Zero
  | span {before after} (renamed : sourceSpan after = renameSpan f (sourceSpan before)) :
      ExprRenamed f (.Span before) (.Span after)
  | call (spelling : Name) : ExprRenamed f (.Call spelling) (.Call spelling)
  | conv {before after} (renamed : ExprRenamed f before after) :
      ExprRenamed f (.Conv before) (.Conv after)
  | or {a a' b b'} (left : ExprRenamed f a a') (right : ExprRenamed f b b') :
      ExprRenamed f (.Or a b) (.Or a' b')
  | and {a a' b b'} (left : ExprRenamed f a a') (right : ExprRenamed f b b') :
      ExprRenamed f (.And a b) (.And a' b')
  | seq {a a' b b'} (left : ExprRenamed f a a') (right : ExprRenamed f b b') :
      ExprRenamed f (.Seq a b) (.Seq a' b')

theorem ExprRenamed.unchanged (query : RawExpr) : ExprRenamed id query query := by
  induction query with
  | Zero => exact .zero
  | Span span =>
    apply ExprRenamed.span
    have preserve : Term.rename (id : Nat → Nat) = (id : Pat → Pat) :=
      funext Term.bind_var_id
    cases sourceSpan span
    simp [renameSpan, preserve]
  | Call spelling => exact .call spelling
  | Conv _ inner => exact .conv inner
  | Or _ _ left right => exact .or left right
  | And _ _ left right => exact .and left right
  | Seq _ _ left right => exact .seq left right

theorem ExprRenamed.denote {f : Nat → Nat} {before after : RawExpr}
    (renamed : ExprRenamed f before after) (injective : Function.Injective f)
    (M : Interp) (calls : Name → PRel) :
    denoteAt M calls (sourceRel after) = denoteAt M calls (sourceRel before) := by
  induction renamed with
  | zero => rfl
  | span equal =>
    simp only [sourceRel, denoteAt, equal]
    exact span_denote injective M _
  | call => rfl
  | conv _ inner => simp only [sourceRel, denoteAt, inner]
  | or _ _ left right => simp only [sourceRel, denoteAt, left, right]
  | and _ _ left right => simp only [sourceRel, denoteAt, left, right]
  | seq _ _ left right => simp only [sourceRel, denoteAt, left, right]

inductive Match where
  | sequence
  | meet

def Match.query : Match → RawExpr → RawExpr → RawExpr
  | .sequence => .Seq
  | .meet => .And

/-- The two operands may have different transport maps. Each map is injective
on its own scope, with no condition on overlap of their ranges. -/
theorem match_pairs (program : Program) (kind : Match)
    {f g : Nat → Nat} {left left' right right' : RawExpr}
    (renameLeft : ExprRenamed f left left') (leftInjective : Function.Injective f)
    (renameRight : ExprRenamed g right right') (rightInjective : Function.Injective g) :
    program.pairs (sourceRel (kind.query left' right')) =
      program.pairs (sourceRel (kind.query left right)) := by
  have l := renameLeft.denote leftInjective program.sorts.interp
    (program.meaningAt program.sorts.interp)
  have r := renameRight.denote rightInjective program.sorts.interp
    (program.meaningAt program.sorts.interp)
  cases kind <;> simp only [Match.query, ProgramOf.pairs, ProgramOf.semAt, sourceRel, denoteAt, l, r]

/-- Two copies of the same guarded span may use unrelated valuations. Matching
relates only the endpoints required by sequence or meet. -/
theorem independent_instances (program : Program) (template first second : SourceCertificate.RawSpan)
    {f g : Nat → Nat} (firstAt : sourceSpan first = renameSpan f (sourceSpan template))
    (firstInjective : Function.Injective f)
    (secondAt : sourceSpan second = renameSpan g (sourceSpan template))
    (secondInjective : Function.Injective g)
    (σ τ : Nat → GTerm)
    (firstGuards : ∀ guard ∈ (sourceSpan template).c, guard.bind σ ∈ program.sorts.interp)
    (secondGuards : ∀ guard ∈ (sourceSpan template).c, guard.bind τ ∈ program.sorts.interp) :
    let span := sourceSpan template
    let point := (span.l.bind σ, span.r.bind τ)
    (span.r.bind σ = span.l.bind τ →
      point ∈ program.pairs (sourceRel (.Seq (.Span first) (.Span second)))) ∧
    (span.l.bind σ = span.l.bind τ → span.r.bind σ = span.r.bind τ →
      point ∈ program.pairs (sourceRel (.And (.Span first) (.Span second)))) := by
  let span := sourceSpan template
  have firstInstance :
      (span.l.bind σ, span.r.bind σ) ∈ (sourceSpan first).denAt program.sorts.interp := by
    rw [firstAt, span_denote firstInjective]
    exact ⟨σ, rfl, rfl, firstGuards⟩
  have secondInstance :
      (span.l.bind τ, span.r.bind τ) ∈ (sourceSpan second).denAt program.sorts.interp := by
    rw [secondAt, span_denote secondInjective]
    exact ⟨τ, rfl, rfl, secondGuards⟩
  constructor
  · intro matched
    change (span.l.bind σ, span.r.bind τ) ∈
      ((sourceSpan first).denAt program.sorts.interp).comp ((sourceSpan second).denAt program.sorts.interp)
    exact ⟨span.r.bind σ, firstInstance, matched.symm ▸ secondInstance⟩
  · intro left right
    change (span.l.bind σ, span.r.bind τ) ∈
      (sourceSpan first).denAt program.sorts.interp ∩ (sourceSpan second).denAt program.sorts.interp
    exact ⟨right ▸ firstInstance, left.symm ▸ secondInstance⟩

/-- A checked run matches two separately valued copies of the same template
using only the endpoint equalities of the chosen operation. -/
theorem mixed_independent_instances {raw : RawProgram} (kind : Match)
    (template first second : SourceCertificate.RawSpan) {f g : Nat → Nat}
    (firstAt : sourceSpan first = renameSpan f (sourceSpan template))
    (firstInjective : Function.Injective f)
    (secondAt : sourceSpan second = renameSpan g (sourceSpan template))
    (secondInjective : Function.Injective g) (σ τ : Nat → GTerm)
    (firstGuards : ∀ guard ∈ (sourceSpan template).c, guard.bind σ ∈ (sourceProgram raw).sorts.interp)
    (secondGuards : ∀ guard ∈ (sourceSpan template).c, guard.bind τ ∈ (sourceProgram raw).sorts.interp)
    (matched : let span := sourceSpan template
      match kind with
      | .sequence => span.r.bind σ = span.l.bind τ
      | .meet => span.l.bind σ = span.l.bind τ ∧ span.r.bind σ = span.r.bind τ)
    {spell : Nat → Sym} {started : CombinedService.State}
    (checked : CheckedService raw (kind.query (.Span first) (.Span second)) spell started) :
    ∃ required : Nat, ∀ {after spent}, CombinedService.Run started spent after → required ≤ spent →
      ((sourceSpan template).l.bind σ, (sourceSpan template).r.bind τ) ∈ mixedPairs raw spell after := by
  apply CombinedService.mixed_complete checked _
  have instances := independent_instances (sourceProgram raw) template first second
    firstAt firstInjective secondAt secondInjective σ τ firstGuards secondGuards
  cases kind with
  | sequence => exact instances.1 matched
  | meet => exact instances.2 matched.1 matched.2

/-- For each ground pair, all sufficiently charged successful mixed runs
agree after renaming either operand or both. -/
theorem mixed_membership {raw : RawProgram} (kind : Match)
    {f g : Nat → Nat} {left left' right right' : RawExpr}
    (renameLeft : ExprRenamed f left left') (leftInjective : Function.Injective f)
    (renameRight : ExprRenamed g right right') (rightInjective : Function.Injective g)
    {spell renamedSpell : Nat → Sym} {started renamed : CombinedService.State}
    (original : CheckedService raw (kind.query left right) spell started)
    (transported : CheckedService raw (kind.query left' right') renamedSpell renamed)
    (point : GTerm × GTerm) :
    ∃ required : Nat, ∀ {after changed spent changedSpent},
      CombinedService.Run started spent after → CombinedService.Run renamed changedSpent changed →
      required ≤ spent → required ≤ changedSpent →
      (point ∈ mixedPairs raw spell after ↔ point ∈ mixedPairs raw renamedSpell changed) := by
  have same := match_pairs (sourceProgram raw) kind renameLeft leftInjective renameRight rightInjective
  by_cases member : point ∈ (sourceProgram raw).pairs (sourceRel (kind.query left right))
  · obtain ⟨first, seesFirst⟩ := CombinedService.mixed_complete original point member
    obtain ⟨second, seesSecond⟩ := CombinedService.mixed_complete transported point (same.symm ▸ member)
    refine ⟨max first second, ?_⟩
    intro after changed spent changedSpent ran changedRun enough changedEnough
    exact ⟨fun _ => seesSecond changedRun ((le_max_right first second).trans changedEnough),
      fun _ => seesFirst ran ((le_max_left first second).trans enough)⟩
  · refine ⟨0, ?_⟩
    intro after changed spent changedSpent ran changedRun _ _
    exact ⟨fun present => (member (original.sound ran.protected_run present)).elim,
      fun present => (member (same ▸ transported.sound changedRun.protected_run present)).elim⟩

/-- Any completed successful mixed runs report the same cumulative relation. -/
theorem mixed_completed {raw : RawProgram} (kind : Match)
    {f g : Nat → Nat} {left left' right right' : RawExpr}
    (renameLeft : ExprRenamed f left left') (leftInjective : Function.Injective f)
    (renameRight : ExprRenamed g right right') (rightInjective : Function.Injective g)
    {spell renamedSpell : Nat → Sym} {started renamed after changed : CombinedService.State}
    {spent changedSpent : Nat}
    (original : CheckedService raw (kind.query left right) spell started)
    (transported : CheckedService raw (kind.query left' right') renamedSpell renamed)
    (ran : CombinedService.Run started spent after) (changedRun : CombinedService.Run renamed changedSpent changed)
    (complete : mixedComplete after) (changedComplete : mixedComplete changed) :
    mixedPairs raw renamedSpell changed = mixedPairs raw spell after := by
  have same := match_pairs (sourceProgram raw) kind renameLeft leftInjective renameRight rightInjective
  exact (transported.completeReport changedRun.protected_run changedComplete).trans
    (same.trans (original.completeReport ran.protected_run complete).symm)

end RwLogVerified.ScopeFamily
