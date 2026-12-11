import RwLogVerified.IntegratedEntry
import RwLogVerified.WordPairUnionSource

/-! # Opt-in typed startup for source word-pair unions -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.WordPairUnionEntry

open AnswerEntry (Retains WordPairSettingsAt WordSettingsAt)
open SourceValidation (DenseProgramAt checkBudget)
open WordAutomataSource (GroundAt)
open WordPairUnion (ClausesAt UnionAt den)
open WordPairUnionSource (leaves treeNodes compileBudget)
open IntegratedEntry (Prefix QueryStartAt checkedBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name} {P : Program} {q : Rel}

private def clauseDen (report : word_pair_source.Report) : PRel :=
  {pair | ∃ valid : WordPair.Checked (WordPairSource.borrowed report),
    pair ∈ (WordPair.model (WordPairSource.borrowed report) valid).den}

private theorem clauseDen_exact {relation : PRel} {report : word_pair_source.Report}
    (h : WordPairRestriction.ReportAt nm relation report) : clauseDen report = relation := by
  rw [h.exact]
  ext pair
  exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨h.checked, hp⟩⟩

private theorem clausesDen_exact {relations : List PRel} {clauses : List word_pair_source.Report}
    (h : ClausesAt nm clauses relations) : clauses.map clauseDen = relations := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    simp only [List.map_cons, clauseDen_exact first, ih]

/-- The denotation depends on the report's own automata and equality links. -/
def reportDen (report : word_pair_union.Report) : PRel := den (report.clauses.val.map clauseDen)

structure CompleteAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (complete : answer.WordPairUnionComplete) : Prop where
  unfolding : UnfoldingAt nm names P complete.unfolding
  report : UnionAt nm ((leaves q).map P.pairs) complete.report
  visits : complete.work.visited.val = treeNodes q
  attempts : complete.work.attempted.val = (leaves q).length

theorem CompleteAt.exact {complete : answer.WordPairUnionComplete} (h : CompleteAt nm names P q complete) :
    reportDen complete.report = P.pairs q := by
  unfold reportDen
  rw [clausesDen_exact h.report.clauses]
  exact WordPairUnionSource.den_leaves P q

def snapshot : answer.WordPairUnionStart → eval.Unfolding
  | .Union complete => complete.unfolding
  | .Fallback start _ => IntegratedEntry.snapshot start

def accepted : answer.WordPairUnionStart → Prop
  | .Union _ => True
  | .Fallback start _ => IntegratedEntry.accepted start

def emitted (nm : Option Nat → Sym) (P : Program) : answer.WordPairUnionStart → PRel
  | .Union complete => reportDen complete.report
  | .Fallback start _ => IntegratedEntry.emitted nm P start

def unionBudget : Option answer.WordPairUnionConfig → Nat
  | none => 0
  | some config => compileBudget config.limits.clauses.val config.states.val.length

def SettingsAt (nm : Option Nat → Sym) : Option answer.WordPairUnionConfig → Prop
  | none => True
  | some config => WordPlan.SymbolsAt nm config.symbols

structure WorkAt (q : Rel) (limits : word_pair_union_source.Limits) (work : word_pair_union_source.Work) : Prop where
  visitCapacity : work.visited.val ≤ limits.nodes.val
  visitSource : work.visited.val ≤ treeNodes q
  attempts : work.attempted.val ≤ limits.clauses.val
  attemptVisits : work.attempted.val ≤ work.visited.val

def AttemptAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (union : Option answer.WordPairUnionConfig) :
    answer.WordPairUnionStart → Prop
  | .Union complete => ∃ config, union = some config ∧ WorkAt q config.limits complete.work
  | .Fallback ordinary none => union = none ∨ ¬ IntegratedEntry.accepted ordinary
  | .Fallback _ (some (reason, work)) => ∃ config, union = some config ∧ WorkAt q config.limits work ∧
      WordPairUnionSource.OutcomeAt nm P q config.limits work (.Refused reason)

def StatusAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial : eval.Unfolding) : answer.WordPairUnionStart → Prop
  | .Union complete => CompleteAt nm names P q complete ∧
      complete.unfolding.arena.nodes.val = initial.arena.nodes.val
  | .Fallback ordinary _ => IntegratedEntry.StatusAt nm names P q query ordinary ∧
      IntegratedEntry.retainsNodes initial ordinary

structure StartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial : eval.Unfolding) (union : Option answer.WordPairUnionConfig) (cost : Nat)
    (result : answer.WordPairUnionStart) : Prop where
  retained : Prefix nm names P q query initial (snapshot result) cost
  validated : accepted result ↔ Validation.structural P q = true
  status : StatusAt nm names P q query initial result
  attempt : AttemptAt nm P q union result

theorem StartAt.union_exact {query : eval.Expr} {initial : eval.Unfolding}
    {union : Option answer.WordPairUnionConfig} {cost : Nat} {complete : answer.WordPairUnionComplete}
    (h : StartAt nm names P q query initial union cost (.Union complete)) :
    emitted nm P (.Union complete) = P.pairs q := h.status.1.exact

theorem StartAt.pending_cursor {query : eval.Expr} {initial : eval.Unfolding}
    {union : Option answer.WordPairUnionConfig} {cost : Nat} {cursor : search.Search}
    {attempt : Option (word_pair_union_source.Refusal × word_pair_union_source.Work)}
    (h : StartAt nm names P q query initial union cost (.Fallback (.Pending cursor) attempt)) :
    SearchAt nm names P q cursor ∧ cursor.query = query ∧ cursor.depth.val = 0 ∧
      cursor.unfolding.arena.nodes.val = initial.arena.nodes.val ∧
      cursor.unfolding.definitions = initial.definitions ∧ cursor.unfolding.memo = initial.memo :=
  ⟨h.status.1.1, h.status.1.2.1, h.status.1.2.2, h.status.2, h.retained.definitions, h.retained.memo⟩

private theorem unfolding_try_report_spec (unfolding : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (config : answer.WordPairUnionConfig) (hnames : Function.Injective names)
    (hu : UnfoldingAt nm names P unfolding) (hq : ExprAt nm names unfolding.arena query q)
    (hs : WordPlan.SymbolsAt nm config.symbols)
    (hr : Room unfolding.arena (compileBudget config.limits.clauses.val config.states.val.length)) :
    eval.Unfolding.try_word_pair_union_report unfolding query config.states config.symbols config.limits
      ⦃ result next =>
        Retains nm names P q query unfolding next (compileBudget result.2.attempted.val config.states.val.length) ∧
          WordPairUnionSource.Compiles nm P q unfolding.arena next.arena config.limits config.states.val.length
            result.1 result.2 ⦄ := by
  unfold eval.Unfolding.try_word_pair_union_report
  step with WordPairUnionSource.try_report_spec unfolding.arena unfolding.definitions.deref query config.states
    config.symbols config.limits P q hu.arena hu.definitions hq hnames hs hr as ⟨result, arena, h⟩
  have he := h.reads.extends
  exact ⟨⟨⟨h.reads.inv, hu.definitions.extends he, hu.memo.extends he⟩, hq.extends he,
    rfl, rfl, h.reads.nodes, h.reads.ticks⟩, h⟩

/-- The optional source union and the remaining policy use the same
structure validation and retain the same query and cache. -/
theorem start_query_with_word_pair_union_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (ground : answer.GroundPlans)
    (symbolic : answer.Plans) (wordPair : Option answer.WordPairConfig) (union : Option answer.WordPairUnionConfig)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hp : WordPairSettingsAt nm wordPair) (hunion : SettingsAt nm union)
    (hs : ∀ product, symbolic.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm symbolic.word)
    (hr : Room initial.arena (checkBudget P q +
      (unionBudget union + checkedBudget initial.arena P q ground symbolic wordPair))) :
    answer.start_query_with_word_pair_union initial query ground symbolic wordPair union ⦃ result =>
      StartAt nm names P q query initial union (checkBudget P q +
        (unionBudget union + checkedBudget initial.arena P q ground symbolic wordPair)) result ⦄ := by
  let suffix := checkedBudget initial.arena P q ground symbolic wordPair
  unfold answer.start_query_with_word_pair_union
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, checked, hafter, hvalid⟩
  have hchecked : Retains nm names P q query initial checked (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨(Prefix.of_retains hchecked).mono (Nat.le_add_right _ _),
      ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, ⟨trivial, hchecked.nodes⟩, Or.inr id⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hadmit := hvalid.mp rfl
    have hroom : Room checked.arena (unionBudget union + suffix) := by
      simpa only [Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    cases union with
    | none =>
      have hzero : Retains nm names P q query initial checked (checkBudget P q + 0) := by
        simpa only [Nat.add_zero] using hchecked
      have hsuffix : Room checked.arena suffix := by simpa only [unionBudget, Nat.zero_add] using hroom
      step with IntegratedEntry.start_query_checked_spec hnm initial checked P q query ground symbolic wordPair
        0 hd.injective hadmit hzero hp hs hw hsuffix as ⟨ordinary, hresult, hnodes⟩
      exact ⟨hresult.retained, hresult.validated, ⟨hresult.status, hnodes⟩, Or.inl rfl⟩
    | some config =>
      let cost := compileBudget config.limits.clauses.val config.states.val.length
      step with unfolding_try_report_spec checked P q query config hd.injective hchecked.unfolding
        hchecked.query hunion (hroom.mono (Nat.le_add_right _ _))
        as ⟨compiled, work, next, hread, hcompile⟩
      have hwork : WorkAt q config.limits work :=
        ⟨hcompile.visitCapacity, hcompile.visitSource, hcompile.attempts, hcompile.attemptVisits⟩
      have huse : compileBudget work.attempted.val config.states.val.length ≤ cost :=
        Nat.mul_le_mul_right _ hwork.attempts
      have hread' := hread.mono huse
      have hkeep := hchecked.trans hread'
      cases compiled with
      | Exact report =>
        have hexact := hcompile.outcome
        rcases hexact with ⟨hvisits, hattempts, hreport, _⟩
        exact (WP.spec_ok _).mpr
          ⟨(Prefix.of_retains hkeep).mono (by change _ ≤ checkBudget P q + (cost + suffix); omega),
            ⟨fun _ => hadmit, fun _ => trivial⟩,
            ⟨⟨hkeep.unfolding, hreport, hvisits, hattempts⟩, hkeep.nodes⟩, config, rfl, hwork⟩
      | Refused reason =>
        have hsuffix : Room next.arena suffix := by
          simpa only [unionBudget, cost, Nat.add_sub_cancel_left] using
            hroom.next hread'.ticks (Nat.le_add_right _ _)
        step with IntegratedEntry.start_query_checked_spec hnm initial next P q query ground symbolic wordPair
          cost hd.injective hadmit hkeep hp hs hw hsuffix as ⟨ordinary, hresult, hnodes⟩
        exact ⟨hresult.retained, hresult.validated, ⟨hresult.status, hnodes⟩, config, rfl, hwork, hcompile.outcome⟩

/-- Membership uses the original source handles and the unchanged report. -/
theorem contains_word_pair_spec (complete : answer.WordPairUnionComplete) (hc : CompleteAt nm names P q complete)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (hl : GroundAt nm complete.unfolding.arena left l) (hr : GroundAt nm complete.unfolding.arena right r)
    (hroom : Room complete.unfolding.arena (WordPairUnion.containsBudget complete.report l r)) :
    answer.WordPairUnionComplete.contains_word_pair complete left right ⦃ accepted next =>
      (accepted = true ↔ (l, r) ∈ P.pairs q) ∧ CompleteAt nm names P q next ∧
      next.report = complete.report ∧ next.work = complete.work ∧
      next.unfolding.definitions = complete.unfolding.definitions ∧
      next.unfolding.memo = complete.unfolding.memo ∧
      FiniteSource.ReadPost complete.unfolding.arena next.unfolding.arena
        (WordPairUnion.containsBudget complete.report l r) ⦄ := by
  unfold answer.WordPairUnionComplete.contains_word_pair eval.Unfolding.contains_word_pair_union
  step with WordPairUnion.contains_spec complete.report hc.report complete.unfolding.arena left right l r
    hnm hc.unfolding.arena hl hr hroom as ⟨observed, hread, hexact⟩
  rcases observed with ⟨result, arena⟩
  change WP.spec (Std.bind (ok (result, { complete.unfolding with arena := arena }))
      (fun pair => ok (pair.1, { complete with unfolding := pair.2 }))) _
  simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
  rw [WordPairUnionSource.den_leaves] at hexact
  have he := Extends.of_eq hread.nodes
  exact ⟨hexact, ⟨⟨hread.inv, hc.unfolding.definitions.extends he, hc.unfolding.memo.extends he⟩,
    hc.report, hc.visits, hc.attempts⟩, trivial, trivial, trivial, trivial, hread⟩

/-- A decisive check agrees with the original query's emptiness. -/
theorem is_empty_spec (complete : answer.WordPairUnionComplete) (hc : CompleteAt nm names P q complete)
    (pairCapacity : Usize) :
    answer.WordPairUnionComplete.is_empty complete pairCapacity ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ P.pairs q = ∅
      | .Err _ => True ⦄ := by
  unfold answer.WordPairUnionComplete.is_empty
  rw [← WordPairUnionSource.den_leaves P q]
  exact WordPairUnion.check_empty_spec complete.report hc.report pairCapacity

theorem report_spec (complete : answer.WordPairUnionComplete) (hc : CompleteAt nm names P q complete) :
    answer.WordPairUnionComplete.impl.report complete ⦃ report =>
      report = complete.report ∧ reportDen report = P.pairs q ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, hc.exact⟩

theorem work_spec (complete : answer.WordPairUnionComplete) (hc : CompleteAt nm names P q complete) :
    answer.WordPairUnionComplete.impl.work complete ⦃ work =>
      work = complete.work ∧ work.visited.val = treeNodes q ∧ work.attempted.val = (leaves q).length ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, hc.visits, hc.attempts⟩

theorem into_parts_spec (complete : answer.WordPairUnionComplete) (hc : CompleteAt nm names P q complete) :
    answer.WordPairUnionComplete.into_parts complete ⦃ result =>
      let (report, unfolding, work) := result
      report = complete.report ∧ unfolding = complete.unfolding ∧ work = complete.work ∧
        reportDen report = P.pairs q ∧ UnfoldingAt nm names P unfolding ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, hc.exact, hc.unfolding⟩

end RwLogVerified.WordPairUnionEntry
