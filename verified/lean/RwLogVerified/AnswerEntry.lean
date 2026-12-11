import RwLogVerified.SearchOptimized
import RwLogVerified.WordGrammarNative
import RwLogVerified.RecurrencePlan
import RwLogVerified.BooleanUnionPlan
import RwLogVerified.WordPairSource

/-!
# Typed native answer entry

A validated query may emit a finite exact family immediately, or start the
ordinary optimized cursor at depth zero. A failed structural validation
returns the same program snapshot without publishing an answer.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.AnswerEntry

open SourceValidation (DenseProgramAt checkBudget)
open WordGrammarNative (Compiles ExactAt reportModel)
open WordAutomataSource (GroundAt spineReads)

variable {nm : Option Nat → Sym} {names : Nat → Name}
variable {P : Program} {q : Rel} {query : eval.Expr}

def FamilyDen (nm : Option Nat → Sym) : answer.Family → PRel
  | .Words report => {p | ∃ h : WordAutomataIntersection.Checked report.language, p ∈ (reportModel report h).den}
  | .Recurrence summary =>
    (RecurrencePlan.model summary).pairs (RecurrencePlan.signature nm summary.symbols)
  | .BooleanProduct product => FiniteProductPlan.denotes product
  | .WordPairs report => {p | ∃ valid : WordPair.Checked (WordPairSource.borrowed report),
      p ∈ (WordPair.model (WordPairSource.borrowed report) valid).den}

def FamilyAt (nm : Option Nat → Sym) (P : Program) (q : Rel) : answer.Family → Prop
  | .Words report => ExactAt nm P q report
  | .Recurrence summary => RecurrencePlan.SummaryAt nm P q summary
  | .BooleanProduct product => FiniteProductPlan.denotes product = P.pairs q
  | .WordPairs report => WordPairSource.ExactAt (nm := nm) P q report

theorem FamilyAt.exact {family : answer.Family} (h : FamilyAt nm P q family) :
    FamilyDen nm family = P.pairs q := by
  cases family with
  | BooleanProduct _ => exact h
  | Recurrence summary =>
    change (RecurrencePlan.model summary).pairs (RecurrencePlan.signature nm summary.symbols) = P.pairs q
    exact (RecurrencePlan.SummaryAt.semAt h P.sorts.interp).symm
  | Words report =>
    change ExactAt nm P q report at h
    rw [h.exact]
    ext pair
    change (∃ valid : WordAutomataIntersection.Checked report.language, pair ∈ (reportModel report valid).den) ↔ _
    exact ⟨fun ⟨valid, hp⟩ => hp, fun hp => ⟨h.checked, hp⟩⟩
  | WordPairs report =>
    change WordPairSource.ExactAt (nm := nm) P q report at h
    rw [h.exact]
    ext pair
    change (∃ valid : WordPair.Checked (WordPairSource.borrowed report),
      pair ∈ (WordPair.model (WordPairSource.borrowed report) valid).den) ↔ _
    exact ⟨fun ⟨valid, hp⟩ => hp, fun hp => ⟨h.checked, hp⟩⟩

structure CompleteAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (complete : answer.Complete) : Prop where
  unfolding : UnfoldingAt nm names P complete.unfolding
  family : FamilyAt nm P q complete.family

def snapshot : answer.Start → eval.Unfolding
  | .Complete complete => complete.unfolding
  | .Pending search => search.unfolding
  | .Invalid unfolding => unfolding

def admitted : answer.Start → Prop
  | .Complete _ | .Pending _ => True
  | .Invalid _ => False

def emitted (nm : Option Nat → Sym) : answer.Start → PRel
  | .Complete complete => FamilyDen nm complete.family
  | .Pending _ | .Invalid _ => ∅

def wordBudget : Option optimization_plan.WordConfig → Nat
  | some (.Grammar _ states _) => 13 * states.val.length
  | _ => 0

def WordSettingsAt (nm : Option Nat → Sym) : Option optimization_plan.WordConfig → Prop
  | some (.Grammar symbols _ _) => WordPlan.SymbolsAt nm symbols
  | _ => True

structure Retains (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial next : eval.Unfolding) (budget : Nat) : Prop where
  unfolding : UnfoldingAt nm names P next
  query : ExprAt nm names next.arena query q
  definitions : next.definitions = initial.definitions
  memo : next.memo = initial.memo
  nodes : next.arena.nodes.val = initial.arena.nodes.val
  ticks : next.arena.ticks.val ≤ initial.arena.ticks.val + budget

theorem Retains.trans {query : eval.Expr} {a b c : eval.Unfolding} {n m : Nat}
    (first : Retains nm names P q query a b n) (later : Retains nm names P q query b c m) :
    Retains nm names P q query a c (n + m) :=
  ⟨later.unfolding, later.query, later.definitions.trans first.definitions,
    later.memo.trans first.memo, later.nodes.trans first.nodes, by have := first.ticks; have := later.ticks; omega⟩

theorem Retains.mono {query : eval.Expr} {a b : eval.Unfolding} {n m : Nat}
    (h : Retains nm names P q query a b n) (hm : n ≤ m) : Retains nm names P q query a b m :=
  ⟨h.unfolding, h.query, h.definitions, h.memo, h.nodes, by have := h.ticks; omega⟩

def StatusAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) : answer.Start → Prop
  | .Complete complete => CompleteAt nm names P q complete
  | .Pending state => SearchAt nm names P q state ∧ state.query = query ∧ state.depth.val = 0
  | .Invalid _ => True

structure StartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (initial : eval.Unfolding) (planBudget : Nat)
    (result : answer.Start) : Prop where
  retained : Retains nm names P q query initial (snapshot result) (checkBudget P q + planBudget)
  validated : admitted result ↔ Validation.structural P q = true
  status : StatusAt nm names P q query result

/-- A symbolic final emission already denotes the entire source query. -/
theorem StartAt.complete_exact {initial : eval.Unfolding} {planBudget : Nat}
    {complete : answer.Complete} (h : StartAt nm names P q query initial planBudget (.Complete complete)) :
    emitted nm (.Complete complete) = P.pairs q := h.status.family.exact

/-- The ordinary cursor retains the original expression and cache and is
ready for the verified optimized policy at reference depth zero. -/
theorem StartAt.pending_cursor {initial : eval.Unfolding} {planBudget : Nat}
    {state : search.Search} (h : StartAt nm names P q query initial planBudget (.Pending state)) :
    SearchAt nm names P q state ∧ state.query = query ∧ state.depth.val = 0 := h.status

/-- Continuing a pending result uses the same checked optimized policy,
including its pinned prefix guarantees after the first round. -/
theorem StartAt.pending_prefix {initial : eval.Unfolding} {planBudget : Nat}
    {state : search.Search} (h : StartAt nm names P q query initial planBudget (.Pending state))
    (hnm : Function.Injective nm) (hnames : Function.Injective names) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat) (hb : OptimizationPlan.BooleanAt nm P sorts config.boolean)
    (hw : OptimizationPlan.WordsAt nm config.word) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room state.unfolding.arena (optimizedBudget (nm none) P q state.unfolding.arena sorts config fuel)) :
    runOptimizedSearch (nm none) P q state sorts config fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ :=
  runOptimizedSearch_spec hnm hnames state sorts config fuel h.pending_cursor.1 h.pending_cursor.2.2
    hb hw hdepth hr

/-- A finite reference completion witness still gives a complete event
when the returned cursor is resumed with the stated resources. -/
theorem StartAt.pending_preserves_reference_completion
    {initial : eval.Unfolding} {planBudget : Nat} {state : search.Search}
    (h : StartAt nm names P q query initial planBudget (.Pending state))
    (hnm : Function.Injective nm) (hnames : Function.Injective names) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (hb : OptimizationPlan.BooleanAt nm P sorts config.boolean)
    (hw : OptimizationPlan.WordsAt nm config.word)
    (hreference : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 →
      Room state.unfolding.arena (optimizedBudget (nm none) P q state.unfolding.arena sorts config fuel) →
      runOptimizedSearch (nm none) P q state sorts config fuel ⦃ SearchCompleted ⦄ := by
  obtain ⟨depth, hclosed⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp hreference)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono
    (h.pending_prefix hnm hnames sorts config (depth + 1) hb hw hdepth hroom) ?_⟩
  intro events hspec
  exact hspec.completes depth (Nat.lt_succ_self _)
    (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hclosed)

theorem StartAt.wellFormed {initial : eval.Unfolding} {planBudget : Nat}
    {result : answer.Start} (h : StartAt nm names P q query initial planBudget result)
    (hsorts : P.sorts.WellFormed) : admitted result ↔ P.WellFormed q := by
  rw [h.validated, Validation.wellFormed_iff]
  exact ⟨fun h => ⟨h, hsorts⟩, And.left⟩

private theorem unfolding_try_report_spec (unfolding : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (symbols : word_plan.WordSymbols) (states : Slice Usize) (capacity : Usize)
    (hnames : Function.Injective names) (hu : UnfoldingAt nm names P unfolding)
    (hq : ExprAt nm names unfolding.arena query q) (hs : WordPlan.SymbolsAt nm symbols)
    (hr : Room unfolding.arena (13 * states.val.length)) :
    eval.Unfolding.try_word_report unfolding query symbols states capacity ⦃ result next =>
      Retains nm names P q query unfolding next (13 * states.val.length) ∧ Compiles nm P q result ⦄ := by
  unfold eval.Unfolding.try_word_report
  step with WordGrammarNative.try_report_spec unfolding.arena unfolding.definitions.deref P query q states symbols
    capacity hnames hu.arena hu.definitions hq hs hr as ⟨result, arena, hread, hcomp⟩
  exact ⟨⟨⟨hread.inv, hu.definitions.extends hread.extends, hu.memo.extends hread.extends⟩,
    hq.extends hread.extends, rfl, rfl, hread.nodes, hread.ticks⟩, hcomp⟩

private theorem pending_spec (initial unfolding : eval.Unfolding) (query : eval.Expr) (P : Program) (q : Rel)
    (planBudget : Nat) (hnames : Function.Injective names)
    (hretain : Retains nm names P q query initial unfolding (checkBudget P q + planBudget))
    (hvalid : Validation.structural P q = true) :
    (do let state ← search.Search.new unfolding query; ok (answer.Start.Pending state))
      ⦃ StartAt nm names P q query initial planBudget ⦄ := by
  step with search_new_spec hnames unfolding P q query hretain.unfolding hretain.query
    as ⟨state, hs, he, hq, hz⟩
  have hstate : Retains nm names P q query initial state.unfolding (checkBudget P q + planBudget) := by
    rw [he]
    exact hretain
  exact ⟨hstate, ⟨fun _ => hvalid, fun _ => trivial⟩, hs, hq, hz⟩

private theorem start_word_checked_spec (initial unfolding : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (word : Option optimization_plan.WordConfig) (prior : Nat)
    (hnames : Function.Injective names) (hvalid : Validation.structural P q = true)
    (hw : WordSettingsAt nm word)
    (hkeep : Retains nm names P q query initial unfolding (checkBudget P q + prior))
    (hr : Room unfolding.arena (wordBudget word)) :
    answer.start_word_checked unfolding query word ⦃
      StartAt nm names P q query initial (prior + wordBudget word) ⦄ := by
  have hfallback : Retains nm names P q query initial unfolding
      (checkBudget P q + (prior + wordBudget word)) :=
    hkeep.mono (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  unfold answer.start_word_checked
  cases word with
  | none => exact pending_spec initial unfolding query P q _ hnames hfallback hvalid
  | some settings =>
    cases settings with
    | TwoState _ => exact pending_spec initial unfolding query P q _ hnames hfallback hvalid
    | Grammar symbols states cap =>
      step with unfolding_try_report_spec unfolding P q query symbols states cap hnames hkeep.unfolding
        hkeep.query hw hr as ⟨compiled, next, hscan, hcomp⟩
      have hnext : Retains nm names P q query initial next
          (checkBudget P q + (prior + wordBudget (some (.Grammar symbols states cap)))) := by
        simpa only [wordBudget, Nat.add_assoc] using hkeep.trans hscan
      cases compiled with
      | Exact report =>
        exact (WP.spec_ok _).mpr ⟨hnext, ⟨fun _ => hvalid, fun _ => trivial⟩, hscan.unfolding, hcomp⟩
      | Unsupported | StateLimit =>
        exact pending_spec initial next query P q _ hnames hnext hvalid

/-- The production entry validates before attempting a specialized report.
A complete result is a symbolic emission; every valid decline starts the
usual cursor on the original query and the retained snapshot. -/
theorem start_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (word : Option optimization_plan.WordConfig)
    (hu : UnfoldingAt nm names P initial) (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hw : WordSettingsAt nm word)
    (hr : Room initial.arena (checkBudget P q + wordBudget word)) :
    answer.start initial query word ⦃ StartAt nm names P q query initial (wordBudget word) ⦄ := by
  unfold answer.start
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, unfolding, hafter, hvalid⟩
  have hkeep : Retains nm names P q query initial unfolding (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hkeep.mono (Nat.le_add_right _ _), ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  · simp only [ite_true]
    have hroom : Room unfolding.arena (wordBudget word) := by
      simpa only [Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    simpa only [Nat.zero_add] using start_word_checked_spec initial unfolding P q query word 0
      hd.injective (hvalid.mp rfl) hw (by simpa only [Nat.add_zero] using hkeep) hroom

private theorem unfolding_try_recurrence_report_spec (hnm : Function.Injective nm)
    (unfolding : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (symbols : recurrence_plan.Symbols) (limit : Usize)
    (hu : UnfoldingAt nm names P unfolding) (hq : ExprAt nm names unfolding.arena query q)
    (hr : Room unfolding.arena (RecurrencePlan.compileBudget limit)) :
    eval.Unfolding.try_recurrence_report unfolding query symbols limit ⦃ result next =>
      Retains nm names P q query unfolding next (RecurrencePlan.compileBudget limit) ∧
        RecurrencePlan.CompilationAt nm P q symbols limit result ⦄ := by
  unfold eval.Unfolding.try_recurrence_report
  step with RecurrencePlan.try_summary_spec hnm unfolding.arena unfolding.definitions.deref
    query symbols limit P q hu.arena hu.definitions hq hr as ⟨result, arena, hread, hcomp⟩
  exact ⟨⟨⟨hread.inv, hu.definitions.extends hread.extends, hu.memo.extends hread.extends⟩,
    hq.extends hread.extends, rfl, rfl, hread.nodes, hread.ticks⟩, hcomp⟩

/-- A checked recurrence can emit a final answer family without listing
its members. A declined plan starts the ordinary optimized cursor. -/
theorem start_recurrence_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (symbols : recurrence_plan.Symbols) (limit : Usize)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q)
    (hr : Room initial.arena (checkBudget P q + RecurrencePlan.compileBudget limit)) :
    answer.start_recurrence initial query symbols limit ⦃
      StartAt nm names P q query initial (RecurrencePlan.compileBudget limit) ⦄ := by
  unfold answer.start_recurrence
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, unfolding, hafter, hvalid⟩
  have hkeep : Retains nm names P q query initial unfolding (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hkeep.mono (Nat.le_add_right _ _), ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  · simp only [ite_true]
    have hadmit := hvalid.mp rfl
    have hroom : Room unfolding.arena (RecurrencePlan.compileBudget limit) := by
      simpa only [Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    step with unfolding_try_recurrence_report_spec hnm unfolding P q query symbols limit hafter.unfolding
      hafter.query hroom as ⟨compiled, next, hscan, hcomp⟩
    have hnext := hkeep.trans hscan
    cases compiled with
    | Complete summary =>
      exact (WP.spec_ok _).mpr
        ⟨hnext, ⟨fun _ => hadmit, fun _ => trivial⟩, hscan.unfolding, hcomp.2.2⟩
    | Unsupported | CapacityLimit =>
      exact pending_spec initial next query P q (RecurrencePlan.compileBudget limit) hd.injective hnext hadmit

def recurrenceBudget : Option answer.RecurrenceConfig → Nat
  | none => 0
  | some config => RecurrencePlan.compileBudget config.stride_limit

private theorem start_plans_checked_spec (initial unfolding : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (recurrence : Option answer.RecurrenceConfig)
    (word : Option optimization_plan.WordConfig) (prior : Nat)
    (hnm : Function.Injective nm) (hnames : Function.Injective names) (hvalid : Validation.structural P q = true)
    (hw : WordSettingsAt nm word)
    (hkeep : Retains nm names P q query initial unfolding (checkBudget P q + prior))
    (hr : Room unfolding.arena (recurrenceBudget recurrence + wordBudget word)) :
    answer.start_plans_checked unfolding query recurrence word ⦃
      StartAt nm names P q query initial (prior + (recurrenceBudget recurrence + wordBudget word)) ⦄ := by
  unfold answer.start_plans_checked
  cases recurrence with
  | none =>
    have hroom : Room unfolding.arena (wordBudget word) := by
      simpa only [recurrenceBudget, Nat.zero_add] using hr
    simpa only [recurrenceBudget, Nat.zero_add] using
      start_word_checked_spec initial unfolding P q query word prior hnames hvalid hw hkeep hroom
  | some config =>
    let budget := RecurrencePlan.compileBudget config.stride_limit
    have hroom : Room unfolding.arena (budget + wordBudget word) := hr
    step with unfolding_try_recurrence_report_spec hnm unfolding P q query
      config.symbols config.stride_limit hkeep.unfolding hkeep.query (hroom.mono (Nat.le_add_right _ _))
      as ⟨compiled, next, hscan, hcomp⟩
    have hnext : Retains nm names P q query initial next (checkBudget P q + (prior + budget)) := by
      simpa only [Nat.add_assoc] using hkeep.trans hscan
    have hword : Room next.arena (wordBudget word) := by
      simpa only [budget, Nat.add_sub_cancel_left] using hroom.next hscan.ticks (Nat.le_add_right _ _)
    cases compiled with
    | Complete summary =>
      refine (WP.spec_ok _).mpr
        ⟨hnext.mono ?_, ⟨fun _ => hvalid, fun _ => trivial⟩, hscan.unfolding, hcomp.2.2⟩
      change checkBudget P q + (prior + budget) ≤ checkBudget P q + (prior + (budget + wordBudget word))
      omega
    | Unsupported | CapacityLimit =>
      simpa only [recurrenceBudget, budget, Nat.add_assoc] using
        start_word_checked_spec initial next P q query word (prior + budget) hnames hvalid hw hnext hword

/-- Validate once and publish the first exact enabled symbolic plan.
When both plans decline, the ordinary optimized cursor keeps the source. -/
theorem start_plans_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (recurrence : Option answer.RecurrenceConfig)
    (word : Option optimization_plan.WordConfig)
    (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hw : WordSettingsAt nm word)
    (hr : Room initial.arena (checkBudget P q + (recurrenceBudget recurrence + wordBudget word))) :
    answer.start_plans initial query recurrence word ⦃
      StartAt nm names P q query initial (recurrenceBudget recurrence + wordBudget word) ⦄ := by
  unfold answer.start_plans
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, unfolding, hafter, hvalid⟩
  have hkeep : Retains nm names P q query initial unfolding (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hkeep.mono (Nat.le_add_right _ _), ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  · simp only [ite_true]
    have hadmit := hvalid.mp rfl
    have hroom : Room unfolding.arena (recurrenceBudget recurrence + wordBudget word) := by
      simpa only [Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    simpa only [Nat.zero_add] using start_plans_checked_spec initial unfolding P q query
      recurrence word 0 hnm hd.injective hadmit hw (by simpa only [Nat.add_zero] using hkeep) hroom

private theorem unfolding_try_product_spec (unfolding : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (config : answer.ProductConfig) (hu : UnfoldingAt nm names P unfolding)
    (hq : ExprAt nm names unfolding.arena query q) (hs : FiniteSource.SymbolsAt nm config.symbols)
    (hr : Room unfolding.arena (BooleanUnionPlan.compileBudget config.inputs.val)) :
    eval.Unfolding.try_boolean_product unfolding query config.symbols config.inputs config.coordinate_capacity ⦃
      report next => Retains nm names P q query unfolding next (BooleanUnionPlan.compileBudget config.inputs.val) ∧
        BooleanUnionPlan.ReportAt P config.inputs.val config.coordinate_capacity.val q report ⦄ := by
  unfold eval.Unfolding.try_boolean_product
  step with BooleanUnionPlan.try_product_spec unfolding.arena query config.symbols config.inputs
    config.coordinate_capacity P hs hq hu.arena hr as ⟨report, arena, hi, hn, ht, hreport⟩
  have he := Extends.of_eq hn
  exact ⟨⟨⟨hi, hu.definitions.extends he, hu.memo.extends he⟩, hq.extends he, rfl, rfl, hn, ht⟩, hreport⟩

def productBudget : Option answer.ProductConfig → Nat
  | none => 0
  | some product => BooleanUnionPlan.compileBudget product.inputs.val

def configuredBudget (plans : answer.Plans) : Nat :=
  productBudget plans.product + (recurrenceBudget plans.recurrence + wordBudget plans.word)

private theorem start_configured_checked_spec (initial unfolding : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (plans : answer.Plans) (priorBudget : Nat)
    (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (hadmit : Validation.structural P q = true)
    (hs : ∀ product, plans.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm plans.word)
    (hkeep : Retains nm names P q query initial unfolding (checkBudget P q + priorBudget))
    (hroom : Room unfolding.arena (configuredBudget plans)) :
    answer.start_configured_checked unfolding query plans ⦃
      StartAt nm names P q query initial (priorBudget + configuredBudget plans) ⦄ := by
  unfold answer.start_configured_checked
  cases hproduct : plans.product with
  | none =>
    simp only [configuredBudget, hproduct, productBudget, Nat.zero_add] at hroom
    simpa only [configuredBudget, hproduct, productBudget, Nat.zero_add] using
      start_plans_checked_spec initial unfolding P q query plans.recurrence plans.word priorBudget
        hnm hnames hadmit hw hkeep hroom
  | some product =>
    let budget := BooleanUnionPlan.compileBudget product.inputs.val
    have hroomAll : Room unfolding.arena (budget + (recurrenceBudget plans.recurrence + wordBudget plans.word)) := by
      simpa only [configuredBudget, hproduct, productBudget] using hroom
    step with unfolding_try_product_spec unfolding P q query product hkeep.unfolding hkeep.query
      (hs product hproduct) (hroomAll.mono (Nat.le_add_right _ _)) as ⟨report, next, hread, hreport⟩
    have hnext : Retains nm names P q query initial next (checkBudget P q + (priorBudget + budget)) := by
      simpa only [Nat.add_assoc] using hkeep.trans hread
    have hremaining : Room next.arena (recurrenceBudget plans.recurrence + wordBudget plans.word) := by
      simpa only [budget, Nat.add_sub_cancel_left] using hroomAll.next hread.ticks (Nat.le_add_right _ _)
    cases report with
    | Complete result =>
      refine (WP.spec_ok _).mpr
        ⟨hnext.mono ?_, ⟨fun _ => hadmit, fun _ => trivial⟩, hread.unfolding, hreport.complete_exact⟩
      simp only [configuredBudget, hproduct, productBudget]
      omega
    | Unsupported | CapacityLimit =>
      simpa only [configuredBudget, hproduct, productBudget, Nat.add_assoc] using
        start_plans_checked_spec initial next P q query plans.recurrence plans.word (priorBudget + budget)
          hnm hnames hadmit hw hnext hremaining

private theorem unfolding_try_word_pair_report_spec (unfolding : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (config : answer.WordPairConfig) (hnames : Function.Injective names)
    (hu : UnfoldingAt nm names P unfolding) (hq : ExprAt nm names unfolding.arena query q)
    (hs : WordPlan.SymbolsAt nm config.symbols)
    (hr : Room unfolding.arena (WordPairSource.compileBudget config.states.val.length)) :
    eval.Unfolding.try_word_pair_report unfolding query config.states config.symbols
      config.row_capacity config.pair_capacity ⦃ report next =>
        Retains nm names P q query unfolding next (WordPairSource.compileBudget config.states.val.length) ∧
          WordPairSource.Compiles (nm := nm) P q report ⦄ := by
  unfold eval.Unfolding.try_word_pair_report
  step with WordPairSource.try_report_spec unfolding.arena unfolding.definitions.deref query config.states
    config.symbols config.row_capacity config.pair_capacity P q hu.arena hu.definitions hq hnames hs hr
    as ⟨report, arena, hread, hreport⟩
  have he := hread.extends
  exact ⟨⟨⟨hread.inv, hu.definitions.extends he, hu.memo.extends he⟩, hq.extends he,
    rfl, rfl, hread.nodes, hread.ticks⟩, hreport⟩

def wordPairBudget : Option answer.WordPairConfig → Nat
  | none => 0
  | some config => WordPairSource.compileBudget config.states.val.length

def WordPairSettingsAt (nm : Option Nat → Sym) : Option answer.WordPairConfig → Prop
  | none => True
  | some config => WordPlan.SymbolsAt nm config.symbols

theorem start_word_pair_checked_spec (hnm : Function.Injective nm)
    (initial unfolding : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (plans : answer.Plans) (pair : Option answer.WordPairConfig) (prior : Nat)
    (hnames : Function.Injective names) (hadmit : Validation.structural P q = true)
    (hkeep : Retains nm names P q query initial unfolding (checkBudget P q + prior))
    (hp : WordPairSettingsAt nm pair)
    (hs : ∀ product, plans.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm plans.word)
    (hr : Room unfolding.arena (wordPairBudget pair + configuredBudget plans)) :
    answer.start_word_pair_checked unfolding query plans pair ⦃
      StartAt nm names P q query initial (prior + (wordPairBudget pair + configuredBudget plans)) ⦄ := by
  unfold answer.start_word_pair_checked
  cases pair with
  | none =>
    simpa only [wordPairBudget, Nat.zero_add] using start_configured_checked_spec
      initial unfolding P q query plans prior hnm hnames hadmit hs hw hkeep
      (by simpa only [wordPairBudget, Nat.zero_add] using hr)
  | some config =>
    let budget := WordPairSource.compileBudget config.states.val.length
    step with unfolding_try_word_pair_report_spec unfolding P q query config hnames hkeep.unfolding
      hkeep.query hp (hr.mono (Nat.le_add_right _ _)) as ⟨compiled, next, hread, hcompiled⟩
    have hnext : Retains nm names P q query initial next (checkBudget P q + (prior + budget)) := by
      simpa only [budget, Nat.add_assoc] using hkeep.trans hread
    have hremaining : Room next.arena (configuredBudget plans) := by
      simpa only [wordPairBudget, budget, Nat.add_sub_cancel_left] using
        hr.next hread.ticks (Nat.le_add_right _ _)
    cases compiled with
    | Exact report =>
      refine (WP.spec_ok _).mpr
        ⟨hnext.mono ?_, ⟨fun _ => hadmit, fun _ => trivial⟩, hread.unfolding, hcompiled⟩
      simp only [wordPairBudget]
      omega
    | Unsupported | StateLimit | ProductLimit =>
      simpa only [wordPairBudget, budget, Nat.add_assoc] using
        start_configured_checked_spec initial next P q query plans (prior + budget)
          hnm hnames hadmit hs hw hnext hremaining

/-- One validation establishes the shared source for the optional word-pair
report, the other configured plans, and any depth-zero continuation. -/
theorem start_configured_with_word_pair_spec (hnm : Function.Injective nm) (initial : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (plans : answer.Plans) (pair : Option answer.WordPairConfig)
    (hu : UnfoldingAt nm names P initial) (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hp : WordPairSettingsAt nm pair)
    (hs : ∀ product, plans.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm plans.word)
    (hr : Room initial.arena (checkBudget P q + (wordPairBudget pair + configuredBudget plans))) :
    answer.start_configured_with_word_pair initial query plans pair ⦃
      StartAt nm names P q query initial (wordPairBudget pair + configuredBudget plans) ⦄ := by
  unfold answer.start_configured_with_word_pair
  step with unfolding_validate_source_spec hnm initial P q query hu hd hq (hr.mono (Nat.le_add_right _ _))
    as ⟨valid, unfolding, hafter, hvalid⟩
  have hkeep : Retains nm names P q query initial unfolding (checkBudget P q) :=
    ⟨hafter.unfolding, hafter.query, hafter.definitions, hafter.memo, hafter.nodes, hafter.ticks⟩
  cases valid
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hkeep.mono (Nat.le_add_right _ _), ⟨False.elim, fun ht => by simpa using hvalid.mpr ht⟩, trivial⟩
  · simp only [ite_true]
    have hadmit := hvalid.mp rfl
    have hroom : Room unfolding.arena (wordPairBudget pair + configuredBudget plans) := by
      simpa only [Nat.add_sub_cancel_left] using hr.next hafter.ticks (Nat.le_add_right _ _)
    simpa only [Nat.zero_add] using start_word_pair_checked_spec hnm initial unfolding P q
      query plans pair 0 hd.injective hadmit (by simpa only [Nat.add_zero] using hkeep)
      hp hs hw hroom

/-- The original configured entry uses the same status and budgets. -/
theorem start_configured_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (plans : answer.Plans) (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q)
    (hs : ∀ product, plans.product = some product → FiniteSource.SymbolsAt nm product.symbols)
    (hw : WordSettingsAt nm plans.word)
    (hr : Room initial.arena (checkBudget P q + configuredBudget plans)) :
    answer.start_configured initial query plans ⦃ StartAt nm names P q query initial (configuredBudget plans) ⦄ := by
  unfold answer.start_configured
  simpa only [wordPairBudget, Nat.zero_add] using
    start_configured_with_word_pair_spec hnm initial P q query plans none hu hd hq trivial hs hw
      (by simpa only [wordPairBudget, Nat.zero_add])

/-- The standalone entry emits exactly the source word-pair family when its
plan succeeds and retains the same query on every lawful refusal. -/
theorem start_word_pair_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (config : answer.WordPairConfig) (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hs : WordPlan.SymbolsAt nm config.symbols)
    (hr : Room initial.arena (checkBudget P q + WordPairSource.compileBudget config.states.val.length)) :
    answer.start_word_pair initial query config ⦃
      StartAt nm names P q query initial (WordPairSource.compileBudget config.states.val.length) ⦄ := by
  unfold answer.start_word_pair
  simpa only [configuredBudget, productBudget, recurrenceBudget, wordBudget, wordPairBudget, Nat.add_zero] using
    start_configured_with_word_pair_spec hnm initial P q query ⟨none, none, none⟩ (some config) hu hd hq hs
      (by simp) trivial (by simp [configuredBudget, productBudget, recurrenceBudget, wordBudget, wordPairBudget, hr])

/-- The specialized public product entry retains the same exact startup
contract and uses only the budget for the product plan. -/
theorem start_product_spec (hnm : Function.Injective nm) (initial : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (config : answer.ProductConfig) (hu : UnfoldingAt nm names P initial)
    (hd : DenseProgramAt nm names initial.arena initial.definitions.deref P)
    (hq : ExprAt nm names initial.arena query q) (hs : FiniteSource.SymbolsAt nm config.symbols)
    (hr : Room initial.arena (checkBudget P q + BooleanUnionPlan.compileBudget config.inputs.val)) :
    answer.start_product initial query config ⦃
      StartAt nm names P q query initial (BooleanUnionPlan.compileBudget config.inputs.val) ⦄ := by
  unfold answer.start_product
  simpa only [configuredBudget, productBudget, recurrenceBudget, wordBudget, Nat.add_zero] using
    start_configured_spec hnm initial P q query ⟨some config, none, none⟩ hu hd hq
      (fun _ h => Option.some.inj h ▸ hs) trivial (by simpa [configuredBudget, productBudget, recurrenceBudget, wordBudget])

/-- Direct tuple membership agrees with the original source relation.
A tuple must have the advertised width before decoding. -/
theorem accepts_tuple_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (values : Slice Bool) :
    answer.Complete.accepts_tuple complete values ⦃ result =>
      match complete.family with
      | .Words _ | .Recurrence _ | .WordPairs _ => result = none
      | .BooleanProduct product => result = some true ↔ values.val.length = product.factors.val.length ∧
          RwLog.Optimized.FiniteSource.decode product.factors.val.length values.val ∈ P.pairs q ⦄ := by
  obtain ⟨family, _⟩ := complete
  cases family with
  | Words _ | Recurrence _ | WordPairs _ => exact (WP.spec_ok _).mpr rfl
  | BooleanProduct product =>
    unfold answer.Complete.accepts_tuple finite_product_plan.Product.impl.factors
    simp only [bind_ok]
    step with FiniteFactors.accepts_spec product.factors.deref values as ⟨accepted, haccepted⟩
    simp only [alloc.vec.Vec.deref, Slice.from_val] at haccepted
    have he : FiniteProductPlan.denotes product = P.pairs q := hc.family
    rw [Option.some.injEq, haccepted, ← he]
    constructor
    · intro h
      exact ⟨by simpa using h.length_eq, values.val, h, rfl⟩
    · rintro ⟨hwidth, bits, hb, hd⟩
      have hlength : bits.length = product.factors.val.length := by simpa using hb.length_eq
      rwa [RwLog.Optimized.FiniteProductPlan.decode_inj hlength hwidth hd] at hb

/-- A word observation is available exactly on a word report. -/
theorem classify_output_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (output : store.TermId) (term : GTerm) (hnm : Function.Injective nm)
    (ht : GroundAt nm complete.unfolding.arena output term)
    (hr : Room complete.unfolding.arena (2 * spineReads term)) :
    answer.Complete.classify_output complete output ⦃ result next =>
      (match complete.family with
      | .Words _ =>
        (result = some (.Classified true) ↔ (Term.sym "nil", term) ∈ P.pairs q) ∧
        (result = some .OutsideAlphabet ↔ ∀ word, WordAutomata.encode word ≠ term) ∧
        result ≠ some .InvalidTerm
      | .Recurrence _ | .BooleanProduct _ | .WordPairs _ => result = none) ∧
      CompleteAt nm names P q next ∧ next.family = complete.family ∧
      next.unfolding.definitions = complete.unfolding.definitions ∧
      next.unfolding.memo = complete.unfolding.memo ∧
      next.unfolding.arena.nodes.val = complete.unfolding.arena.nodes.val ∧
      next.unfolding.arena.ticks.val ≤ complete.unfolding.arena.ticks.val + 2 * spineReads term ⦄ := by
  obtain ⟨family, unfolding⟩ := complete
  cases family with
  | Recurrence _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr ⟨rfl, hc, rfl, rfl, rfl, rfl, by omega⟩
  | Words report =>
    unfold answer.Complete.classify_output eval.Unfolding.classify_word_output
    dsimp only
    step with WordGrammarNative.classify_output_spec report hc.family unfolding.arena output term hnm
      hc.unfolding.arena ht hr as ⟨observed, he, cost, hcost, hread⟩
    rcases observed with ⟨result, arena⟩
    change WP.spec (Std.bind (ok (result, { unfolding with arena := arena }))
      (fun pair => ok (some pair.1, (⟨.Words report, pair.2⟩ : answer.Complete)))) _
    simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
    have hExt := Extends.of_eq hread.nodes
    refine ⟨by simpa only [Option.some.injEq] using he,
      by simpa only [Option.some.injEq] using hread.outside_iff, ?_,
      ⟨⟨hread.inv, hc.unfolding.definitions.extends hExt, hc.unfolding.memo.extends hExt⟩, hc.family⟩,
      trivial, trivial, trivial, hread.nodes, ?_⟩
    · have hobs := hread.accepted
      change result = _ at hobs
      rw [hobs]
      generalize WordAutomata.classify _ term = expected
      cases expected <;> simp [WordAutomataSource.observed]
    · have hticks := hread.ticks
      change arena.ticks.val = _ at hticks
      rw [hticks]
      exact Nat.add_le_add_left hcost unfolding.arena.ticks.val

/-- A handle outside the retained arena has its own word observation. -/
theorem classify_invalid_handle_spec (complete : answer.Complete) (output : store.TermId)
    (hbad : complete.unfolding.arena.nodes.val.length ≤ output.val) :
    answer.Complete.classify_output complete output ⦃ result next =>
      (match complete.family with
      | .Words _ => result = some .InvalidTerm
      | .Recurrence _ | .BooleanProduct _ | .WordPairs _ => result = none) ∧ next = complete ⦄ := by
  obtain ⟨family, unfolding⟩ := complete
  cases family with
  | Recurrence _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | Words report =>
    unfold answer.Complete.classify_output eval.Unfolding.classify_word_output word_grammar.Report.classify_output
    dsimp only
    step with WordAutomataIntersection.classify_invalid_spec report.language report.alphabet
      unfolding.arena output hbad as ⟨observed, hresult, hnext⟩
    rcases observed with ⟨result, next⟩
    dsimp only at hresult hnext
    subst result next
    change WP.spec (Std.bind (ok (word_automata.SourceObservation.InvalidTerm, unfolding))
      (fun pair => ok (some pair.1, (⟨.Words report, pair.2⟩ : answer.Complete)))) _
    simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair, and_self]

/-- The same source answer is available directly from a binary word. -/
theorem accepts_word_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete) (word : Slice Bool) :
    answer.Complete.accepts_word complete word ⦃ accepted =>
      match complete.family with
      | .Words _ => accepted = some true ↔ (Term.sym "nil", WordAutomata.encode word.val) ∈ P.pairs q
      | .Recurrence _ | .BooleanProduct _ | .WordPairs _ => accepted = none ⦄ := by
  obtain ⟨family, _⟩ := complete
  cases family with
  | Recurrence _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr rfl
  | Words report =>
    unfold answer.Complete.accepts_word
    dsimp only
    step with WordGrammarNative.accepts_word_spec report hc.family word as ⟨accepted, haccepted⟩
    simpa only [Option.some.injEq] using haccepted

open RwLog.Optimized.Recurrence (Signature encode tryMembership)
open RecurrencePlan (signature model SummaryAt)

theorem accepts_numeric_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (left right : Usize) : answer.Complete.accepts_numeric complete left right ⦃ accepted =>
      match complete.family with
      | .Words _ | .BooleanProduct _ | .WordPairs _ => accepted = none
      | .Recurrence report =>
        accepted = some true ↔
          (encode (signature nm report.symbols) left.val, encode (signature nm report.symbols) right.val) ∈
            P.pairs q ⦄ := by
  obtain ⟨family, _⟩ := complete
  cases family with
  | Words _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr rfl
  | Recurrence report =>
    unfold answer.Complete.accepts_numeric
    dsimp only
    step with RecurrencePlan.contains_spec report left right as ⟨accepted, haccepted⟩
    rw [Option.some.injEq, haccepted, ProgramOf.pairs, SummaryAt.semAt hc.family P.sorts.interp]
    exact (model report).accepts_iff (signature nm report.symbols) left.val right.val

/-- Ground handles of the checked arena are decoded into source pair membership. -/
theorem contains_word_pair_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (hl : GroundAt nm complete.unfolding.arena left l) (hr : GroundAt nm complete.unfolding.arena right r)
    (hroom : Room complete.unfolding.arena (WordPair.containsBudget l r)) :
    answer.Complete.contains_word_pair complete left right ⦃ result next =>
      (match complete.family with
      | .WordPairs _ => ∃ accepted, result = some accepted ∧ (accepted = true ↔ (l, r) ∈ P.pairs q)
      | .Words _ | .Recurrence _ | .BooleanProduct _ => result = none) ∧
      CompleteAt nm names P q next ∧ next.family = complete.family ∧
      next.unfolding.definitions = complete.unfolding.definitions ∧
      next.unfolding.memo = complete.unfolding.memo ∧
      FiniteSource.ReadPost complete.unfolding.arena next.unfolding.arena (WordPair.containsBudget l r) ⦄ := by
  obtain ⟨family, unfolding⟩ := complete
  cases family with
  | Words _ | Recurrence _ | BooleanProduct _ =>
    exact (WP.spec_ok _).mpr ⟨rfl, hc, rfl, rfl, rfl, FiniteSource.ReadPost.refl _ hc.unfolding.arena _⟩
  | WordPairs report =>
    unfold answer.Complete.contains_word_pair eval.Unfolding.contains_word_pair
    dsimp only
    step with WordPairSource.contains_spec report unfolding.arena left right l r P q hc.family
      hc.unfolding.arena hnm hl hr hroom as ⟨observed, hread, he⟩
    rcases observed with ⟨result, arena⟩
    change WP.spec (Std.bind (ok (result, { unfolding with arena := arena }))
      (fun pair => ok (some pair.1, (⟨.WordPairs report, pair.2⟩ : answer.Complete)))) _
    simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
    have hext := Extends.of_eq hread.nodes
    exact ⟨⟨result, rfl, he⟩,
      ⟨⟨hread.inv, hc.unfolding.definitions.extends hext, hc.unfolding.memo.extends hext⟩, hc.family⟩,
      trivial, trivial, trivial, hread⟩

/-- Taking the owned family preserves its exact denotation and source arena. -/
theorem into_parts_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete) :
    answer.Complete.into_parts complete ⦃ family unfolding =>
      family = complete.family ∧ unfolding = complete.unfolding ∧
        FamilyAt nm P q family ∧ UnfoldingAt nm names P unfolding ⦄ := by
  unfold answer.Complete.into_parts
  exact (WP.spec_ok _).mpr ⟨rfl, rfl, hc.family, hc.unfolding⟩

/-- The report is exact independently of the capacity of an emptiness probe. -/
theorem is_empty_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete) (capacity : Usize) :
    answer.Complete.is_empty complete capacity ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ P.pairs q = ∅
      | .Err _ => True ⦄ := by
  obtain ⟨family, _⟩ := complete
  cases family with
  | Words report => exact WordGrammarNative.report_is_empty_spec report hc.family capacity
  | WordPairs report =>
    unfold answer.Complete.is_empty
    dsimp only
    step with WordPairSource.check_spec report capacity P q hc.family as ⟨result, hcheck⟩
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr trivial
    | Ok check => exact (WP.spec_ok _).mpr hcheck.2
  | Recurrence report =>
    unfold answer.Complete.is_empty
    rw [WP.spec_ok]
    change false = true ↔ P.pairs q = ∅
    rw [ProgramOf.pairs, SummaryAt.semAt hc.family P.sorts.interp]
    exact ⟨by simp, fun he => by
      have hm : (encode (signature nm report.symbols) 0, encode (signature nm report.symbols) 0) ∈
          (model report).pairs (signature nm report.symbols) := ⟨rfl, 0, by simp⟩
      rw [he] at hm
      exact False.elim hm⟩
  | BooleanProduct product =>
    unfold answer.Complete.is_empty finite_product_plan.Product.impl.factors
    simp only [bind_ok]
    step with FiniteFactors.is_empty_spec product.factors.deref as ⟨empty, hempty⟩
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hempty
    have he : FiniteProductPlan.denotes product = P.pairs q := hc.family
    rw [hempty, ← he]
    constructor
    · intro h
      ext pair
      refine ⟨fun ⟨bits, hbits, _⟩ => ?_, False.elim⟩
      have hsat := (RwLog.Optimized.FiniteFactors.isSat_iff_exists _).mpr ⟨bits, hbits⟩
      simp [hsat] at h
    · intro h
      cases hsat : RwLog.Optimized.FiniteFactors.isSat (product.factors.val.map FiniteFactors.decode)
      · rfl
      · obtain ⟨bits, hbits⟩ := (RwLog.Optimized.FiniteFactors.isSat_iff_exists _).mp hsat
        have hm : RwLog.Optimized.FiniteSource.decode product.factors.val.length bits ∈
            FiniteProductPlan.denotes product := ⟨bits, hbits, rfl⟩
        rw [h] at hm
        exact False.elim hm

/-- Checking original handles uses the source membership decision when a
capped numeral conversion succeeds. -/
theorem classify_recurrence_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (hnm : Function.Injective nm) (left right : store.TermId) (a b : GTerm)
    (ha : FinitePlan.GroundAt nm complete.unfolding.arena.nodes.val left.val a)
    (hb : FinitePlan.GroundAt nm complete.unfolding.arena.nodes.val right.val b)
    (limit : Usize) (hr : Room complete.unfolding.arena (RecurrencePlan.groundBudget limit)) :
    answer.Complete.classify_recurrence complete left right limit ⦃ result next =>
      (match complete.family, result with
      | .Words _, none | .BooleanProduct _, none | .WordPairs _, none => True
      | .Recurrence report, some (.Decided accepted) =>
        tryMembership (signature nm report.symbols) P q (a, b) = some accepted ∧
          (accepted = true ↔ (a, b) ∈ P.pairs q)
      | .Recurrence _, some .CapacityLimit => True
      | _, _ => False) ∧
      CompleteAt nm names P q next ∧ next.family = complete.family ∧
      next.unfolding.definitions = complete.unfolding.definitions ∧
      next.unfolding.memo = complete.unfolding.memo ∧
      next.unfolding.arena.nodes.val = complete.unfolding.arena.nodes.val ∧
      next.unfolding.arena.ticks.val ≤ complete.unfolding.arena.ticks.val + RecurrencePlan.groundBudget limit ⦄ := by
  obtain ⟨family, unfolding⟩ := complete
  cases family with
  | Words _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr ⟨trivial, hc, rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩
  | Recurrence report =>
    unfold answer.Complete.classify_recurrence eval.Unfolding.classify_recurrence_pair
    dsimp only
    step with RecurrencePlan.contains_ground_source_spec hnm report unfolding.arena left right limit a b
      P q P.sorts.interp hc.unfolding.arena hc.family ha hb hr as ⟨pair, hread, hdecision⟩
    obtain ⟨result, arena⟩ := pair
    change WP.spec (Std.bind (ok (result, { unfolding with arena := arena }))
      (fun pair => ok (some pair.1, (⟨.Recurrence report, pair.2⟩ : answer.Complete)))) _
    simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨?_, ⟨⟨hread.inv, hc.unfolding.definitions.extends hread.extends,
      hc.unfolding.memo.extends hread.extends⟩, hc.family⟩, trivial, trivial, trivial, hread.nodes, hread.ticks⟩
    cases result <;> exact hdecision

/-- Rendering one accepted member extends the original snapshot and keeps
the compact report exact. A refusal keeps the original snapshot available. -/
theorem materialize_recurrence_spec (complete : answer.Complete) (hc : CompleteAt nm names P q complete)
    (right limit : Usize) (hr : Room complete.unfolding.arena (limit.val + 2)) :
    answer.Complete.materialize_recurrence complete right limit ⦃ result next =>
      CompleteAt nm names P q next ∧ next.family = complete.family ∧
      next.unfolding.definitions = complete.unfolding.definitions ∧
      next.unfolding.memo = complete.unfolding.memo ∧
      Extends complete.unfolding.arena next.unfolding.arena ∧
      match complete.family, result with
      | .Words _, none | .BooleanProduct _, none | .WordPairs _, none => next.unfolding.arena = complete.unfolding.arena
      | .Recurrence report, some (.Pair first last) =>
        let sig := signature nm report.symbols
        (encode sig 0, encode sig right.val) ∈ P.pairs q ∧ right.val ≤ limit.val ∧
          next.unfolding.arena.ticks.val = complete.unfolding.arena.ticks.val + right.val + 2 ∧
          FinitePlan.GroundAt nm next.unfolding.arena.nodes.val first.val (encode sig 0) ∧
          FinitePlan.GroundAt nm next.unfolding.arena.nodes.val last.val (encode sig right.val)
      | .Recurrence report, some .Outside =>
        let sig := signature nm report.symbols
        next.unfolding.arena = complete.unfolding.arena ∧
          (encode sig 0, encode sig right.val) ∉ P.pairs q
      | .Recurrence report, some .CapacityLimit =>
        let sig := signature nm report.symbols
        next.unfolding.arena = complete.unfolding.arena ∧ limit.val < right.val ∧
          (encode sig 0, encode sig right.val) ∈ P.pairs q
      | _, _ => False ⦄ := by
  obtain ⟨family, unfolding⟩ := complete
  cases family with
  | Words _ | BooleanProduct _ | WordPairs _ => exact (WP.spec_ok _).mpr ⟨hc, rfl, rfl, rfl, Extends.refl _, rfl⟩
  | Recurrence report =>
    unfold answer.Complete.materialize_recurrence eval.Unfolding.materialize_recurrence_pair
    dsimp only
    step with RecurrencePlan.materialize_spec (nm := nm) report unfolding.arena right limit hc.unfolding.arena hr
      as ⟨pair, hm⟩
    obtain ⟨result, arena⟩ := pair
    change WP.spec (Std.bind (ok (result, { unfolding with arena := arena }))
      (fun pair => ok (some pair.1, (⟨.Recurrence report, pair.2⟩ : answer.Complete)))) _
    simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
    have heq : P.pairs q = (model report).pairs (signature nm report.symbols) :=
      SummaryAt.semAt hc.family P.sorts.interp
    cases result with
    | Pair first last =>
      obtain ⟨hi, he, hlimit, hmember, ht, hfirst, hlast⟩ := hm
      exact ⟨⟨⟨hi, hc.unfolding.definitions.extends he, hc.unfolding.memo.extends he⟩, hc.family⟩,
        trivial, trivial, trivial, he, by rwa [heq], hlimit, ht, hfirst, hlast⟩
    | Outside =>
      obtain ⟨rfl, hno⟩ := hm
      exact ⟨hc, trivial, trivial, trivial, Extends.refl _, rfl, by rwa [heq]⟩
    | CapacityLimit =>
      obtain ⟨rfl, hlimit, hmember⟩ := hm
      exact ⟨hc, trivial, trivial, trivial, Extends.refl _, rfl, hlimit, by rwa [heq]⟩

end RwLogVerified.AnswerEntry
