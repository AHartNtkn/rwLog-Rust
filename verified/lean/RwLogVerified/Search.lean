import RwLogVerified.CheckedEvaluation
import RwLogVerified.ProductivityInfer

/-!
# One step of the extracted search driver

Every returned variant carries the current depth's answer observation. Only
the complete variant claims the full source relation. An open maximum depth
still returns its current answers and is visibly a depth limit.
-/

open Aeneas Aeneas.Std Result

namespace rwlog_core.search.SearchStep

/-- The source depth whose answers are being emitted. -/
def depth : search.SearchStep → Usize
  | .Emitted d _ _ | .Complete d _ _ | .DepthLimit d _ _ => d

/-- The answer list emitted at the reported depth. -/
def answers : search.SearchStep → eval.Answers
  | .Emitted _ a _ | .Complete _ a _ | .DepthLimit _ a _ => a

/-- The arena and caches in which the emitted answers are interpreted. -/
def unfolding : search.SearchStep → eval.Unfolding
  | .Emitted _ _ next => next.unfolding
  | .Complete _ _ session | .DepthLimit _ _ session => session

/-- Only the successful final report asserts global completion. -/
def isComplete : search.SearchStep → Prop
  | .Complete .. => True
  | .Emitted .. | .DepthLimit .. => False

/-- Open rounds below the representable limit can be resumed. -/
def next : search.SearchStep → Option search.Search
  | .Emitted _ _ continuation => some continuation
  | .Complete .. | .DepthLimit .. => none

/-- All three outcomes publish answers in their returned arena. -/
def pairs (nm : Option Nat → RwLog.Sym) (P : RwLog.Program) (result : search.SearchStep) : RwLog.PRel :=
  RwLogVerified.rustAnswerPairs nm result.unfolding.arena P.sorts.interp result.answers

end rwlog_core.search.SearchStep

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The search cursor fixes a represented source query and keeps the
productivity assignment inferred for its immutable definitions. -/
structure SearchAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (state : search.Search) : Prop where
  unfolding : UnfoldingAt nm names P state.unfolding
  query : ExprAt nm names state.unfolding.arena state.query q
  flagsUpper : Productivity.Upper P (liftFlags names state.flags.slice)
  flagsLength : state.flags.val.length = state.unfolding.definitions.val.length

/-- Resuming advances exactly one depth and preserves the fixed query and
default flags. An open terminal outcome has reached the representable limit. -/
def SearchStepStatus (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (state : search.Search) : search.SearchStep → Prop
  | .Emitted _ _ next =>
      SearchAt nm names P q next ∧
      next.query = state.query ∧ next.flags = state.flags ∧
      next.depth.val = state.depth.val + 1 ∧ state.depth.val < Usize.max
  | .Complete .. => True
  | .DepthLimit .. => state.depth.val = Usize.max

/-- One concrete Rust step refines the reference observation and preserves
all previously justified arena and memo entries. -/
structure SearchObservation (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (state : search.Search) (result : search.SearchStep) : Prop where
  depth : result.depth = state.depth
  unfolding : UnfoldingAt nm names P result.unfolding
  definitions : result.unfolding.definitions = state.unfolding.definitions
  arenaExtends : Extends state.unfolding.arena result.unfolding.arena
  memo : MemoGrows state.unfolding.definitions.val.length state.depth.val
    state.unfolding.memo result.unfolding.memo
  ticks : result.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val +
    roundBudget (nm none) P state.depth.val q
  pairs_eq : result.pairs nm P = Answer.pairs P.sorts.interp (Naive.round P state.depth.val q).1
  sound : result.pairs nm P ⊆ P.pairs q
  final_eq : result.isComplete → result.pairs nm P = P.pairs q
  closes : (Naive.round P state.depth.val q).2 = true → result.isComplete
  status : SearchStepStatus nm names P q state result

namespace SearchObservation

variable {P : Program} {q : Rel} {state next : search.Search} {result : search.SearchStep}

theorem next_status (h : SearchObservation nm names P q state result) (hnext : result.next = some next) :
    SearchAt nm names P q next ∧ next.query = state.query ∧ next.flags = state.flags ∧
      next.depth.val = state.depth.val + 1 ∧ state.depth.val < Usize.max := by
  cases result with
  | Emitted d a k =>
    simp only [search.SearchStep.next, Option.some.injEq] at hnext
    subst k
    exact h.status
  | Complete d a s | DepthLimit d a s => simp [search.SearchStep.next] at hnext

theorem next_at (h : SearchObservation nm names P q state result) (hnext : result.next = some next) :
    SearchAt nm names P q next :=
  (h.next_status hnext).1

theorem next_depth (h : SearchObservation nm names P q state result) (hnext : result.next = some next) :
    next.depth.val = state.depth.val + 1 :=
  (h.next_status hnext).2.2.2.1

theorem depth_limit_of_next_none (h : SearchObservation nm names P q state result)
    (hnext : result.next = none) (hopen : ¬ result.isComplete) :
    state.depth.val = Usize.max := by
  cases result with
  | Emitted d a k => simp [search.SearchStep.next] at hnext
  | Complete d a s => exact False.elim (hopen trivial)
  | DepthLimit d a s => exact h.status

end SearchObservation

/-- A new cursor begins at reference depth zero with a checked upper
assignment from the executable productivity pass. -/
theorem search_new_spec (hnames : Function.Injective names) (session : eval.Unfolding)
    (P : Program) (q : Rel) (e : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q) :
    search.Search.new session e ⦃ state =>
      SearchAt nm names P q state ∧
      state.unfolding = session ∧ state.query = e ∧ state.depth.val = 0 ⦄ := by
  rw [search.Search.new, eval.Unfolding.infer_productivity]
  step with infer_productivity_spec hnames hs.definitions as ⟨flags, hlen, hup⟩
  constructor
  · refine ⟨hs, hq, hup, ?_⟩
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlen
  · scalar_tac

theorem finish_round_transition_spec {P : Program} {q : Rel} (state : search.Search)
    (session : eval.Unfolding) (answers : eval.Answers) (closed : Bool)
    (hstate : SearchAt nm names P q state)
    (hs : UnfoldingAt nm names P session)
    (hdefs : session.definitions = state.unfolding.definitions)
    (he : Extends state.unfolding.arena session.arena) :
    search.finish_round session state.query state.depth state.flags answers closed
      ⦃ result => result.depth = state.depth ∧ result.unfolding = session ∧
        result.answers = answers ∧ (result.isComplete ↔ closed = true) ∧
        SearchStepStatus nm names P q state result ⦄ := by
  rw [search.finish_round]
  cases closed with
  | true =>
    simp only [ite_true, WP.spec_ok]
    exact ⟨rfl, rfl, rfl, Iff.rfl, trivial⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hmax
      rw [WP.spec_ok]
      have hdepth : state.depth.val = Usize.max := by scalar_tac
      exact ⟨rfl, rfl, rfl, Iff.rfl, hdepth⟩
    · have hlt : state.depth.val < Usize.max := by scalar_tac
      step with Usize.add_spec (x := state.depth) (y := 1#usize) (by scalar_tac) as ⟨nextDepth, hd⟩
      have nextAt : SearchAt nm names P q ⟨session, state.query, nextDepth, state.flags⟩ :=
        ⟨hs, hstate.query.extends he, hstate.flagsUpper, by
          show state.flags.val.length = session.definitions.val.length
          rw [hdefs]
          exact hstate.flagsLength⟩
      exact ⟨rfl, rfl, rfl, Iff.rfl,
        ⟨nextAt, rfl, rfl, by scalar_tac, hlt⟩⟩

private theorem finish_round_spec {P : Program} {q : Rel} (state : search.Search)
    (session : eval.Unfolding) (answers : eval.Answers) (closed : Bool)
    (hstate : SearchAt nm names P q state)
    (hs : UnfoldingAt nm names P session)
    (hdefs : session.definitions = state.unfolding.definitions)
    (he : Extends state.unfolding.arena session.arena)
    (hm : MemoGrows state.unfolding.definitions.val.length state.depth.val
      state.unfolding.memo session.memo)
    (ht : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val +
      roundBudget (nm none) P state.depth.val q)
    (hpairs : rustAnswerPairs nm session.arena P.sorts.interp answers =
      Answer.pairs P.sorts.interp (Naive.round P state.depth.val q).1)
    (hsound : rustAnswerPairs nm session.arena P.sorts.interp answers ⊆ P.pairs q)
    (hfinal : closed = true → rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q)
    (hclosed : (Naive.round P state.depth.val q).2 = true → closed = true) :
    search.finish_round session state.query state.depth state.flags answers closed
      ⦃ result => SearchObservation nm names P q state result ⦄ := by
  refine WP.spec_mono (finish_round_transition_spec state session answers closed hstate hs hdefs he) ?_
  rintro result ⟨hd, hu, ha, hc, hstatus⟩
  have hp : result.pairs nm P = rustAnswerPairs nm session.arena P.sorts.interp answers := by
    simp only [search.SearchStep.pairs, hu, ha]
  rw [← hu] at hs hdefs he hm ht
  refine ⟨hd, hs, hdefs, he, hm, ht, hp.trans hpairs, hp.symm ▸ hsound, ?_, ?_, hstatus⟩
  · exact fun hr => hp.trans (hfinal (hc.mp hr))
  · exact fun hr => hc.mpr (hclosed hr)

private theorem search_with_flags_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (state : search.Search) (P : Program) (q : Rel) (flags : Slice Bool)
    (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena (roundBudget (nm none) P state.depth.val q)) :
    (do
      let ((answers, closed), session) ←
        eval.Unfolding.evaluate_certified state.unfolding state.depth state.query flags
      search.finish_round session state.query state.depth state.flags answers closed)
      ⦃ result => SearchObservation nm names P q state result ⦄ := by
  have hobs := unfolding_evaluate_certified_observation hnm hnames state.unfolding P state.depth
    q state.query flags hs.unfolding hs.query hroom
  have hclosed : eval.Unfolding.evaluate_certified state.unfolding state.depth state.query flags
      ⦃ result _ => (Naive.round P state.depth.val q).2 = true → result.2 = true ⦄ := by
    by_cases h : (Naive.round P state.depth.val q).2 = true
    · refine WP.spec_mono (unfolding_evaluate_certified_preserves_closed hnm hnames
        state.unfolding P state.depth q state.query flags hs.unfolding hs.query hroom h) ?_
      rintro ⟨_, _⟩ hc _
      exact hc
    · refine WP.spec_mono hobs ?_
      rintro ⟨_, _⟩ _ hc
      exact False.elim (h hc)
  step with WP.spec_and hobs hclosed as
    ⟨answers, closed, session, hs', hdefs, he, hm, ht, hpairs, hsound, hfinal, hcl⟩
  exact finish_round_spec state session answers closed hs hs' hdefs he hm ht hpairs hsound hfinal hcl

/-- The default Rust transition preserves a closed reference round and may
establish an earlier exact completion from the inferred upper assignment. -/
theorem search_advance_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (state : search.Search) (P : Program) (q : Rel)
    (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena (roundBudget (nm none) P state.depth.val q)) :
    search.Search.advance state ⦃ result => SearchObservation nm names P q state result ⦄ := by
  rw [search.Search.advance]
  exact search_with_flags_spec hnm hnames state P q state.flags.deref hs hroom

/-- A caller-supplied certificate is checked for this transition, while any
returned continuation retains the original default flags. -/
theorem search_advance_certified_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (state : search.Search) (P : Program) (q : Rel) (flags : Slice Bool)
    (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena (roundBudget (nm none) P state.depth.val q)) :
    search.Search.advance_certified state flags ⦃ result => SearchObservation nm names P q state result ⦄ := by
  rw [search.Search.advance_certified]
  exact search_with_flags_spec hnm hnames state P q flags hs hroom

theorem search_into_unfolding_spec (state : search.Search) :
    search.Search.into_unfolding state ⦃ result => result = state.unfolding ⦄ := by
  rw [search.Search.into_unfolding, WP.spec_ok]

end RwLogVerified
