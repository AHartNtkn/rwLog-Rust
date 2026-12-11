import RwLogVerified.TreeAutomataReach
import RwLogVerified.SortRegularAutomata

/-!
# Reachable source sort states

Native discovery uses the validated ordered declaration table. Its exact
frontier includes every reachable conjunction of declared memberships.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core

namespace RwLogVerified.SortReachable

open TreeAutomataNative (Machine model ReachabilityAt ReachableContents reachable_states_spec)
open SortMutualAutomata (Decl Candidate TableOf decoded Admits)
open SortRegularAutomata (CommonColumn TableChecks)
open SortDecision (symbol)

variable {nm : Option Nat → Sym}

def FrontierAt (nm : Option Nat → Sym) (sorts : List Decl) (candidate : Candidate)
    (common : List CommonColumn) (anchor : U32) (arity seed pairs : Nat) :
    core.result.Result (Machine × tree_automata.Reachability) sort_automata.CheckError → Prop
  | .Err _ => True
  | .Ok (machine, frontier) => ∃ largest, machine = TableOf candidate ∧
      ∃ source : TableChecks sorts candidate common anchor arity largest,
        ReachabilityAt nm (TableOf candidate) source.valid seed pairs frontier

/-- The returned machine checks the actual source declarations. When the
frontier fits the budgets, it reports all productive states of that machine. -/
theorem discover_spec (hnm : Function.Injective nm) (sorts : Slice Decl) (anchor : U32)
    (candidate : Candidate) (common : Slice CommonColumn) (limits : sort_regular_automata.Limits)
    (seedLimit pairLimit : Usize) :
    sort_regular_automata.discover sorts anchor candidate common limits seedLimit pairLimit ⦃ result =>
      FrontierAt nm sorts.val candidate common.val anchor limits.arity.val seedLimit.val pairLimit.val result ⦄ := by
  unfold sort_regular_automata.discover
  step with SortRegularAutomata.check_spec sorts anchor candidate common limits as ⟨result, hcheck⟩
  cases result with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      _ (core.convert.FromSame sort_automata.CheckError) reason reason rfl) ?_
    rintro _ rfl
    trivial
  | Ok machine =>
    obtain ⟨largest, rfl, _, _, _, _, source⟩ := hcheck
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with reachable_states_spec hnm (TableOf candidate) source.valid seedLimit pairLimit
      as ⟨frontier, hfrontier⟩
    exact ⟨largest, rfl, source, hfrontier⟩

/-- Any finite conjunction of named source sorts has a ground witness exactly
when a reported productive state satisfies all its membership bits. -/
theorem conjunction_nonempty_iff (hnm : Function.Injective nm) (sorts : Slice Decl)
    (candidate : Candidate) (common : List CommonColumn) {anchor : U32} {arity largest : Nat}
    (source : TableChecks sorts.val candidate common anchor arity largest) (states : List Usize)
    (frontier : ReachableContents nm (TableOf candidate) source.valid states) (keys : List U32) :
    (∃ code ∈ states, ∀ key ∈ keys, Admits sorts.val candidate.columns.val key code.val) ↔
      ∃ term : GTerm, ∀ key ∈ keys, (decoded nm sorts.val).Mem (symbol nm key) term := by
  let machine := TableOf candidate
  have admits_iff (term : GTerm) (key : U32) :
      Admits sorts.val candidate.columns.val key ((model nm machine source.valid).run term).val ↔
        (decoded nm sorts.val).Mem (symbol nm key) term :=
    SortRegularAutomata.admits_exact hnm sorts candidate common source.columnsWidth source.columns key term
      (source.width.symm ▸ ((model nm machine source.valid).run term).isLt)
      (SortRegularAutomata.encoded_run hnm sorts candidate common source term)
  constructor
  · rintro ⟨code, hmem, hkey⟩
    obtain ⟨term, he⟩ := frontier.known.2 code hmem
    exact ⟨term, fun key hk => (admits_iff term key).mp (he ▸ hkey key hk)⟩
  · rintro ⟨term, hkey⟩
    let state := (model nm machine source.valid).run term
    obtain ⟨code, hmem, he⟩ := (frontier.exact state).mpr ((RwLog.Optimized.TreeAutomata.Automaton.mem_reachable _ _).mpr ⟨term, rfl⟩)
    exact ⟨code, hmem, fun key hk => he.symm ▸ (admits_iff term key).mpr (hkey key hk)⟩

end RwLogVerified.SortReachable
