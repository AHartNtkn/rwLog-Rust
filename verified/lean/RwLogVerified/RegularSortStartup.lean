import RwLog.Optimized.RegularSorts
import RwLogVerified.SearchOptimized

/-!
# Checked sort evidence for the native evaluator

A positive finite automaton check supplies the sort hypothesis of the
native startup theorem. The native validator then checks the definitions
and spans in the same fixed interpretation.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified

open SourceValidation (DenseProgramAt)
open OptimizationPlan (BooleanAt WordsAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The executable prefix retains the source well-formedness and pinned
observation contracts when supplied with a verified sort check. -/
theorem checkedOptimizedSearch_regularSorts_spec (hnm : Function.Injective nm)
    {P : Program} {q : Rel} {stateCap subsetCap : Nat}
    (session : eval.Unfolding) (query : eval.Expr) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat)
    (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q)
    (hcheck : RegularSorts.tryWellFormed P.sorts stateCap subsetCap = some true)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedOptimizedBudget (nm none) P q session.arena sorts config fuel)) :
    checkedOptimizedSearch (nm none) P q session query sorts config fuel
      ⦃ CheckedPrefixCorrect nm names P q query session fuel ⦄ :=
  checkedOptimizedSearch_spec hnm session query sorts config fuel hs hd hq
    (RegularSorts.tryWellFormed_accepts hcheck) hb hw hdepth hr

end RwLogVerified
