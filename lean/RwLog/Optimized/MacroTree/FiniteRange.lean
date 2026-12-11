import RwLog.Optimized.MacroTree.Lookahead
import RwLog.Optimized.MsoTree.Equivalence
import RwLog.Optimized.TreeAutomata.FiniteTerm

/-! Check exact transducer equivalence when the outputs have a finite ground cover. -/

namespace RwLog.Optimized.MacroTree

open MsoTree (FiniteMachine)

variable {Label : Type} {arity : Label → Nat} {states params : Nat}

structure RegularPreimages (arity : Label → Nat) where
  domain : FiniteMachine arity
  output : Tree arity → GTerm
  preimage : List GTerm → FiniteMachine arity
  correct : ∀ terms input, (preimage terms).accepts input = true ↔ domain.accepts input = true ∧ output input ∈ terms

namespace RegularPreimages

def ofMachine (machine : Machine arity states params) (domain : FiniteMachine arity)
    (initial : Fin params → GTerm) : RegularPreimages arity where
  domain := domain
  output input := machine.evaluate input machine.start initial
  preimage terms := domain.meet (FiniteMachine.of (machine.preimage (TreeAutomata.FiniteTerm.machine terms) initial))
  correct terms input := by
    rw [FiniteMachine.accepts_meet, Bool.and_eq_true, FiniteMachine.accepts_of, machine.preimage_accepts,
      TreeAutomata.FiniteTerm.accepts_exact]

def ofLookahead {Look : Type} [Fintype Look] [DecidableEq Look]
    (machine : LookaheadMachine arity Look states params) (domain : FiniteMachine arity)
    (initial : Fin params → GTerm) : RegularPreimages arity where
  domain := domain
  output input := machine.evaluate input machine.start initial
  preimage terms := domain.meet (FiniteMachine.of (machine.preimage (TreeAutomata.FiniteTerm.machine terms) initial))
  correct terms input := by
    rw [FiniteMachine.accepts_meet, Bool.and_eq_true, FiniteMachine.accepts_of, machine.preimage_accepts,
      TreeAutomata.FiniteTerm.accepts_exact]

def evaluate (machine : RegularPreimages arity) (input : Tree arity) : Option GTerm :=
  if machine.domain.accepts input then some (machine.output input) else none

@[simp] theorem evaluate_isSome (machine : RegularPreimages arity) (input : Tree arity) :
    (machine.evaluate input).isSome = machine.domain.accepts input := by
  cases found : machine.domain.accepts input <;> simp [evaluate, found]

theorem preimage_singleton (machine : RegularPreimages arity) (input : Tree arity) (output : GTerm) :
    (machine.preimage [output]).accepts input = true ↔ machine.evaluate input = some output := by
  rw [machine.correct]
  cases found : machine.domain.accepts input <;> simp [evaluate, found]

def covers [Fintype Label] (machine : RegularPreimages arity) (outputs : List GTerm) : Bool :=
  machine.domain.isSubset (machine.preimage outputs)

theorem covers_exact [Fintype Label] (machine : RegularPreimages arity) (outputs : List GTerm) :
    machine.covers outputs = true ↔ ∀ input, machine.domain.accepts input = true → machine.output input ∈ outputs := by
  rw [covers, FiniteMachine.isSubset_exact]
  simp only [machine.correct]
  exact ⟨fun all input seen => (all input seen).2, fun all input seen => ⟨seen, all input seen⟩⟩

/-- A missing result means the proposed output list does not cover either transduction. -/
def tryEquivalent [Fintype Label] (left right : RegularPreimages arity) (outputs : List GTerm) : Option Bool :=
  if left.covers outputs && right.covers outputs then
    some (left.domain.sameLanguage right.domain && outputs.all fun term =>
      (left.preimage [term]).sameLanguage (right.preimage [term]))
  else none

theorem tryEquivalent_decides [Fintype Label] (left right : RegularPreimages arity) (outputs : List GTerm) :
    (left.tryEquivalent right outputs).isSome = true ↔
      (∀ input, left.domain.accepts input = true → left.output input ∈ outputs) ∧
      (∀ input, right.domain.accepts input = true → right.output input ∈ outputs) := by
  rw [← left.covers_exact outputs, ← right.covers_exact outputs, ← Bool.and_eq_true, tryEquivalent]
  cases (left.covers outputs && right.covers outputs) <;> rfl

theorem tryEquivalent_exact [Fintype Label] (left right : RegularPreimages arity) (outputs : List GTerm)
    {decision : Bool} (checked : left.tryEquivalent right outputs = some decision) :
    decision = true ↔ ∀ input, left.evaluate input = right.evaluate input := by
  unfold tryEquivalent at checked
  split at checked
  next covered =>
    rw [Bool.and_eq_true] at covered
    rw [← Option.some.inj checked, Bool.and_eq_true, left.domain.sameLanguage_exact, List.all_eq_true]
    constructor
    · rintro ⟨domains, sameOutputs⟩ input
      have domainSame := domains input
      cases admitted : left.domain.accepts input with
      | false => simp [evaluate, admitted, ← domainSame]
      | true =>
        have inList := (left.covers_exact outputs).mp covered.1 input admitted
        have one : (left.preimage [left.output input]).accepts input = true :=
          (left.preimage_singleton input _).mpr (by simp [evaluate, admitted])
        have both := ((left.preimage [left.output input]).sameLanguage_exact (right.preimage [left.output input])).mp
          (sameOutputs (left.output input) inList) input
        have rightValue := (right.preimage_singleton input _).mp (both ▸ one)
        simpa only [evaluate, admitted, ↓reduceIte] using rightValue.symm
    · intro equal
      constructor
      · intro input
        rw [← left.evaluate_isSome input, equal, right.evaluate_isSome]
      · intro term _
        apply (FiniteMachine.sameLanguage_exact _ _).mpr
        intro input
        rw [Bool.eq_iff_iff, left.preimage_singleton, right.preimage_singleton, equal]
  next => contradiction

end RegularPreimages

private def oneLeaf : FiniteMachine (fun _ : Unit => 0) :=
  FiniteMachine.of ({ transition := fun _ _ => (), accepting := fun _ => true } : BottomUp (fun _ : Unit => 0) Unit)

private def constantOutput (label : Sym) : RegularPreimages (fun _ : Unit => 0) :=
  RegularPreimages.ofMachine ({ start := (0 : Fin 1), rule := fun _ _ => .sym label } : Machine (fun _ : Unit => 0) 1 0)
    oneLeaf Fin.elim0

#guard (constantOutput "a").tryEquivalent (constantOutput "a") [.sym "a"] == some true
#guard (constantOutput "a").tryEquivalent (constantOutput "b") [.sym "a", .sym "b"] == some false
#guard ((constantOutput "a").tryEquivalent (constantOutput "b") [.sym "a"]).isNone

end RwLog.Optimized.MacroTree
