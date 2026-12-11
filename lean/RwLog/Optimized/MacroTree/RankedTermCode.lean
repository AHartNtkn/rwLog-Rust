import RwLog.Optimized.MacroTree.RankedTermAutomaton

/-! Executable finite state numbering for ranked source-term automata. -/

namespace RwLog.Optimized.MacroTree.Separated.Alphabet

variable {count : Nat} {State : Type}

/-- A repeatable finite enumeration used to index parameter valuations. -/
structure StateCodes (State : Type) where
  entries : List State
  complete : ∀ state, state ∈ entries

namespace StateCodes

variable (codes : StateCodes State)

def index [DecidableEq State] (state : State) : Fin codes.entries.length :=
  ⟨codes.entries.idxOf state, List.idxOf_lt_length_of_mem (codes.complete state)⟩

def value (i : Fin codes.entries.length) : State := codes.entries.get i

@[simp] theorem value_index [DecidableEq State] (state : State) : codes.value (codes.index state) = state := by
  exact List.getElem_idxOf (codes.index state).isLt

def automaton [DecidableEq State] (machine : TreeAutomata.Automaton State) :
    TreeAutomata.Automaton (Fin codes.entries.length) where
  tracked := machine.tracked
  atom name := codes.index (machine.atom name)
  apply left right := codes.index (machine.apply (codes.value left) (codes.value right))
  accepting state := machine.accepting (codes.value state)

private theorem automaton_symbol [DecidableEq State] (machine : TreeAutomata.Automaton State) (symbol : Sym) :
    (codes.automaton machine).symbol symbol = codes.index (machine.symbol symbol) := rfl

theorem automaton_run [DecidableEq State] (machine : TreeAutomata.Automaton State) (term : GTerm) :
    (codes.automaton machine).run term = codes.index (machine.run term) := by
  induction term with
  | var impossible => exact impossible.elim
  | sym name => exact codes.automaton_symbol machine name
  | app left right first second =>
    change codes.index (machine.apply (codes.value ((codes.automaton machine).run left))
      (codes.value ((codes.automaton machine).run right))) = codes.index (machine.apply (machine.run left) (machine.run right))
    rw [first, second, value_index, value_index]

theorem automaton_accepts [DecidableEq State] (machine : TreeAutomata.Automaton State) (term : GTerm) :
    (codes.automaton machine).accepts term = machine.accepts term := by
  change machine.accepting (codes.value ((codes.automaton machine).run term)) = _
  rw [codes.automaton_run, value_index]
  rfl

end StateCodes

private def vectors (entries : List State) : (n : Nat) → List (Fin n → State)
  | 0 => [Fin.elim0]
  | n + 1 => entries.flatMap fun first => (vectors entries n).map fun rest => Fin.cons first rest

private theorem vectors_length (entries : List State) (n : Nat) : (vectors entries n).length = entries.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp only [vectors, List.length_flatMap, List.length_map, ih, List.map_const', List.sum_replicate_nat, Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem vectors_complete (codes : StateCodes State) (n : Nat) (f : Fin n → State) : f ∈ vectors codes.entries n := by
  induction n with
  | zero =>
    simp only [vectors, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    change f ∈ codes.entries.flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨f 0, codes.complete _, List.mem_map.mpr ⟨Fin.tail f, ih _, ?_⟩⟩
    exact Fin.cons_self_tail f

def StateCodes.product {Other : Type} (first : StateCodes State) (second : StateCodes Other) : StateCodes (State × Other) where
  entries := first.entries.flatMap fun left => second.entries.map fun right => (left, right)
  complete pair := List.mem_flatMap.mpr ⟨pair.1, first.complete _, List.mem_map.mpr ⟨pair.2, second.complete _, rfl⟩⟩

def StateCodes.vector (codes : StateCodes State) (n : Nat) : StateCodes (Vector State n) where
  entries := (vectors codes.entries n).map Vector.ofFn
  complete state := List.mem_map.mpr ⟨state.get, vectors_complete codes n state.get, Vector.ofFn_getElem⟩

def termStateCodes (alphabet : Alphabet count) (codes : StateCodes State) : StateCodes (alphabet.TermState State) where
  entries := none :: (List.finRange count).flatMap fun label =>
    (List.finRange (alphabet.arity label + 1)).flatMap fun used =>
      (vectors codes.entries used.val).map fun args => some ⟨label, used, args⟩
  complete state := by
    cases state with
    | none => exact List.mem_cons_self
    | some state =>
      obtain ⟨label, used, args⟩ := state
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨label, List.mem_finRange _, List.mem_flatMap.mpr ⟨used, List.mem_finRange _, List.mem_map.mpr ?_⟩⟩
      exact ⟨args, vectors_complete codes _ _, rfl⟩

def finCodes (width : Nat) : StateCodes (Fin width) where
  entries := List.finRange width
  complete := List.mem_finRange

abbrev rankedWidth (alphabet : Alphabet count) (codes : StateCodes State) : Nat :=
  (alphabet.termStateCodes codes).entries.length

/-- One reject state plus each partially applied constructor and its state vector. -/
theorem rankedWidth_exact (alphabet : Alphabet count) (codes : StateCodes State) :
    alphabet.rankedWidth codes = 1 + ((List.finRange count).map fun label =>
      ((List.finRange (alphabet.arity label + 1)).map fun used => codes.entries.length ^ used.val).sum).sum := by
  simp only [rankedWidth, termStateCodes, List.length_cons, List.length_flatMap, List.length_map, vectors_length]
  exact Nat.add_comm _ _

private instance decidableTermState (alphabet : Alphabet count) [DecidableEq State] : DecidableEq (alphabet.TermState State) := by
  unfold TermState Pending
  infer_instance

/-- Use a finite ranked recognizer directly as the output automaton of a macro-tree rule set. -/
def codedTermAutomaton (alphabet : Alphabet count) [DecidableEq State] (codes : StateCodes State)
    (machine : BottomUp alphabet.arity State) : TreeAutomata.Automaton (Fin (alphabet.rankedWidth codes)) :=
  (alphabet.termStateCodes codes).automaton (alphabet.termAutomaton machine)

theorem codedTermAutomaton_accepts_exact (alphabet : Alphabet count) [DecidableEq State] (codes : StateCodes State)
    (distinct : Function.Injective alphabet.symbol) (machine : BottomUp alphabet.arity State) (term : GTerm) :
    (alphabet.codedTermAutomaton codes machine).accepts term = true ↔
    ∃ tree : Tree alphabet.arity, term = tree.encode alphabet.symbol ∧ machine.accepts tree = true := by
  rw [codedTermAutomaton, StateCodes.automaton_accepts, termAutomaton_accepts_exact alphabet distinct]

end RwLog.Optimized.MacroTree.Separated.Alphabet
