import RwLog.Optimized.MacroTree.RankedCodec

/-! A binary source-term automaton for a ranked bottom-up automaton. -/

namespace RwLog.Optimized.MacroTree.Separated.Alphabet

variable {count : Nat} {State : Type}

/-- A partially applied constructor remembers the states of the arguments it has read. -/
abbrev Pending (alphabet : Alphabet count) (State : Type) :=
  Σ label : Fin count, Σ used : Fin (alphabet.arity label + 1), Fin used.val → State

abbrev TermState (alphabet : Alphabet count) (State : Type) := Option (alphabet.Pending State)

private def finish {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State)
    (state : alphabet.TermState State) : Option State := do
  let ⟨label, used, args⟩ ← state
  if full : used.val = alphabet.arity label then
    some (machine.transition label (fun i => args (i.cast full.symm)))
  else none

private def extend {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State)
    (head argument : alphabet.TermState State) : alphabet.TermState State :=
  match head, finish machine argument with
  | some ⟨label, used, args⟩, some arg =>
    if space : used.val < alphabet.arity label then
      some ⟨label, ⟨used.val + 1, by omega⟩, Fin.snoc args arg⟩
    else none
  | _, _ => none

private def start (alphabet : Alphabet count) (symbol : Sym) : alphabet.TermState State :=
  (alphabet.labelFor symbol).map (fun label => ⟨label, ⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)

private def knownSymbols (alphabet : Alphabet count) : Finset Sym :=
  Finset.univ.image alphabet.symbol

/-- Read the exact ranked encoding even when rejecting malformed source terms. -/
def termAutomaton (alphabet : Alphabet count) (machine : BottomUp alphabet.arity State) :
    TreeAutomata.Automaton (alphabet.TermState State) where
  tracked := alphabet.knownSymbols
  atom
    | none => none
    | some symbol => alphabet.start symbol.val
  apply := extend machine
  accepting state := (finish machine state).any machine.accepting

private theorem termAutomaton_symbol (alphabet : Alphabet count) (machine : BottomUp alphabet.arity State)
    (symbol : Sym) : (alphabet.termAutomaton machine).symbol symbol = (alphabet.start symbol : alphabet.TermState State) := by
  by_cases tracked : symbol ∈ alphabet.knownSymbols
  · exact TreeAutomata.Automaton.symbol_tracked _ tracked
  · rw [TreeAutomata.Automaton.symbol_untracked _ tracked]
    change none = alphabet.start symbol
    have absent (label : Fin count) : alphabet.symbol label ≠ symbol := by
      intro named
      exact tracked (Finset.mem_image.mpr ⟨label, Finset.mem_univ _, named⟩)
    unfold start labelFor
    have noLabel : (List.finRange count).find? (fun label => alphabet.symbol label == symbol) = none := by
      apply List.find?_eq_none.mpr
      intro label _ matched
      exact absent label (beq_iff_eq.mp matched)
    simp only [noLabel, Option.map_none]

private theorem start_symbol (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol)
    (label : Fin count) : (alphabet.start (alphabet.symbol label) : alphabet.TermState State) =
      some ⟨label, ⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩ := by
  unfold start
  rw [alphabet.labelFor_complete distinct label]
  rfl

private def prefixState {alphabet : Alphabet count} (label : Fin count) {n : Nat}
    (fits : n ≤ alphabet.arity label) (values : Fin n → State) : alphabet.TermState State :=
  some ⟨label, ⟨n, by omega⟩, values⟩

private theorem finish_full {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State) (label : Fin count)
    (args : Fin (alphabet.arity label) → State) :
    finish machine (prefixState label (Nat.le_refl _) args) = some (machine.transition label args) := by
  simp [finish, prefixState]

private theorem run_fold {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State) (head : GTerm)
    (args : List GTerm) : (alphabet.termAutomaton machine).run (args.foldl Term.app head) =
      (args.map (alphabet.termAutomaton machine).run).foldl (extend machine) ((alphabet.termAutomaton machine).run head) := by
  induction args generalizing head with
  | nil => rfl
  | cons x xs ih => exact ih (.app head x)

private theorem extend_ofFn {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State) (label : Fin count)
    {n : Nat} (fits : n ≤ alphabet.arity label) (states : Fin n → alphabet.TermState State)
    (values : Fin n → State) (complete : ∀ i, finish machine (states i) = some (values i)) :
    (List.ofFn states).foldl (extend machine) (prefixState label (Nat.zero_le _) Fin.elim0) =
      prefixState label fits values := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.foldl_nil]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, ih (by omega) _ _ (fun i => complete i.castSucc), List.foldl_cons,
      List.foldl_nil]
    unfold extend prefixState
    simp only [complete, dite_eq_left (show n < alphabet.arity label by omega)]
    exact congrArg (prefixState label fits) (Fin.snoc_init_self values)

theorem termAutomaton_finish_encode (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol)
    (machine : BottomUp alphabet.arity State) (tree : Tree alphabet.arity) :
    finish machine ((alphabet.termAutomaton machine).run (tree.encode alphabet.symbol)) = some (machine.run tree) := by
  induction tree with
  | node label children ih =>
    have encoded : (Tree.node label children).encode alphabet.symbol =
        Term.mk (alphabet.symbol label) (List.ofFn (fun i => (children i).encode alphabet.symbol)) :=
      Tree.fold_node _ _ _
    rw [encoded, Term.mk, run_fold, List.map_ofFn, TreeAutomata.Automaton.run, termAutomaton_symbol,
      start_symbol alphabet distinct]
    unfold Function.comp
    have folded := extend_ofFn machine label (Nat.le_refl _) _ _ ih
    change finish machine ((List.ofFn (fun i => (alphabet.termAutomaton machine).run ((children i).encode alphabet.symbol))).foldl
      (extend machine) (prefixState label (Nat.zero_le _) Fin.elim0)) = _
    rw [folded, finish_full, BottomUp.run, Tree.fold_node]
    rfl

theorem termAutomaton_accepts_encode (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol)
    (machine : BottomUp alphabet.arity State) (tree : Tree alphabet.arity) :
    (alphabet.termAutomaton machine).accepts (tree.encode alphabet.symbol) = machine.accepts tree := by
  change (finish machine ((alphabet.termAutomaton machine).run (tree.encode alphabet.symbol))).any machine.accepting = _
  rw [termAutomaton_finish_encode alphabet distinct machine]
  rfl

private def EncodesState {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State) (term : GTerm) :
    alphabet.TermState State → Prop
  | none => True
  | some ⟨label, used, states⟩ => ∃ trees : Fin used.val → Tree alphabet.arity,
      term = Term.mk (alphabet.symbol label) (List.ofFn (fun i => (trees i).encode alphabet.symbol)) ∧
      ∀ i, states i = machine.run (trees i)

private theorem start_shape (alphabet : Alphabet count) (symbol : Sym) (machine : BottomUp alphabet.arity State) :
    EncodesState machine (.sym symbol) (alphabet.start symbol) := by
  unfold start
  cases named : alphabet.labelFor symbol with
  | none => trivial
  | some label =>
    change ∃ trees : Fin 0 → Tree alphabet.arity,
      Term.sym symbol = Term.mk (alphabet.symbol label) (List.ofFn (fun i => (trees i).encode alphabet.symbol)) ∧
      ∀ i, Fin.elim0 i = machine.run (trees i)
    exact ⟨Fin.elim0, by rw [alphabet.labelFor_sound symbol named]; rfl, fun i => i.elim0⟩

private theorem read_full {alphabet : Alphabet count} (machine : BottomUp alphabet.arity State)
    (term : GTerm) (state : alphabet.TermState State) (result : State)
    (shape : EncodesState machine term state)
    (finished : finish machine state = some result) :
    ∃ tree : Tree alphabet.arity, term = tree.encode alphabet.symbol ∧ result = machine.run tree := by
  cases state with
  | none => contradiction
  | some state =>
    obtain ⟨label, ⟨used, fits⟩, states⟩ := state
    obtain ⟨trees, encoded, computed⟩ := shape
    change (if full : used = alphabet.arity label then some (machine.transition label (fun i => states (i.cast full.symm))) else none) = _ at finished
    split at finished
    next full =>
      subst used
      obtain rfl := (Option.some.inj finished).symm
      refine ⟨Tree.node label trees, ?_, ?_⟩
      · rw [encoded]
        simp only [Tree.encode, Tree.fold_node]
      · rw [BottomUp.run, Tree.fold_node]
        exact congrArg (machine.transition label) (funext computed)
    next => contradiction

private theorem termAutomaton_run_shape (alphabet : Alphabet count) (machine : BottomUp alphabet.arity State)
    (term : GTerm) : EncodesState machine term ((alphabet.termAutomaton machine).run term) := by
  induction term with
  | var impossible => exact impossible.elim
  | sym name =>
    rw [TreeAutomata.Automaton.run, termAutomaton_symbol]
    exact alphabet.start_shape name machine
  | app left right before argument =>
    change EncodesState machine (.app left right)
      (extend machine ((alphabet.termAutomaton machine).run left) ((alphabet.termAutomaton machine).run right))
    cases head : (alphabet.termAutomaton machine).run left with
    | none => simp [extend, EncodesState]
    | some pending =>
      obtain ⟨label, used, states⟩ := pending
      rw [head] at before
      obtain ⟨trees, encoded, computed⟩ := before
      cases complete : finish machine ((alphabet.termAutomaton machine).run right) with
      | none => simp [extend, complete, EncodesState]
      | some value =>
        have step : extend machine (some ⟨label, used, states⟩) ((alphabet.termAutomaton machine).run right) =
            (if space : used.val < alphabet.arity label then
              some ⟨label, ⟨used.val + 1, by omega⟩, Fin.snoc states value⟩ else none) := by
          unfold extend
          rw [complete]
        rw [step]
        by_cases fits : used.val < alphabet.arity label
        · rw [dite_eq_left fits]
          obtain ⟨tree, child, result⟩ := read_full machine right _ value argument complete
          refine ⟨Fin.snoc trees tree, ?_, ?_⟩
          · rw [encoded, child, List.ofFn_succ', List.concat_eq_append]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Term.mk, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa only [Fin.snoc_last] using result
            · simpa only [Fin.snoc_castSucc] using computed j
        · rw [dite_eq_right fits]
          trivial

theorem termAutomaton_accepts_exact (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol)
    (machine : BottomUp alphabet.arity State) (term : GTerm) :
    (alphabet.termAutomaton machine).accepts term = true ↔
    ∃ tree : Tree alphabet.arity, term = tree.encode alphabet.symbol ∧ machine.accepts tree = true := by
  constructor
  · change (finish machine ((alphabet.termAutomaton machine).run term)).any machine.accepting = true → _
    cases finished : finish machine ((alphabet.termAutomaton machine).run term) with
    | none => simp
    | some state =>
      intro accepted
      obtain ⟨tree, encoded, rfl⟩ := read_full machine term _ state (alphabet.termAutomaton_run_shape machine term) finished
      exact ⟨tree, encoded, accepted⟩
  · rintro ⟨tree, rfl, accepted⟩
    rw [alphabet.termAutomaton_accepts_encode distinct machine tree]
    exact accepted

end RwLog.Optimized.MacroTree.Separated.Alphabet
