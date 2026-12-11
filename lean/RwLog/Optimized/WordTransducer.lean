import RwLog.Optimized.WordAutomata

/-!
# Exact preimages for deterministic binary word transformations

A transition consumes one input bit and emits a finite list of output
bits. A terminal state either refuses the input or emits a final suffix.
The product with an output automaton processes emitted bits at each
transition and the suffix at completion.
-/

namespace RwLog.Optimized.WordTransducer

open WordAutomata (DFA bitSymbol encode)

structure Edge (State : Type) where
  next : State
  output : List Bool

structure Machine (State : Type) where
  start : State
  edge : State → Bool → Edge State
  finish : State → Option (List Bool)

variable {State Target : Type}

def Machine.run (machine : Machine State) (state : State) : List Bool → Option (List Bool)
  | [] => machine.finish state
  | bit :: tail =>
    let edge := machine.edge state bit
    (machine.run edge.next tail).map (edge.output ++ ·)

def Machine.preimage (machine : Machine State) (output : DFA Target) : DFA (State × Target) where
  start := (machine.start, output.start)
  step state bit :=
    let edge := machine.edge state.1 bit
    (edge.next, output.runFrom state.2 edge.output)
  accepting state :=
    match machine.finish state.1 with
    | none => false
    | some suffix => output.accepting (output.runFrom state.2 suffix)

theorem Machine.run_preimage (machine : Machine State) (output : DFA Target)
    (source : State) (target : Target) (word : List Bool) :
    (machine.preimage output).accepting ((machine.preimage output).runFrom (source, target) word) =
      match machine.run source word with
      | none => false
      | some encoded => output.accepting (output.runFrom target encoded) := by
  induction word generalizing source target with
  | nil => rfl
  | cons bit tail ih =>
    rw [DFA.runFrom_cons]
    change (machine.preimage output).accepting ((machine.preimage output).runFrom
      ((machine.edge source bit).next, output.runFrom target (machine.edge source bit).output) tail) = _
    rw [ih]
    cases h : machine.run (machine.edge source bit).next tail <;> simp [Machine.run, h]

theorem Machine.preimage_accepts (machine : Machine State) (output : DFA Target)
    (word : List Bool) :
    (machine.preimage output).accepts word = true ↔
      ∃ encoded, machine.run machine.start word = some encoded ∧ output.accepts encoded = true := by
  rw [DFA.accepts, Machine.run_preimage]
  cases h : machine.run machine.start word <;> simp [DFA.accepts, Machine.preimage, h]

theorem Machine.empty_preimage_iff [Fintype State] [DecidableEq State]
    [Fintype Target] [DecidableEq Target] (machine : Machine State) (output : DFA Target) :
    (machine.preimage output).isEmpty = true ↔
      ¬ ∃ input encoded, machine.run machine.start input = some encoded ∧ output.accepts encoded = true := by
  rw [DFA.isEmpty_iff]
  constructor
  · rintro h ⟨input, encoded, hrun, haccept⟩
    have haccepts := (machine.preimage_accepts output input).mpr ⟨encoded, hrun, haccept⟩
    exact Bool.noConfusion ((h input).symm.trans haccepts)
  · intro h input
    cases hb : (machine.preimage output).accepts input
    · rfl
    · obtain ⟨encoded, hr, ha⟩ := (machine.preimage_accepts output input).mp hb
      exact (h ⟨input, encoded, hr, ha⟩).elim

def wrap {V : Type} : List Bool → Term V → Term V
  | [], t => t
  | bit :: rest, t => .app (.sym (bitSymbol bit)) (wrap rest t)

@[simp] theorem bind_wrap {V W : Type} (σ : V → Term W) (word : List Bool) (t : Term V) :
    (wrap word t).bind σ = wrap word (t.bind σ) := by
  induction word with
  | nil => rfl
  | cons bit suffix ih => simp [wrap, ih]

@[simp] theorem wrap_encode (leading suffix : List Bool) :
    wrap leading (encode suffix) = encode (leading ++ suffix) := by
  induction leading with
  | nil => rfl
  | cons bit rest ih => simp [wrap, encode, ih]

def emitClause (word : List Bool) : Rel := .rw (.var 0) (wrap word (.var 0))

def terminalClause : Option (List Bool) → Rel
  | none => .zero
  | some output => .rw (.sym "nil") (wrap output (.sym "nil"))

def edgeClause (bit : Bool) (output : List Bool) (next : Name) : Rel :=
  .seq (.conv (emitClause [bit])) (.seq (.call next) (emitClause output))

def Machine.body (machine : Machine State) (names : State → Name) (state : State) : Rel :=
  let clause := fun bit =>
    let edge := machine.edge state bit
    edgeClause bit edge.output (names edge.next)
  .or (terminalClause (machine.finish state)) (.or (clause false) (clause true))

theorem mem_emitClause {M : Interp} {env : Name → PRel} {word : List Bool}
    {x y : GTerm} : (x, y) ∈ denoteAt M env (emitClause word) ↔ y = wrap word x := by
  change (∃ σ : Nat → GTerm, x = σ 0 ∧ y = (wrap word (.var 0)).bind σ ∧
      ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
  simp only [bind_wrap, Term.bind_var, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨fun ⟨_, hx, hy⟩ => hx ▸ hy, fun hy => ⟨fun _ => x, rfl, hy⟩⟩

theorem mem_terminalClause {M : Interp} {env : Name → PRel} {output : Option (List Bool)}
    {x y : GTerm} : (x, y) ∈ denoteAt M env (terminalClause output) ↔
      ∃ suffix, output = some suffix ∧ x = encode [] ∧ y = encode suffix := by
  cases output with
  | none => simp [terminalClause, denoteAt]
  | some suffix =>
    change (∃ σ : Nat → GTerm, x = .sym "nil" ∧ y = (wrap suffix (.sym "nil")).bind σ ∧
      ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
    have hnil : (Term.sym "nil" : GTerm) = encode [] := rfl
    simp only [bind_wrap, Term.bind_sym, List.not_mem_nil, false_implies, implies_true, and_true,
      hnil, wrap_encode, List.append_nil, Option.some.injEq, exists_eq_left']
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => encode [], h⟩⟩

theorem mem_edgeClause {M : Interp} {env : Name → PRel} {bit : Bool}
    {output : List Bool} {next : Name} {x y : GTerm} :
    (x, y) ∈ denoteAt M env (edgeClause bit output next) ↔
      ∃ innerX innerY, (innerX, innerY) ∈ env next ∧
        x = wrap [bit] innerX ∧ y = wrap output innerY := by
  change (∃ innerX, (innerX, x) ∈ denoteAt M env (emitClause [bit]) ∧
    ∃ innerY, (innerX, innerY) ∈ env next ∧
      (innerY, y) ∈ denoteAt M env (emitClause output)) ↔ _
  simp only [mem_emitClause]
  constructor
  · rintro ⟨innerX, hx, innerY, hrel, hy⟩
    exact ⟨innerX, innerY, hrel, hx, hy⟩
  · rintro ⟨innerX, innerY, hrel, hx, hy⟩
    exact ⟨innerX, hx, innerY, hrel, hy⟩

/-- The exact relation between encoded source words and their encoded output. -/
def Machine.language (machine : Machine State) (state : State) : PRel :=
  {p | ∃ input output, p.1 = encode input ∧ p.2 = encode output ∧
    machine.run state input = some output}

theorem Machine.pairs_body (machine : Machine State) (names : State → Name)
    (hnames : Function.Injective names) (P : Program) (M : Interp)
    (hbodies : ∀ s, P.body (names s) = machine.body names s) (state : State) :
    P.semAt M (.call (names state)) = machine.language state := by
  let env : Name → PRel := fun name => {p | ∀ s, names s = name → p ∈ machine.language s}
  have henv (s : State) : env (names s) = machine.language s := by
    ext p
    change (∀ s', names s' = names s → p ∈ machine.language s') ↔ p ∈ machine.language s
    exact ⟨fun h => h s rfl, fun hp _ he => hnames he ▸ hp⟩
  change P.meaningAt M (names state) = machine.language state
  apply le_antisymm
  · have hstep : P.stepAt M env ≤ env := by
      rintro name ⟨x, y⟩ hp
      change ∀ s, names s = name → (x, y) ∈ machine.language s
      intro s hname
      subst name
      change (x, y) ∈ denoteAt M env (P.body (names s)) at hp
      rw [hbodies s] at hp
      change (x, y) ∈ denoteAt M env (terminalClause (machine.finish s)) ∨
        (x, y) ∈ denoteAt M env (edgeClause false (machine.edge s false).output
          (names (machine.edge s false).next)) ∨
        (x, y) ∈ denoteAt M env (edgeClause true (machine.edge s true).output
          (names (machine.edge s true).next)) at hp
      have hclause (bit : Bool) (hc : (x, y) ∈ denoteAt M env
          (edgeClause bit (machine.edge s bit).output (names (machine.edge s bit).next))) :
          (x, y) ∈ machine.language s := by
        obtain ⟨innerX, innerY, hrel, hx, hy⟩ := mem_edgeClause.mp hc
        rw [henv] at hrel
        obtain ⟨input, output, hin, hout, hrun⟩ := hrel
        change innerX = encode input at hin
        change innerY = encode output at hout
        exact ⟨bit :: input, (machine.edge s bit).output ++ output,
          by simpa [hin] using hx, by simpa [hout] using hy, by simp [Machine.run, hrun]⟩
      rcases hp with hterminal | hzero | hone
      · obtain ⟨suffix, hfinish, hx, hy⟩ := mem_terminalClause.mp hterminal
        exact ⟨[], suffix, hx, hy, hfinish⟩
      · exact hclause false hzero
      · exact hclause true hone
    rw [← henv state]
    exact OrderHom.lfp_le _ hstep (names state)
  · rintro ⟨x, y⟩ ⟨input, output, hx, hy, hrun⟩
    change x = encode input at hx
    change y = encode output at hy
    subst x
    subst y
    induction input generalizing state output with
    | nil =>
      rw [P.meaningAt_eq, hbodies state]
      exact Or.inl (mem_terminalClause.mpr ⟨output, hrun, rfl, rfl⟩)
    | cons bit tail ih =>
      let edge := machine.edge state bit
      cases hr : machine.run edge.next tail with
      | none => simp [Machine.run, edge, hr] at hrun
      | some suffix =>
        have he : edge.output ++ suffix = output := by
          simpa [Machine.run, edge, hr] using hrun
        subst output
        rw [P.meaningAt_eq, hbodies state]
        have hclause : (encode (bit :: tail), encode (edge.output ++ suffix)) ∈
            denoteAt M (P.meaningAt M) (edgeClause bit edge.output (names edge.next)) :=
          mem_edgeClause.mpr ⟨encode tail, encode suffix, ih edge.next suffix hr, rfl,
            (wrap_encode _ _).symm⟩
        cases bit
        · exact Or.inr (Or.inl hclause)
        · exact Or.inr (Or.inr hclause)

/-- Check the selected finite family of source equations, using the first
source definition for each name. Other definition bodies remain available
to the general evaluator. -/
def check (P : Program) {n : Nat} (machine : Machine (Fin n)) (names : Fin n ↪ Name) : Bool :=
  (List.finRange n).all fun state => decide (P.body (names state) = machine.body names state)

theorem check_correct {P : Program} {n : Nat} {machine : Machine (Fin n)} {names : Fin n ↪ Name} :
    check P machine names = true ↔ ∀ state, P.body (names state) = machine.body names state := by
  simp [check, List.all_eq_true]

def compilePreimage (P : Program) {n : Nat} (machine : Machine (Fin n))
    (names : Fin n ↪ Name) (output : DFA Target) : Option (DFA (Fin n × Target)) :=
  if check P machine names then some (machine.preimage output) else none

theorem compilePreimage_exact {P : Program} {n : Nat} {machine : Machine (Fin n)}
    {names : Fin n ↪ Name} {output : DFA Target} {result : DFA (Fin n × Target)}
    (h : compilePreimage P machine names output = some result) (input : List Bool) :
    result.accepts input = true ↔
      ∃ word, (encode input, encode word) ∈ P.pairs (.call (names machine.start)) ∧
        output.accepts word = true := by
  unfold compilePreimage at h
  split at h
  · rename_i hcheck
    obtain rfl := Option.some.inj h
    have hbody := check_correct.mp hcheck
    unfold ProgramOf.pairs
    rw [machine.pairs_body names names.injective P P.sorts.interp hbody, machine.preimage_accepts]
    constructor
    · rintro ⟨word, hrun, haccept⟩
      exact ⟨word, ⟨input, word, rfl, rfl, hrun⟩, haccept⟩
    · rintro ⟨word, ⟨inp, out, hin, hout, hrun⟩, hacc⟩
      change encode input = encode inp at hin
      change encode word = encode out at hout
      obtain rfl := WordAutomata.encode_injective hin
      obtain rfl := WordAutomata.encode_injective hout
      exact ⟨word, hrun, hacc⟩
  · contradiction

private def flip : Machine Unit where
  start := ()
  edge _ b := ⟨(), [!b]⟩
  finish _ := some []

private def zeros : Machine Unit where
  start := ()
  edge _ _ := ⟨(), [false]⟩
  finish _ := some []

#guard (flip.preimage (WordAutomata.parity true)).accepts [false, true, true]
#guard !((flip.preimage (WordAutomata.parity true)).accepts [true, true])
#guard (zeros.preimage (WordAutomata.parity true)).isEmpty

private def sourceFlip : Machine (Fin 1) where
  start := 0
  edge _ bit := ⟨0, [!bit]⟩
  finish _ := some []

private def sourceName : Fin 1 ↪ Name :=
  ⟨fun _ => "flip", by intro a b _; exact Subsingleton.elim a b⟩

private def sourceProgram : Program :=
  { defs := [("flip", sourceFlip.body sourceName 0)], sorts := [] }

#guard ((compilePreimage sourceProgram sourceFlip sourceName (WordAutomata.parity true)).map
  (fun machine => machine.accepts [false, true, true])) == some true
#guard (compilePreimage { defs := [], sorts := [] } sourceFlip sourceName
  (WordAutomata.parity true)).isNone

end RwLog.Optimized.WordTransducer
