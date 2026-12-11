import RwLog.Optimized.MacroTree.WeightedUnary

/-! Check source tables for unary ranked transformations with state-dependent growth. -/

namespace RwLog.Optimized.MacroTree.WeightedUnary

open Recurrence (Signature encode tower)

structure SourcePlan (states : Nat) where
  machine : WeightedUnary states
  input : Signature
  output : Signature
  names : Fin states → Name

variable {states other : Nat}

private def inputPeel (plan : SourcePlan states) : Rel :=
  .span ⟨.app (.sym plan.input.successor) (.var 0), .var 0, []⟩

private def outputGrow (plan : SourcePlan states) (state : Fin states) : Rel :=
  .span ⟨.var 0, tower plan.output.successor (plan.machine.weight state) (.var 0), []⟩

private def leafSeed (plan : SourcePlan states) (state : Fin states) : Rel :=
  .span ⟨.sym plan.input.zero, tower plan.output.successor (plan.machine.base state) (.sym plan.output.zero), []⟩

def SourcePlan.body (plan : SourcePlan states) (state : Fin states) : Rel :=
  .or (leafSeed plan state)
    (.seq (inputPeel plan) (.seq (.call (plan.names (plan.machine.next state))) (outputGrow plan state)))

def SourcePlan.pairs (plan : SourcePlan states) (state : Fin states) : PRel :=
  {pair | ∃ depth, pair.1 = encode plan.input depth ∧ pair.2 = encode plan.output (plan.machine.lengthAt state depth)}

private def advancePairs (plan : SourcePlan states) (state : Fin states) (tail : PRel) : PRel :=
  {pair | pair = (encode plan.input 0, encode plan.output (plan.machine.base state)) ∨
    ∃ left right, (left, right) ∈ tail ∧ pair.1 = .app (.sym plan.input.successor) left ∧
      pair.2 = tower plan.output.successor (plan.machine.weight state) right}

private theorem tower_subst (symbol : Sym) (n : Nat) (term : Pat) (assign : Nat → GTerm) :
    (tower symbol n term).bind assign = tower symbol n (term.bind assign) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, Term.bind, ih]

private theorem add_tower (sig : Signature) (first second : Nat) :
    tower sig.successor first (encode sig second) = encode sig (first + second) := by
  induction first with
  | zero => simp [tower]
  | succ first ih =>
    rw [Nat.succ_add]
    exact congrArg (Term.app (.sym sig.successor)) ih

private theorem denote_seed (plan : SourcePlan states) (state : Fin states) (M : Interp) (env : Name → PRel) :
    denoteAt M env (leafSeed plan state) = {pair | pair = (encode plan.input 0, encode plan.output (plan.machine.base state))} := by
  ext pair
  change (∃ assign : Nat → GTerm, pair.1 = (.sym plan.input.zero : Pat).bind assign ∧
      pair.2 = (tower plan.output.successor (plan.machine.base state) (.sym plan.output.zero) : Pat).bind assign ∧
      ∀ c ∈ ([] : Store), c.bind assign ∈ M) ↔
    pair = (encode plan.input 0, encode plan.output (plan.machine.base state))
  simp only [tower_subst, Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, encode, tower, Prod.ext_iff]
  exact ⟨fun ⟨_, pairAt⟩ => pairAt, fun pairAt => ⟨fun _ => .sym plan.input.zero, pairAt⟩⟩

private theorem denote_peel (plan : SourcePlan states) (M : Interp) (env : Name → PRel) :
    denoteAt M env (inputPeel plan) = {pair | pair.1 = .app (.sym plan.input.successor) pair.2} := by
  ext pair
  change (∃ assign : Nat → GTerm, pair.1 = (.app (.sym plan.input.successor) (.var 0) : Pat).bind assign ∧
      pair.2 = (.var 0 : Pat).bind assign ∧ ∀ c ∈ ([] : Store), c.bind assign ∈ M) ↔ _
  simp only [Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, left, right⟩ => right.symm ▸ left, fun left => ⟨fun _ => pair.2, left, rfl⟩⟩

private theorem denote_grow (plan : SourcePlan states) (state : Fin states) (M : Interp) (env : Name → PRel) :
    denoteAt M env (outputGrow plan state) = {pair | pair.2 = tower plan.output.successor (plan.machine.weight state) pair.1} := by
  ext pair
  change (∃ assign : Nat → GTerm, pair.1 = (.var 0 : Pat).bind assign ∧
      pair.2 = (tower plan.output.successor (plan.machine.weight state) (.var 0) : Pat).bind assign ∧
      ∀ c ∈ ([] : Store), c.bind assign ∈ M) ↔ _
  simp only [tower_subst, Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, left, right⟩ => left.symm ▸ right, fun right => ⟨fun _ => pair.1, rfl, right⟩⟩

private theorem denote_body (plan : SourcePlan states) (state : Fin states) (M : Interp) (env : Name → PRel) :
    denoteAt M env (plan.body state) = advancePairs plan state (env (plan.names (plan.machine.next state))) := by
  change denoteAt M env (leafSeed plan state) ∪
    (denoteAt M env (inputPeel plan)).comp ((env (plan.names (plan.machine.next state))).comp
      (denoteAt M env (outputGrow plan state))) = _
  rw [denote_seed, denote_peel, denote_grow]
  ext pair
  constructor
  · rintro (seeded | ⟨left, peeled, right, tail, grown⟩)
    · exact Or.inl seeded
    · exact Or.inr ⟨left, right, tail, peeled, grown⟩
  · rintro (seeded | ⟨left, right, tail, peeled, grown⟩)
    · exact Or.inl seeded
    · exact Or.inr ⟨left, peeled, right, tail, grown⟩

theorem SourcePlan.source_exact (plan : SourcePlan states) (program : Program) (M : Interp)
    (namesUnique : Function.Injective plan.names)
    (bodies : ∀ state, program.body (plan.names state) = plan.body state) (initial : Fin states) :
    program.semAt M (.call (plan.names initial)) = plan.pairs initial := by
  classical
  change program.meaningAt M (plan.names initial) = plan.pairs initial
  apply le_antisymm
  · let candidate : Name → PRel := fun key =>
      if active : ∃ state, plan.names state = key then plan.pairs (Classical.choose active) else Set.univ
    have selected (state : Fin states) : candidate (plan.names state) = plan.pairs state := by
      have found : ∃ s, plan.names s = plan.names state := ⟨state, rfl⟩
      change (if evidence : ∃ s, plan.names s = plan.names state then plan.pairs (Classical.choose evidence)
        else Set.univ) = plan.pairs state
      rw [dite_eq_left found, namesUnique (Classical.choose_spec found)]
    have closed : program.stepAt M candidate ≤ candidate := by
      intro key pair present
      by_cases active : ∃ i, plan.names i = key
      · obtain ⟨state, rfl⟩ := active
        change pair ∈ denoteAt M candidate (program.body (plan.names state)) at present
        rw [bodies state, denote_body, selected] at present
        rw [selected]
        change pair ∈ advancePairs plan state (plan.pairs (plan.machine.next state)) at present
        rcases present with seeded | ⟨left, right, previous, peeled, grown⟩
        · exact ⟨0, congrArg Prod.fst seeded, congrArg Prod.snd seeded⟩
        · obtain ⟨depth, inLeft, inRight⟩ := previous
          refine ⟨depth + 1, peeled.trans (congrArg (Term.app (.sym plan.input.successor)) inLeft), ?_⟩
          change right = encode plan.output (plan.machine.lengthAt (plan.machine.next state) depth) at inRight
          rw [inRight, add_tower] at grown
          exact grown
      · rw [show candidate key = Set.univ from dite_eq_right active]
        exact Set.mem_univ pair
    rw [← selected]
    exact OrderHom.lfp_le _ closed (plan.names initial)
  · rintro pair ⟨depth, leftAt, rightAt⟩
    have covered (n : Nat) (state : Fin states) :
        (encode plan.input n, encode plan.output (plan.machine.lengthAt state n)) ∈ program.meaningAt M (plan.names state) := by
      induction n generalizing state with
      | zero =>
        rw [program.meaningAt_eq M (plan.names state), bodies state, denote_body]
        exact Or.inl rfl
      | succ n ih =>
        rw [program.meaningAt_eq M (plan.names state), bodies state, denote_body]
        refine Or.inr ⟨encode plan.input n, encode plan.output (plan.machine.lengthAt (plan.machine.next state) n),
          ih (plan.machine.next state), rfl, ?_⟩
        exact (add_tower plan.output _ _).symm
    rw [show pair = (encode plan.input depth, encode plan.output (plan.machine.lengthAt initial depth)) from
      Prod.ext leftAt rightAt]
    exact covered depth initial

def SourcePlan.inputSymbol (plan : SourcePlan states) (symbol : Bool) : Sym :=
  if symbol then plan.input.successor else plan.input.zero

private theorem chain_encode (plan : SourcePlan states) (n : Nat) :
    (UnarySource.chain n).encode plan.inputSymbol = encode plan.input n := by
  let signatureShape : UnarySource.Shape := ⟨plan.input, plan.output, 0⟩
  have same : signatureShape.symbol = plan.inputSymbol := funext fun label => by cases label <;> rfl
  rw [← same]
  exact signatureShape.chain_encode n

def SourcePlan.check (plan : SourcePlan states) (program : Program) : Bool :=
  decide ((∀ a b, plan.names a = plan.names b → a = b) ∧ plan.input.zero ≠ plan.input.successor ∧
    plan.output.zero ≠ plan.output.successor ∧ ∀ state, program.body (plan.names state) = plan.body state)

def SourcePlan.compile (plan : SourcePlan states) (program : Program) : Option (Machine UnarySource.arity states 0) :=
  if plan.check program then some (plan.machine.topDown plan.output) else none

theorem SourcePlan.compile_spec (plan : SourcePlan states) (program : Program)
    {machine : Machine UnarySource.arity states 0} (compiled : plan.compile program = some machine) :
    Function.Injective plan.inputSymbol ∧
      SourceAt program (.call (plan.names plan.machine.start)) plan.inputSymbol machine UnarySource.domain Fin.elim0 := by
  unfold SourcePlan.compile at compiled
  split at compiled
  · rename_i passes
    have checked : plan.check program = true := passes
    obtain ⟨injectiveNames, inputCodes, _, bodies⟩ := of_decide_eq_true checked
    obtain rfl := Option.some.inj compiled.symm
    refine ⟨?_, ?_⟩
    · intro a b same
      cases a <;> cases b <;> simp_all [SourcePlan.inputSymbol]
    · intro pair
      change pair ∈ program.semAt program.sorts.interp (.call (plan.names plan.machine.start)) ↔ _
      rw [plan.source_exact program program.sorts.interp injectiveNames bodies]
      constructor
      · rintro ⟨depth, left, right⟩
        exact ⟨UnarySource.chain depth, left.trans (chain_encode plan depth).symm, rfl,
          right.trans (topDown_length plan.machine plan.output plan.machine.start depth).symm⟩
      · rintro ⟨tree, left, _, right⟩
        obtain ⟨depth, rfl⟩ := UnarySource.chain_complete tree
        exact ⟨depth, left.trans (chain_encode plan depth),
          right.trans (topDown_length plan.machine plan.output plan.machine.start depth)⟩
  · contradiction


theorem SourcePlan.checked_equivalence (left : SourcePlan states) (right : SourcePlan other)
    (first second : Program) (leftChecked : left.check first = true) (rightChecked : right.check second = true)
    (sameInput : left.input = right.input) (sameOutput : left.output = right.output) :
    left.machine.equivalent right.machine = true ↔
      first.pairs (.call (left.names left.machine.start)) = second.pairs (.call (right.names right.machine.start)) := by
  obtain ⟨leftNames, _, _, leftBodies⟩ := of_decide_eq_true leftChecked
  obtain ⟨rightNames, _, _, rightBodies⟩ := of_decide_eq_true rightChecked
  change left.machine.equivalent right.machine = true ↔
    first.semAt first.sorts.interp (.call (left.names left.machine.start)) =
      second.semAt second.sorts.interp (.call (right.names right.machine.start))
  rw [left.source_exact first first.sorts.interp leftNames leftBodies,
    right.source_exact second second.sorts.interp rightNames rightBodies, equivalent_exact]
  constructor
  · intro every
    ext pair
    change (∃ depth, pair.1 = encode left.input depth ∧ pair.2 = encode left.output (left.machine.lengthAt left.machine.start depth)) ↔
      ∃ depth, pair.1 = encode right.input depth ∧ pair.2 = encode right.output (right.machine.lengthAt right.machine.start depth)
    simp only [sameInput, sameOutput, every]
  · intro eq depth
    have original : (encode left.input depth, encode left.output (left.machine.lengthAt left.machine.start depth)) ∈
        left.pairs left.machine.start := ⟨depth, rfl, rfl⟩
    rw [eq] at original
    obtain ⟨otherDepth, leftAt, rightAt⟩ := original
    have sameDepth : depth = otherDepth := Recurrence.encode_injective right.input (by simpa only [sameInput] using leftAt)
    subst otherDepth
    exact Recurrence.encode_injective right.output (by simpa only [sameOutput] using rightAt)

private def examplePlan : SourcePlan 2 where
  machine := {
    start := 0
    base := fun state => if state = 0 then 5 else 7
    weight := fun state => if state = 0 then 0 else 4
    next := fun state => if state = 0 then 1 else 0
  }
  input := ⟨"input-zero", "input-step"⟩
  output := ⟨"output-zero", "output-step"⟩
  names := fun state => if state = 0 then "a" else "b"

private def exampleProgram : Program :=
  { defs := [("a", examplePlan.body 0), ("b", examplePlan.body 1)], sorts := [] }

#guard match examplePlan.compile exampleProgram with
  | some machine => machine.evaluate (UnarySource.chain 2) machine.start Fin.elim0 == encode examplePlan.output 9
  | none => false
#guard (examplePlan.compile { exampleProgram with defs := [("a", .zero), ("b", examplePlan.body 1)] }).isNone

end RwLog.Optimized.MacroTree.WeightedUnary
