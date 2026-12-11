import RwLog.Optimized.FiniteProductPlan
import RwLog.Optimized.BooleanUnionPlan

/-!
# Circuit tests over a certified Boolean product

The circuit records one condition per factor slot. The source tuple
domain is certified separately by the union recognizer before additional
constraints use these tests.
-/

namespace RwLog.Optimized.BooleanUnionSolver

open FiniteSolver (Circuit)
open FiniteProductPlan (Plan Slot)

variable {n : Nat}

def slotCircuit (i : Fin n) : Slot → Circuit n
  | .free => .const true
  | .fixed true => .input i
  | .fixed false => .neg (.input i)
  | .conflict => .const false

theorem slotCircuit_exact (values : Fin n → Bool) (i : Fin n) (slot : Slot) :
    (slotCircuit i slot).eval values = true ↔ values i ∈ slot.factor := by
  cases h : values i <;>
    cases slot with
    | free | conflict => simp [slotCircuit, Slot.factor, Circuit.eval]
    | fixed required => cases required <;> simp [slotCircuit, Slot.factor, Circuit.eval, h]

def conjunction (gates : List (Circuit n)) : Circuit n :=
  gates.foldr Circuit.conj (.const true)

theorem conjunction_exact (values : Fin n → Bool) (gates : List (Circuit n)) :
    (conjunction gates).eval values = true ↔ ∀ gate ∈ gates, gate.eval values = true := by
  induction gates with
  | nil => simp [conjunction, Circuit.eval]
  | cons gate rest ih =>
    change (gate.eval values && (conjunction rest).eval values) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp [List.mem_cons, or_imp, forall_and]

def guardedGates (plan : Plan n) : List (Circuit n) :=
  (List.finRange n).map fun i => slotCircuit i plan[i]

def productCircuit (plan : Plan n) : Circuit n :=
  conjunction (guardedGates plan)

theorem guardedGates_length (plan : Plan n) : (guardedGates plan).length = n := by
  simp [guardedGates]

theorem productCircuit_exact (values : Fin n → Bool) (plan : Plan n) :
    (productCircuit plan).eval values = true ↔ ∀ i : Fin n, values i ∈ plan[i].factor := by
  rw [productCircuit, conjunction_exact]
  simp [guardedGates, slotCircuit_exact]

private theorem bit_injective : Function.Injective FiniteSource.bitTerm := by
  intro x y
  cases x <;> cases y <;> decide

private theorem pair_injective (n : Nat) : Function.Injective (@FiniteSource.pairOf n) := by
  intro x y he
  have lists := BooleanUnionPlan.tuplePair_injective he
  funext i
  apply bit_injective
  have bits := congrArg (fun xs : List GTerm => xs[i.val]?) lists
  simpa [List.getElem?_ofFn, i.isLt] using bits

private theorem product_mem (plan : Plan n) (values : Fin n → Bool) :
    FiniteSource.pairOf values ∈ FiniteProductPlan.pairs plan ↔ FiniteProductPlan.Agrees plan values := by
  constructor
  · rintro ⟨other, ha, he⟩
    rw [pair_injective n he] at ha
    exact ha
  · intro h
    exact ⟨values, h, rfl⟩

/-- Compile a meet of a certified Boolean product and a tuple-shaped test
span. No named Boolean sort is needed for the residual tests. -/
def compile (width : Nat) : Rel → Option (Circuit width)
  | .and domain (.span tests) => do
    let plan ← BooleanUnionPlan.compile width domain
    let circuit ← FiniteSource.compileTupleTests width tests
    some (.conj (productCircuit plan) circuit)
  | _ => none

/-- A successful compilation covers the entire source relation, and it
decides membership of every tuple in that certified domain. -/
theorem compile_correct (P : Program) {width : Nat} {q : Rel} {c : Circuit width}
    (h : compile width q = some c) : (P.pairs q ⊆ FiniteSource.Domain width) ∧
      (∀ values, c.eval values = true ↔ FiniteSource.pairOf values ∈ P.pairs q) := by
  cases q with
  | zero | span _ | or _ _ | seq _ _ | conv _ | call _ => simp [compile] at h
  | and domain residual =>
    cases residual with
    | zero | or _ _ | and _ _ | seq _ _ | conv _ | call _ => simp [compile] at h
    | span tests =>
      cases hp : BooleanUnionPlan.compile width domain with
      | none => simp [compile, hp] at h
      | some plan =>
        cases ht : FiniteSource.compileTupleTests width tests with
        | none => simp [compile, hp, ht] at h
        | some circuit =>
          have he : (productCircuit plan).conj circuit = c := by simpa [compile, hp, ht] using h
          subst c
          refine ⟨fun _ hx => BooleanUnionPlan.compile_covered P hp hx.1, fun values => ?_⟩
          change ((productCircuit plan).eval values && circuit.eval values) = true ↔
            FiniteSource.pairOf values ∈ P.pairs domain ∧
              FiniteSource.pairOf values ∈ tests.denAt P.sorts.interp
          have evalProduct : (productCircuit plan).eval values = true ↔ FiniteProductPlan.Agrees plan values :=
            productCircuit_exact values plan
          rw [Bool.and_eq_true, evalProduct, ← product_mem plan values, BooleanUnionPlan.compile_correct P hp,
            FiniteSource.compileTupleTests_correct (S := P.sorts) ht values]

/-- Successful compilation provides the decoder and both exact domain
transfers required by the complete finite solver. -/
def encoding (P : Program) {width : Nat} {q : Rel} {c : Circuit width} (h : compile width q = some c) :
    FiniteSolver.Encoding c (FiniteSource.Domain width) (P.pairs q) where
  decode := FiniteSource.decode width
  decoded_in_domain bits _ := ⟨FiniteSolver.assignment bits, rfl⟩
  covers_domain := by
    rintro _ ⟨values, rfl⟩
    exact ⟨List.ofFn values, List.length_ofFn, by simp [FiniteSource.decode, FiniteSolver.assignment_ofFn]⟩
  exact_membership bits _ := (compile_correct P h).2 (FiniteSolver.assignment bits)

/-- The checked domain includes every source answer, so refutation is global. -/
theorem solve_none_iff (P : Program) {width : Nat} {q : Rel} {c : Circuit width}
    (h : compile width q = some c) : FiniteSolver.solveEncoded (encoding P h) = none ↔ P.pairs q = ∅ := by
  rw [FiniteSolver.solveEncoded_none_iff_unrestricted (encoding P h) (compile_correct P h).1]
  constructor
  · intro hf
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hp => hf ⟨p, hp⟩
  · rintro he ⟨p, hp⟩
    rw [he] at hp
    exact hp

/-- Decide the supported source fragment without bounding derivation depth. -/
def decideSource (width : Nat) (q : Rel) : FiniteSource.Decision :=
  match compile width q with
  | none => .unsupported
  | some c =>
    match FiniteSolver.solve c with
    | none => .refuted
    | some bits => .witness (FiniteSource.decode width bits)

/-- The solver returns a source witness or certifies unrestricted emptiness. -/
theorem decideSource_spec (P : Program) (width : Nat) (q : Rel) :
    match decideSource width q with
    | .unsupported => compile width q = none
    | .refuted => P.pairs q = ∅
    | .witness p => p ∈ P.pairs q := by
  cases hc : compile width q with
  | none => simp [decideSource, hc]
  | some c =>
    cases hs : FiniteSolver.solve c with
    | none =>
      have hn : FiniteSolver.solveEncoded (encoding P hc) = none := by
        simp [FiniteSolver.solveEncoded, hs]
      simpa only [decideSource, hc, hs] using (solve_none_iff P hc).mp hn
    | some bits =>
      have hb : FiniteSolver.solveEncoded (encoding P hc) = some (FiniteSource.decode width bits) := by
        simp [FiniteSolver.solveEncoded, hs, encoding]
      simp only [decideSource, hc, hs]
      exact (FiniteSolver.solveEncoded_some (encoding P hc) hb).2

section Examples

private def emptyProgram : Program := ⟨[], []⟩
private def domain : Rel := BooleanUnionPlan.fromSlots [.free, .free]
private def testsSpan (tests : List Pat) : Span :=
  ⟨FiniteSource.tuplePattern 2, FiniteSource.resultPattern, tests⟩
private def parityQuery (tests : List Pat) : Rel := .and domain (.span (testsSpan tests))

private theorem parityQuery_wellFormed (tests : List Pat) (ho : tests.all Term.isAtom = true) :
    emptyProgram.WellFormed (parityQuery tests) := by
  have hd : emptyProgram.WellFormed domain := BooleanUnionPlan.fromSlots_wellFormed [.free, .free]
  have hspan : (testsSpan tests).firstOrder = true := by
    change true && true && tests.all Term.isAtom = true
    exact ho
  refine ⟨hd.1, ?_, hd.2.2.1, ?_⟩
  · simpa [parityQuery, RelOf.calls] using hd.2.1
  · intro s hs
    change s ∈ (domain.spans ++ [testsSpan tests]) ++ [] at hs
    rw [List.append_nil, List.mem_append] at hs
    rcases hs with hd' | hr
    · exact hd.2.2.2 s (List.mem_append_left _ hd')
    · obtain rfl := List.mem_singleton.mp hr
      exact hspan

private def satTests : List Pat := [FiniteSource.opposite 0 1, FiniteSource.pin 0 false]
private def unsatTests : List Pat := satTests ++ [FiniteSource.pin 1 false]

example : emptyProgram.WellFormed (parityQuery satTests) := parityQuery_wellFormed satTests (by decide)
example : emptyProgram.WellFormed (parityQuery unsatTests) := parityQuery_wellFormed unsatTests (by decide)

example : decideSource 2 (parityQuery satTests) = .witness (FiniteSource.decode 2 [false, true]) := by decide
example : decideSource 2 (parityQuery unsatTests) = .refuted := by decide

private def outside : Rel := .rw (.sym "outside") (.sym "unit")

example : decideSource 2 (.or (parityQuery unsatTests) outside) = .unsupported := by decide

example : ((.sym "outside", .sym "unit") : GTerm × GTerm) ∈
    emptyProgram.pairs (.or (parityQuery unsatTests) outside) := by
  exact Or.inr ⟨fun _ => .sym "unit", rfl, rfl, by simp⟩

end Examples

end RwLog.Optimized.BooleanUnionSolver
