import RwLog.Optimized.FiniteSolver
import RwLog.Trusted.Semantics

/-!
# Finite Boolean source compilation

The compiler recognizes tuple spans guarded by an exact source bit sort.
A guard is present for every coordinate, including coordinates unused by
the remaining constraints. A disequality against a bit constant pins a
coordinate. A disequality between coordinates gives a two-input parity
test. Union and conjunction combine circuits over the same tuple interface.
-/

namespace RwLog.Optimized.FiniteSource

open FiniteSolver (Circuit Encoding)

/-- The two symbols used by the certified Boolean domain. -/
def bitTerm : Bool → GTerm
  | false => .sym "bit0"
  | true => .sym "bit1"

/-- The source sort declaration required by this compiler. -/
def bitDeclaration : SortDef :=
  ⟨[("bit0", []), ("bit1", [])], none⟩

private theorem mk_of_spine {V : Type} (t : Term V) {f : Sym} {args : List (Term V)}
    (h : t.spine = some (f, args)) : t = Term.mk f args := by
  induction t generalizing f args with
  | var _ => simp [Term.spine] at h
  | sym _ =>
    simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | app head tail ih _ =>
    cases hh : head.spine with
    | none => simp [Term.spine, hh] at h
    | some p =>
      obtain ⟨root, earlier⟩ := p
      simp only [Term.spine, hh, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ih hh]
      simp [Term.mk, List.foldl_append]

/-- Lookup of the checked declaration recognizes exactly the two bit
symbols and rejects all compounds and other nullary constructors. -/
theorem mem_bit_iff {S : Sorts} {t : GTerm}
    (hd : S.lookup "bit" = some bitDeclaration) :
    S.Mem "bit" t ↔ ∃ b, t = bitTerm b := by
  constructor
  · intro h
    cases h with
    | @case _ d _ f args req hl hs hc _ =>
      rw [hd] at hl
      cases hl
      obtain ⟨selected, hselected, _⟩ := Option.map_eq_some_iff.mp hc
      have hmatch : selected.1 = f ∧ selected.2.length = args.length :=
        of_decide_eq_true (List.find?_some
          (p := fun (c : Sym × List (Option Name)) =>
            decide (c.1 = f ∧ c.2.length = args.length)) hselected)
      have hmember := List.mem_of_find?_eq_some hselected
      simp only [bitDeclaration, List.mem_cons, List.not_mem_nil, or_false] at hmember
      rcases hmember with rfl | rfl
      · obtain ⟨rfl, hargs⟩ := hmatch
        rw [List.length_eq_zero_iff.mp hargs.symm] at hs
        exact ⟨false, mk_of_spine t hs⟩
      · obtain ⟨rfl, hargs⟩ := hmatch
        rw [List.length_eq_zero_iff.mp hargs.symm] at hs
        exact ⟨true, mk_of_spine t hs⟩
    | rest hl _ _ hr _ _ =>
      rw [hd] at hl
      cases hl
      simp [bitDeclaration] at hr
  · rintro ⟨b, rfl⟩
    cases b
    · refine .case (d := bitDeclaration) (f := "bit0") (ts := []) («as» := []) hd rfl rfl ?_
      simp
    · refine .case (d := bitDeclaration) (f := "bit1") (ts := []) («as» := []) hd rfl rfl ?_
      simp

/-- The two-element sort used by this isolated recognizer violates the
source sort-intersection condition. Legal source encodings must express
this finite choice through relation operations. -/
theorem bitDeclaration_not_wellFormed {S : Sorts}
    (hd : S.lookup "bit" = some bitDeclaration) : ¬ S.WellFormed := by
  intro h
  have hcase := h ["bit"]
  have hm : {t : GTerm | ∀ n ∈ (["bit"] : List Name), S.Mem n t} = Set.range bitTerm := by
    ext t
    simp [mem_bit_iff hd]
  rw [hm] at hcase
  have hzero : bitTerm false ∈ Set.range bitTerm := ⟨false, rfl⟩
  have hone : bitTerm true ∈ Set.range bitTerm := ⟨true, rfl⟩
  rcases hcase with e | ⟨t, hs⟩ | hi
  · rw [e] at hzero
    exact hzero
  · rw [hs] at hzero hone
    have hz : bitTerm false = t := hzero
    have ho : bitTerm true = t := hone
    exact (show bitTerm false ≠ bitTerm true by decide) (hz.trans ho.symm)
  · have hf : (Set.range bitTerm).Finite := by
      apply ((Set.finite_singleton (bitTerm true)).insert (bitTerm false)).subset
      rintro _ ⟨b, rfl⟩
      cases b <;> simp
    exact hf.not_infinite hi

/-- The input pattern uses each coordinate once, in index order. -/
def tuplePattern (n : Nat) : Pat := Term.mk "bool_tuple" ((List.range n).map Term.var)

/-- Every leaf returns the same nullary tag. -/
def resultPattern : Pat := .sym "unit"

/-- A source constraint for every Boolean coordinate, in index order. -/
def guards (n : Nat) : List Pat :=
  (List.range n).map fun i => .app (.sym "bit") (.var i)

/-- Ground pair read back from a total Boolean assignment. -/
def pairOf {n : Nat} (values : Fin n → Bool) : GTerm × GTerm :=
  (Term.mk "bool_tuple" (List.ofFn fun i => bitTerm (values i)), .sym "unit")

/-- The certified finite universe consists of all Boolean tuples paired
with the result tag. -/
def Domain (n : Nat) : Set (GTerm × GTerm) := Set.range (@pairOf n)

/-- Decoding uses the same coordinate order as the source input pattern. -/
def decode (n : Nat) (bits : List Bool) : GTerm × GTerm :=
  pairOf (FiniteSolver.assignment (n := n) bits)

private theorem bind_fold_app (terms : List Pat) (start : Pat) (σ : Nat → GTerm) :
    (terms.foldl Term.app start).bind σ =
      (terms.map (Term.bind σ)).foldl Term.app (start.bind σ) := by
  induction terms generalizing start with
  | nil => rfl
  | cons t ts ih => simp [List.foldl_cons, ih]

private theorem tuple_bind (n : Nat) (σ : Nat → GTerm) :
    (tuplePattern n).bind σ = Term.mk "bool_tuple" ((List.range n).map σ) := by
  simp only [tuplePattern, Term.mk, bind_fold_app, List.map_map, Function.comp_def, Term.bind_var,
    Term.bind_sym]

private def Realizes {n : Nat} (values : Fin n → Bool) (σ : Nat → GTerm) : Prop :=
  ∀ i : Fin n, σ i.val = bitTerm (values i)

private theorem tuple_iff {n : Nat} (values : Fin n → Bool) (σ : Nat → GTerm) :
    (tuplePattern n).bind σ = (pairOf values).1 ↔ Realizes values σ := by
  rw [tuple_bind]
  constructor
  · intro h i
    have hm := (Term.mk_inj h).2
    have hi := congrArg (fun xs : List GTerm => xs[i.val]?) hm
    simpa [List.getElem?_range i.isLt, List.getElem?_ofFn, i.isLt] using hi
  · intro h
    have hm : (List.range n).map σ = List.ofFn (fun i => bitTerm (values i)) := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      have hib : i < n := by simpa using hi
      simpa [hib] using h ⟨i, hib⟩
    simp only [pairOf, hm]

private theorem guarded_iff {S : Sorts} {n : Nat} (σ : Nat → GTerm)
    (hS : S.lookup "bit" = some bitDeclaration) :
    (∀ p ∈ guards n, p.bind σ ∈ S.interp) ↔ ∀ i : Fin n, ∃ b, σ i.val = bitTerm b := by
  constructor
  · intro h i
    have hp := h _ (List.mem_map_of_mem (f := fun i => (Term.app (.sym "bit") (.var i) : Pat))
      (List.mem_range.mpr i.isLt))
    exact (mem_bit_iff hS).mp hp
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact (mem_bit_iff hS).mpr (h ⟨i, List.mem_range.mp hi⟩)

private theorem finiteValuation {S : Sorts} {n : Nat} {σ : Nat → GTerm}
    (hS : S.lookup "bit" = some bitDeclaration)
    (h : ∀ p ∈ guards n, p.bind σ ∈ S.interp) : ∃ values : Fin n → Bool, Realizes values σ := by
  refine ⟨fun i => decide (σ i.val = bitTerm true), fun i => ?_⟩
  obtain ⟨b, hb⟩ := ((guarded_iff σ hS).mp h) i
  change σ i.val = bitTerm (decide (σ i.val = bitTerm true))
  rw [hb]
  cases b <;> decide

private theorem bit_ne_iff (x y : Bool) : bitTerm x ≠ bitTerm y ↔ Bool.xor x y = true := by
  cases x <;> cases y <;> decide

/-- Surface syntax for an indexed bit restriction, using disequality to
exclude the other element of the certified bit sort. -/
def pin (i : Nat) (value : Bool) : Pat :=
  .app (.app (.sym neSym) (.var i)) (.sym (if value then "bit0" else "bit1"))

/-- A parity test on two Boolean coordinates. -/
def opposite (left right : Nat) : Pat := .app (.app (.sym neSym) (.var left)) (.var right)

inductive Operand (n : Nat) where
  | input (index : Fin n)
  | constant (value : Bool)

def Operand.circuit {n : Nat} : Operand n → Circuit n
  | .input i => .input i
  | .constant b => .const b

def readOperand (n : Nat) : Pat → Option (Operand n)
  | .var i => if h : i < n then some (.input ⟨i, h⟩) else none
  | .sym f => if f = "bit0" then some (.constant false)
              else if f = "bit1" then some (.constant true) else none
  | .app _ _ => none

private theorem readOperand_correct {n : Nat} {p : Pat} {o : Operand n}
    (h : readOperand n p = some o) {values : Fin n → Bool} {σ : Nat → GTerm}
    (hv : Realizes values σ) :
    p.bind σ = bitTerm (o.circuit.eval values) := by
  cases p with
  | app _ _ => simp [readOperand] at h
  | var i =>
    by_cases hi : i < n
    · simp only [readOperand, dite_eq_left hi, Option.some.injEq] at h
      subst o
      exact hv ⟨i, hi⟩
    · simp [readOperand, hi] at h
  | sym f =>
    by_cases hf : f = "bit0"
    · simp only [readOperand, ite_eq_left hf, Option.some.injEq] at h
      subst f o
      rfl
    · by_cases hg : f = "bit1"
      · simp only [readOperand, ite_eq_right hf, ite_eq_left hg, Option.some.injEq] at h
        subst f o
        rfl
      · simp [readOperand, hf, hg] at h

def compileTest (n : Nat) : Pat → Option (Circuit n)
  | .app (.app (.sym op) left) right =>
    if op = neSym then do
      let l ← readOperand n left
      let r ← readOperand n right
      some (.xor l.circuit r.circuit)
    else none
  | _ => none

private theorem compileTest_correct {n : Nat} {S : Sorts} {p : Pat} {c : Circuit n}
    (h : compileTest n p = some c) {values : Fin n → Bool} {σ : Nat → GTerm}
    (hv : Realizes values σ) : c.eval values = true ↔ p.bind σ ∈ S.interp := by
  cases p with
  | var _ | sym _ => simp [compileTest] at h
  | app head right =>
    cases head with
    | var _ | sym _ => simp [compileTest] at h
    | app op left =>
      cases op with
      | var _ | app _ _ => simp [compileTest] at h
      | sym op =>
        by_cases hop : op = neSym
        · subst op
          cases hl : readOperand n left with
          | none => simp [compileTest, hl] at h
          | some a =>
            cases hr : readOperand n right with
            | none => simp [compileTest, hl, hr] at h
            | some b =>
              have hc : .xor a.circuit b.circuit = c := by simpa [compileTest, hl, hr] using h
              subst c
              change Bool.xor (a.circuit.eval values) (b.circuit.eval values) = true ↔
                neSym = neSym ∧ left.bind σ ≠ right.bind σ
              rw [readOperand_correct hl hv, readOperand_correct hr hv, bit_ne_iff]
              simp
        · simp [compileTest, hop] at h

def compileTests (n : Nat) : List Pat → Option (Circuit n)
  | [] => some (.const true)
  | p :: rest => do
    let head ← compileTest n p
    let tail ← compileTests n rest
    some (.conj head tail)

private theorem compileTests_correct {n : Nat} {S : Sorts} {tests : List Pat} {c : Circuit n}
    (h : compileTests n tests = some c) {values : Fin n → Bool} {σ : Nat → GTerm}
    (hv : Realizes values σ) : c.eval values = true ↔ ∀ p ∈ tests, p.bind σ ∈ S.interp := by
  induction tests generalizing c with
  | nil =>
    cases h
    simp [Circuit.eval]
  | cons p rest ih =>
    cases hp : compileTest n p with
    | none => simp [compileTests, hp] at h
    | some a =>
      cases hs : compileTests n rest with
      | none => simp [compileTests, hp, hs] at h
      | some b =>
        have hc : .conj a b = c := by simpa [compileTests, hp, hs] using h
        subst c
        rw [Circuit.eval, Bool.and_eq_true, compileTest_correct (S := S) hp hv, ih hs]
        simp [List.mem_cons, or_imp, forall_and]

/-- Compile constraints on a tuple whose Boolean domain is certified by
the surrounding relation. The span itself can admit other ground inputs. -/
def compileTupleTests (n : Nat) (s : Span) : Option (Circuit n) :=
  if s.l = tuplePattern n ∧ s.r = resultPattern then compileTests n s.c else none

theorem compileTupleTests_correct {n : Nat} {S : Sorts} {s : Span} {c : Circuit n}
    (h : compileTupleTests n s = some c) (values : Fin n → Bool) :
    c.eval values = true ↔ pairOf values ∈ s.denAt S.interp := by
  unfold compileTupleTests at h
  split at h
  · rename_i hshape
    obtain ⟨hl, hr⟩ := hshape
    constructor
    · intro hc
      let σ (i : Nat) : GTerm := if hi : i < n then bitTerm (values ⟨i, hi⟩) else bitTerm false
      have hσ : Realizes values σ := by
        intro i
        simp [σ, i.isLt]
      refine ⟨σ, ?_, by rw [hr]; rfl, (compileTests_correct h hσ).mp hc⟩
      rw [hl]
      exact ((tuple_iff values σ).mpr hσ).symm
    · rintro ⟨σ, hpL, _, hs⟩
      have hσ : Realizes values σ := by
        apply (tuple_iff values σ).mp
        rw [← hl]
        exact hpL.symm
      exact (compileTests_correct h hσ).mpr hs
  · contradiction

def compileSpan (n : Nat) (s : Span) : Option (Circuit n) :=
  if s.l = tuplePattern n ∧ s.r = resultPattern ∧ s.c.take n = guards n
  then compileTests n (s.c.drop n)
  else none

private theorem compileSpan_correct {n : Nat} {S : Sorts} {s : Span} {c : Circuit n}
    (hS : S.lookup "bit" = some bitDeclaration) (h : compileSpan n s = some c) :
    (∀ p ∈ s.denAt S.interp, p ∈ Domain n) ∧
      (∀ values, c.eval values = true ↔ pairOf values ∈ s.denAt S.interp) := by
  unfold compileSpan at h
  split at h
  · rename_i hshape
    obtain ⟨hl, hr, hguard⟩ := hshape
    have hstore : s.c = guards n ++ s.c.drop n := by
      rw [← hguard, List.take_append_drop]
    constructor
    · rintro p ⟨σ, hpL, hpR, hc⟩
      have hg : ∀ item ∈ guards n, item.bind σ ∈ S.interp := by
        intro item hi
        apply hc
        rw [hstore]
        exact List.mem_append_left _ hi
      obtain ⟨values, hv⟩ := finiteValuation hS hg
      refine ⟨values, Prod.ext ?_ ?_⟩
      · rw [hpL, hl]
        exact ((tuple_iff values σ).mpr hv).symm
      · rw [hpR, hr]
        rfl
    · intro values
      constructor
      · intro hc
        let σ (i : Nat) : GTerm := if hi : i < n then bitTerm (values ⟨i, hi⟩) else bitTerm false
        have hσ : Realizes values σ := by
          intro i
          simp [σ, i.isLt]
        refine ⟨σ, ?_, by rw [hr]; rfl, ?_⟩
        · rw [hl]
          exact ((tuple_iff values σ).mpr hσ).symm
        · intro p hp
          rw [hstore, List.mem_append] at hp
          rcases hp with hp | hp
          · exact ((guarded_iff σ hS).mpr (fun i => ⟨values i, hσ i⟩)) p hp
          · exact (compileTests_correct h hσ).mp hc p hp
      · rintro ⟨σ, hpL, _, hs⟩
        have hσ : Realizes values σ := by
          apply (tuple_iff values σ).mp
          rw [← hl]
          exact hpL.symm
        apply (compileTests_correct h hσ).mpr
        intro p hp
        exact hs p (hstore ▸ List.mem_append_right _ hp)
  · contradiction

def disjoin {n : Nat} (a b : Circuit n) : Circuit n :=
  .neg (.conj (.neg a) (.neg b))

private theorem disjoin_eval {n : Nat} (a b : Circuit n) (values : Fin n → Bool) :
    (disjoin a b).eval values = (a.eval values || b.eval values) := by
  simp [disjoin, Circuit.eval, Bool.not_and]

def compileRel (n : Nat) : Rel → Option (Circuit n)
  | .zero => some (.const false)
  | .span s => compileSpan n s
  | .and a b => do
    let left ← compileRel n a
    let right ← compileRel n b
    some (.conj left right)
  | .or a b => do
    let left ← compileRel n a
    let right ← compileRel n b
    some (disjoin left right)
  | .seq .. | .conv .. | .call .. => none

/-- Recognize and compile a guarded Boolean source expression. Failure
requests the general evaluator. -/
def compile (P : Program) (n : Nat) (q : Rel) : Option (Circuit n) :=
  if P.sorts.lookup "bit" = some bitDeclaration then compileRel n q else none

private theorem compileRel_correct {P : Program} {n : Nat} {q : Rel} {c : Circuit n}
    (hP : P.sorts.lookup "bit" = some bitDeclaration) (h : compileRel n q = some c) :
    (∀ p ∈ P.pairs q, p ∈ Domain n) ∧
      (∀ values, c.eval values = true ↔ pairOf values ∈ P.pairs q) := by
  induction q generalizing c with
  | zero =>
    cases h
    change (∀ p ∈ (∅ : PRel), p ∈ Domain n) ∧
      (∀ values, (Circuit.const false).eval values = true ↔ pairOf values ∈ (∅ : PRel))
    simp [Circuit.eval]
  | span s => exact compileSpan_correct hP h
  | seq _ _ _ _ | conv _ _ | call _ => simp [compileRel] at h
  | and left right ihL ihR =>
    cases hL : compileRel n left with
    | none => simp [compileRel, hL] at h
    | some a =>
      cases hR : compileRel n right with
      | none => simp [compileRel, hL, hR] at h
      | some b =>
        have hc : .conj a b = c := by simpa [compileRel, hL, hR] using h
        subst c
        obtain ⟨hdL, heL⟩ := ihL hL
        obtain ⟨_, heR⟩ := ihR hR
        change (∀ p ∈ P.pairs left ∩ P.pairs right, p ∈ Domain n) ∧
          (∀ values, (a.conj b).eval values = true ↔ pairOf values ∈ P.pairs left ∩ P.pairs right)
        refine ⟨fun p hp => hdL p hp.1, fun values => ?_⟩
        simp only [Circuit.eval, Bool.and_eq_true, heL values, heR values, Set.mem_inter_iff]
  | or left right ihL ihR =>
    cases hL : compileRel n left with
    | none => simp [compileRel, hL] at h
    | some a =>
      cases hR : compileRel n right with
      | none => simp [compileRel, hL, hR] at h
      | some b =>
        have hc : disjoin a b = c := by simpa [compileRel, hL, hR] using h
        subst c
        obtain ⟨hdL, heL⟩ := ihL hL
        obtain ⟨hdR, heR⟩ := ihR hR
        change (∀ p ∈ P.pairs left ∪ P.pairs right, p ∈ Domain n) ∧
          (∀ values, (disjoin a b).eval values = true ↔ pairOf values ∈ P.pairs left ∪ P.pairs right)
        refine ⟨fun p hp => hp.elim (hdL p) (hdR p), fun values => ?_⟩
        simp only [disjoin_eval, Bool.or_eq_true, heL values, heR values, Set.mem_union]

/-- An accepted query has no pairs outside the finite Boolean domain, and
the circuit decides membership of every decoded ground pair. -/
theorem compile_correct {P : Program} {n : Nat} {q : Rel} {c : Circuit n}
    (h : compile P n q = some c) :
    (∀ p ∈ P.pairs q, p ∈ Domain n) ∧
      (∀ values, c.eval values = true ↔ pairOf values ∈ P.pairs q) := by
  unfold compile at h
  split at h
  · rename_i hP
    exact compileRel_correct hP h
  · contradiction

/-- A successful compilation supplies the finite solver's executable
decoder and machine-checked domain and membership evidence. -/
def encoding {P : Program} {n : Nat} {q : Rel} {c : Circuit n}
    (h : compile P n q = some c) : Encoding c (Domain n) (P.pairs q) where
  decode := decode n
  decoded_in_domain bits _ := ⟨FiniteSolver.assignment bits, rfl⟩
  covers_domain := by
    rintro _ ⟨values, rfl⟩
    exact ⟨List.ofFn values, List.length_ofFn, by simp only [decode, FiniteSolver.assignment_ofFn]⟩
  exact_membership bits _ := (compile_correct h).2 (FiniteSolver.assignment bits)

/-- The finite solver can refute the entire accepted source query. -/
theorem solve_none_iff {P : Program} {n : Nat} {q : Rel} {c : Circuit n}
    (h : compile P n q = some c) :
    FiniteSolver.solveEncoded (encoding h) = none ↔ P.pairs q = ∅ := by
  rw [FiniteSolver.solveEncoded_none_iff_unrestricted (encoding h) (compile_correct h).1]
  constructor
  · intro hn
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hp => hn ⟨p, hp⟩
  · rintro he ⟨p, hp⟩
    rw [he] at hp
    exact hp

/-- Results of the certified fragment decision. -/
inductive Decision where
  | unsupported
  | refuted
  | witness (pair : GTerm × GTerm)
  deriving DecidableEq, Repr

/-- Compile and solve a query, or request the general evaluator. -/
def decideSource (P : Program) (n : Nat) (q : Rel) : Decision :=
  match compile P n q with
  | none => .unsupported
  | some c =>
    match FiniteSolver.solve c with
    | none => .refuted
    | some bits => .witness (decode n bits)

/-- A witness belongs to the unbounded source semantics. A refutation
certifies that its source relation is empty. -/
theorem decideSource_spec (P : Program) (n : Nat) (q : Rel) :
    match decideSource P n q with
    | .unsupported => compile P n q = none
    | .refuted => P.pairs q = ∅
    | .witness p => p ∈ P.pairs q := by
  cases hc : compile P n q with
  | none => simp [decideSource, hc]
  | some c =>
    cases hs : FiniteSolver.solve c with
    | none =>
      have hnone : FiniteSolver.solveEncoded (encoding hc) = none := by
        simp [FiniteSolver.solveEncoded, hs]
      simpa only [decideSource, hc, hs] using (solve_none_iff hc).mp hnone
    | some bits =>
      have hsome : FiniteSolver.solveEncoded (encoding hc) = some (decode n bits) := by
        simp [FiniteSolver.solveEncoded, hs, encoding]
      simp only [decideSource, hc, hs]
      exact (FiniteSolver.solveEncoded_some (encoding hc) hsome).2

section Examples

private def exampleProgram : Program := ⟨[], [("bit", bitDeclaration)]⟩

private def exampleSpan (n : Nat) (constraints : List Pat) : Rel :=
  .rw (tuplePattern n) resultPattern (guards n ++ constraints)

private def outside : Rel := .rw (.sym "outside") (.sym "unit")

-- The pin and parity together give the only satisfying pair.
example : decideSource exampleProgram 2
    (.and (exampleSpan 2 [opposite 0 1]) (exampleSpan 2 [pin 0 false])) =
    .witness (decode 2 [false, true]) := by decide

-- Equal pins cannot meet the opposite-bit test.
example : decideSource exampleProgram 2
    (.and (exampleSpan 2 [opposite 0 1]) (exampleSpan 2 [pin 0 false, pin 1 false])) =
    .refuted := by decide

-- A second union branch can supply a distinct admissible assignment.
example : decideSource exampleProgram 2
    (.or (exampleSpan 2 [opposite 0 0]) (exampleSpan 2 [pin 0 false, pin 1 false])) =
    .witness (decode 2 [false, false]) := by decide

-- A branch admitting an out-of-domain witness prevents finite refutation.
example : decideSource exampleProgram 2
    (.or (exampleSpan 2 [opposite 0 0]) outside) = .unsupported := by decide

example : ((.sym "outside", .sym "unit") : GTerm × GTerm) ∈
    exampleProgram.pairs (.or (exampleSpan 2 [opposite 0 0]) outside) := by
  exact Or.inr ⟨fun _ => .sym "unit", rfl, rfl, by simp⟩

-- Out-of-range variables and missing coordinate guards are unsupported.
example : decideSource exampleProgram 2 (exampleSpan 2 [pin 2 false]) = .unsupported := by decide

example : decideSource exampleProgram 2 (.rw (tuplePattern 2) resultPattern) =
    .unsupported := by decide

end Examples

end RwLog.Optimized.FiniteSource
