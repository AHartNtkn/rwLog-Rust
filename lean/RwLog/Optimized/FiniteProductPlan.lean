import RwLog.Optimized.FiniteFactors
import RwLog.Optimized.FiniteSource

/-!
# Compact products for guarded Boolean tuple spans

A coordinate retains both bits, one pinned bit, or no bit after a conflict.
The checked span compiler accepts only local pins. Its factor view gives all
permitted assignments, and a witness only scans the stored factors.
-/

namespace RwLog.Optimized.FiniteProductPlan

open FiniteFactors (Accepts)
open FiniteSolver (Circuit assignment)
open FiniteSource (tuplePattern resultPattern guards pairOf decode bitDeclaration)

inductive Slot where
  | free
  | fixed (value : Bool)
  | conflict
  deriving DecidableEq, Repr

def Slot.factor : Slot → List Bool
  | .free => [false, true]
  | .fixed bit => [bit]
  | .conflict => []

private def Slot.pin (slot : Slot) (required : Bool) : Slot :=
  match slot with
  | .free => .fixed required
  | .fixed previous => if previous = required then slot else .conflict
  | .conflict => .conflict

private theorem Slot.mem_pin (slot : Slot) (required bit : Bool) :
    bit ∈ (slot.pin required).factor ↔ bit ∈ slot.factor ∧ bit = required := by
  cases slot with
  | fixed previous => cases previous <;> cases required <;> cases bit <;> decide
  | free | conflict => cases required <;> cases bit <;> decide

/-- A coordinate pin with its index checked against the tuple width. -/
structure Pin (n : Nat) where
  index : Fin n
  value : Bool
  deriving DecidableEq, Repr

def Pin.source {n : Nat} (p : Pin n) : Pat := FiniteSource.pin p.index.val p.value

abbrev Plan (n : Nat) := Vector Slot n

def unrestricted (n : Nat) : Plan n := Vector.replicate n .free

/-- The common Cartesian factor representation of the indexed plan. -/
def factors {n : Nat} (plan : Plan n) : FiniteFactors Bool :=
  List.ofFn (fun i => (plan.get i).factor)

def Agrees {n : Nat} (plan : Plan n) (values : Fin n → Bool) : Prop :=
  ∀ i, values i ∈ (plan.get i).factor

/-- The complete family of ground pairs, defined without enumeration. -/
def pairs {n : Nat} (plan : Plan n) : PRel :=
  {p | ∃ values : Fin n → Bool, Agrees plan values ∧ pairOf values = p}

private theorem accepts_ofFn_iff {n : Nat} (domains : Fin n → List Bool) (values : Fin n → Bool) :
    Accepts (List.ofFn domains) (List.ofFn values) ↔ ∀ i, values i ∈ domains i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, FiniteFactors.cons_accepts_cons, ih, Fin.forall_fin_succ]

theorem accepts_factors {n : Nat} (plan : Plan n) (values : Fin n → Bool) :
    Accepts (factors plan) (List.ofFn values) ↔ Agrees plan values :=
  accepts_ofFn_iff _ values

@[simp] theorem factors_length {n : Nat} (plan : Plan n) : (factors plan).length = n := by
  simp [factors]

/-- The factor view uses at most one factor and two candidate records per coordinate. -/
theorem factor_records_le {n : Nat} (plan : Plan n) : FiniteFactors.records (factors plan) ≤ 3 * n := by
  have width (i : Fin n) : ((plan.get i).factor).length ≤ 2 := by
    cases plan.get i <;> simp [Slot.factor]
  have bound (xs : FiniteFactors Bool) (h : ∀ x ∈ xs, x.length ≤ 2) :
      FiniteFactors.records xs ≤ 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (by intro v hv; exact h v (by simp [hv]))
      simp only [FiniteFactors.records, List.length_cons]
      omega
  have hb := bound (factors plan) (by
    simp only [factors, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact width i)
  simpa only [factors_length] using hb

/-- Narrow one bounded coordinate and preserve the other slots. -/
def applyPin {n : Nat} (plan : Plan n) (p : Pin n) : Plan n :=
  plan.set p.index.val ((plan.get p.index).pin p.value) p.index.isLt

theorem applyPin_exact {n : Nat} (plan : Plan n) (p : Pin n) (values : Fin n → Bool) :
    Agrees (applyPin plan p) values ↔ Agrees plan values ∧ values p.index = p.value := by
  have same : (applyPin plan p).get p.index = (plan.get p.index).pin p.value := by
    change (applyPin plan p)[p.index.val] = (plan.get p.index).pin p.value
    exact Vector.getElem_set_self p.index.isLt
  have other (i : Fin n) (hne : p.index ≠ i) : (applyPin plan p).get i = plan.get i := by
    have hne' : p.index.val ≠ i.val := fun h => hne (Fin.ext h)
    change (applyPin plan p)[i.val] = plan[i.val]
    exact Vector.getElem_set_ne p.index.isLt i.isLt hne'
  constructor
  · intro h
    have hp := h p.index
    rw [same, Slot.mem_pin] at hp
    refine ⟨fun i => ?_, hp.2⟩
    by_cases he : p.index = i
    · subst i
      exact hp.1
    · rw [← other i he]
      exact h i
  · rintro ⟨h, hp⟩ i
    by_cases he : p.index = i
    · subst i
      rw [same, Slot.mem_pin]
      exact ⟨h _, hp⟩
    · rw [other i he]
      exact h i

/-- Apply and count elementary indexed restrictions in source order. -/
def restrict {n : Nat} (plan : Plan n) : List (Pin n) → Plan n × Nat
  | [] => (plan, 0)
  | pin :: rest =>
    let tail := restrict (applyPin plan pin) rest
    (tail.1, tail.2 + 1)

theorem restrict_exact {n : Nat} (plan : Plan n) (pins : List (Pin n)) (values : Fin n → Bool) :
    Agrees (restrict plan pins).1 values ↔
      Agrees plan values ∧ ∀ pin ∈ pins, values pin.index = pin.value := by
  induction pins generalizing plan with
  | nil => simp [restrict]
  | cons pin pins ih =>
    simp [restrict, ih, applyPin_exact, List.mem_cons, or_imp, forall_and, and_assoc]

theorem restrict_work {n : Nat} (plan : Plan n) (pins : List (Pin n)) :
    (restrict plan pins).2 = pins.length := by
  induction pins generalizing plan with
  | nil => rfl
  | cons pin pins ih => simp [restrict, ih]

private theorem unrestricted_agrees {n : Nat} (values : Fin n → Bool) : Agrees (unrestricted n) values := by
  intro i
  change values i ∈ ((unrestricted n)[i.val]).factor
  simp only [unrestricted, Vector.getElem_replicate, Slot.factor]
  cases values i <;> decide

theorem unrestricted_factors (n : Nat) : factors (unrestricted n) = FiniteFactors.booleanProduct n := by
  apply List.ext_getElem (by simp [FiniteFactors.booleanProduct])
  intro i hi hj
  simp [factors, unrestricted, Vector.get, Slot.factor, FiniteFactors.booleanProduct]

/-- Recognize a disequality pin against the opposite bit constructor. -/
def readPin (n : Nat) : Pat → Option (Pin n)
  | .app (.app (.sym op) (.var i)) (.sym literal) =>
    if op = neSym then
      if hi : i < n then
        if literal = "bit0" then some ⟨⟨i, hi⟩, true⟩
        else if literal = "bit1" then some ⟨⟨i, hi⟩, false⟩ else none
      else none
    else none
  | _ => none

private theorem readPin_sound {n : Nat} {p : Pat} {pin : Pin n} (h : readPin n p = some pin) :
    p = pin.source := by
  unfold readPin at h
  split at h
  · rename_i op i literal
    split at h
    · rename_i hop
      subst op
      split at h
      · split at h
        · rename_i hzero
          subst literal
          cases h
          rfl
        · split at h
          · rename_i hone
            subst literal
            cases h
            rfl
          · contradiction
      · contradiction
    · contradiction
  · contradiction

@[simp] private theorem readPin_source {n : Nat} (pin : Pin n) : readPin n pin.source = some pin := by
  obtain ⟨index, value⟩ := pin
  cases value <;> simp [Pin.source, FiniteSource.pin, readPin, index.isLt]

private def readPins (n : Nat) : List Pat → Option (List (Pin n))
  | [] => some []
  | p :: ps => do
    let pin ← readPin n p
    let rest ← readPins n ps
    some (pin :: rest)

private theorem readPins_sound {n : Nat} {cs : List Pat} {pins : List (Pin n)}
    (h : readPins n cs = some pins) : cs = pins.map Pin.source := by
  induction cs generalizing pins with
  | nil => cases h; rfl
  | cons c cs ih =>
    cases hc : readPin n c with
    | none => simp [readPins, hc] at h
    | some pin =>
      cases hrs : readPins n cs with
      | none => simp [readPins, hc, hrs] at h
      | some rest =>
        have he : pin :: rest = pins := by simpa [readPins, hc, hrs] using h
        subst pins
        exact congrArg₂ List.cons (readPin_sound hc) (ih hrs)

@[simp] private theorem readPins_sources {n : Nat} (pins : List (Pin n)) :
    readPins n (pins.map Pin.source) = some pins := by
  induction pins with
  | nil => rfl
  | cons pin pins ih => simp [readPins, ih]

private def pinCircuit {n : Nat} (p : Pin n) : Circuit n :=
  .xor (.input p.index) (.const (!p.value))

private theorem compileTest_pin {n : Nat} (p : Pin n) :
    FiniteSource.compileTest n p.source = some (pinCircuit p) := by
  obtain ⟨index, value⟩ := p
  cases value <;> simp [Pin.source, FiniteSource.pin, pinCircuit, FiniteSource.compileTest,
    FiniteSource.readOperand, FiniteSource.Operand.circuit, index.isLt]

private def pinConjunction {n : Nat} : List (Pin n) → Circuit n
  | [] => .const true
  | p :: ps => .conj (pinCircuit p) (pinConjunction ps)

private theorem compileTests_pins {n : Nat} (pins : List (Pin n)) :
    FiniteSource.compileTests n (pins.map Pin.source) = some (pinConjunction pins) := by
  induction pins with
  | nil => rfl
  | cons p ps ih => simp [FiniteSource.compileTests, compileTest_pin, pinConjunction, ih]

private theorem eval_pinConjunction {n : Nat} (pins : List (Pin n)) (values : Fin n → Bool) :
    (pinConjunction pins).eval values = true ↔ ∀ pin ∈ pins, values pin.index = pin.value := by
  have hp (p : Pin n) : (pinCircuit p).eval values = true ↔ values p.index = p.value := by
    unfold pinCircuit
    simp only [Circuit.eval]
    cases values p.index <;> cases p.value <;> decide
  induction pins with
  | nil => simp [pinConjunction, Circuit.eval]
  | cons p ps ih =>
    simp [pinConjunction, Circuit.eval, Bool.and_eq_true, hp, ih, List.mem_cons, or_imp, forall_and]

/-- Recognize an exact guarded tuple span and compile its local restrictions.
The returned count records one factor update per accepted pin. -/
def compile (P : Program) (n : Nat) (s : Span) : Option (Plan n × Nat) := do
  if P.sorts.lookup "bit" = some bitDeclaration ∧ s.l = tuplePattern n ∧
      s.r = resultPattern ∧ s.c.take n = guards n then
    let pins ← readPins n (s.c.drop n)
    some (restrict (unrestricted n) pins)
  else none

/-- The successful product compiler preserves the entire source span relation. -/
theorem compile_correct {P : Program} {n : Nat} {s : Span} {out : Plan n × Nat}
    (h : compile P n s = some out) : pairs out.1 = P.pairs (.span s) := by
  unfold compile at h
  split at h
  · rename_i shape
    obtain ⟨hs, hl, hr, hg⟩ := shape
    cases hread : readPins n (s.c.drop n) with
    | none => simp [hread] at h
    | some pins =>
      have he : restrict (unrestricted n) pins = out := by simpa [hread] using h
      subst out
      have hmodel : FiniteSource.compile P n (.span s) = some (pinConjunction pins) := by
        simp [FiniteSource.compile, hs, FiniteSource.compileRel, FiniteSource.compileSpan,
          hl, hr, hg, readPins_sound hread, compileTests_pins]
      have hsource := FiniteSource.compile_correct hmodel
      ext p
      constructor
      · rintro ⟨values, hv, rfl⟩
        apply (hsource.2 values).mp
        exact (eval_pinConjunction pins values).mpr ((restrict_exact _ pins values).mp hv).2
      · intro hp
        obtain ⟨values, rfl⟩ := hsource.1 p hp
        refine ⟨values, (restrict_exact _ pins values).mpr ⟨unrestricted_agrees values, ?_⟩, rfl⟩
        exact (eval_pinConjunction pins values).mp ((hsource.2 values).mpr hp)
  · contradiction

/-- Canonical source span for a list of pin constraints. -/
def pinnedSpan {n : Nat} (pins : List (Pin n)) : Span :=
  ⟨tuplePattern n, resultPattern, guards n ++ pins.map Pin.source⟩

theorem compile_pinnedSpan {P : Program} {n : Nat} (pins : List (Pin n))
    (h : P.sorts.lookup "bit" = some bitDeclaration) :
    compile P n (pinnedSpan pins) = some (restrict (unrestricted n) pins) := by
  have hg : (guards n).length = n := by simp [guards]
  simp [compile, pinnedSpan, h, List.take_left' hg, List.drop_left' hg]

private theorem ofFn_assignment {n : Nat} {bits : List Bool} (h : bits.length = n) :
    List.ofFn (assignment (n := n) bits) = bits := by
  subst n
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [assignment, hj]

/-- Factor lists and source pairs agree after decoding a tuple's bits. -/
theorem pairs_decoded {n : Nat} (plan : Plan n) (p : GTerm × GTerm) :
    p ∈ pairs plan ↔ ∃ bits, Accepts (factors plan) bits ∧ decode n bits = p := by
  constructor
  · rintro ⟨values, hv, rfl⟩
    exact ⟨List.ofFn values, (accepts_factors plan values).mpr hv,
      by simp only [decode, FiniteSolver.assignment_ofFn]⟩
  · rintro ⟨bits, hb, rfl⟩
    have hn : bits.length = n := hb.length_eq.trans (factors_length plan)
    refine ⟨assignment bits, (accepts_factors plan _).mp ?_, rfl⟩
    rw [ofFn_assignment hn]
    exact hb

/-- Inspect one factor at a time. A nonempty factor supplies its first bit. -/
private def pick : FiniteFactors Bool → Option (List Bool) × Nat
  | [] => (some [], 0)
  | [] :: _ => (none, 1)
  | (first :: _) :: rest =>
    let (tail, work) := pick rest
    (tail.map (List.cons first), work + 1)

private theorem pick_spec (fs : FiniteFactors Bool) :
    (pick fs).2 ≤ fs.length ∧
      match (pick fs).1 with
      | none => ∀ bits, ¬ Accepts fs bits
      | some bits => Accepts fs bits ∧ (pick fs).2 = fs.length := by
  induction fs with
  | nil => exact ⟨Nat.le_refl _, .nil, rfl⟩
  | cons factor rest ih =>
    cases factor with
    | nil =>
      refine ⟨by simp [pick], ?_⟩
      intro bits hb
      cases bits <;> simp at hb
    | cons first candidates =>
      obtain ⟨hb, ih⟩ := ih
      cases he : pick rest with
      | mk output work =>
        rw [he] at hb ih
        cases output with
        | none =>
          refine ⟨by simpa [pick, he] using Nat.succ_le_succ hb, ?_⟩
          simp only [pick, he, Option.map_none]
          intro bits hb
          cases hb with
          | cons _ ht => exact ih _ ht
        | some bits =>
          refine ⟨by simpa [pick, he] using Nat.succ_le_succ hb, ?_⟩
          simp only [pick, he, Option.map_some]
          exact ⟨.cons (by simp) ih.1, congrArg (· + 1) ih.2⟩

/-- Decode a first satisfying tuple and count inspected factors. -/
def witness {n : Nat} (plan : Plan n) : Option (GTerm × GTerm) × Nat :=
  let (bits, work) := pick (factors plan)
  (bits.map (decode n), work)

/-- A witness belongs to the whole product. A failed scan proves the product
empty. A successful scan inspects exactly one factor per coordinate. -/
theorem witness_exact {n : Nat} (plan : Plan n) :
    (witness plan).2 ≤ n ∧
      match (witness plan).1 with
      | none => pairs plan = ∅
      | some p => p ∈ pairs plan ∧ (witness plan).2 = n := by
  obtain ⟨hb, hs⟩ := pick_spec (factors plan)
  rw [factors_length] at hb
  cases he : pick (factors plan) with
  | mk output work =>
    rw [he] at hb hs
    cases output with
    | none =>
      refine ⟨by simpa [witness, he] using hb, ?_⟩
      simp only [witness, he, Option.map_none]
      ext p
      simp only [Set.mem_empty_iff_false, iff_false, pairs_decoded]
      rintro ⟨bits, ha, _⟩
      exact hs bits ha
    | some bits =>
      refine ⟨by simpa [witness, he] using hb, ?_⟩
      simp only [witness, he, Option.map_some]
      exact ⟨(pairs_decoded plan _).mpr ⟨bits, hs.1, rfl⟩, hs.2.trans (factors_length plan)⟩

/-- Successful recognition charges exactly one coordinate update for each
post-guard constraint in the source store. -/
theorem compile_work {P : Program} {n : Nat} {s : Span} {out : Plan n × Nat}
    (h : compile P n s = some out) : out.2 = s.c.length - n := by
  unfold compile at h
  split at h
  · cases hread : readPins n (s.c.drop n) with
    | none => simp [hread] at h
    | some pins =>
      have he : restrict (unrestricted n) pins = out := by simpa [hread] using h
      subst out
      have hn := congrArg List.length (readPins_sound hread)
      simpa only [restrict_work, List.length_drop, List.length_map] using hn.symm
  · contradiction

/-- Materialize the Cartesian product only when explicitly enumerating it. -/
def enumerate {n : Nat} (plan : Plan n) : List (GTerm × GTerm) :=
  (FiniteFactors.enumerate (factors plan)).map (decode n)

theorem mem_enumerate {n : Nat} (plan : Plan n) (p : GTerm × GTerm) :
    p ∈ enumerate plan ↔ p ∈ pairs plan := by
  simp only [enumerate, List.mem_map, FiniteFactors.mem_enumerate, pairs_decoded]

private theorem bitTerm_injective : Function.Injective FiniteSource.bitTerm := by
  intro x y
  cases x <;> cases y <;> decide

private theorem pairOf_injective (n : Nat) : Function.Injective (@pairOf n) := by
  intro x y he
  have hfst := congrArg Prod.fst he
  have ha := (Term.mk_inj hfst).2
  funext i
  apply bitTerm_injective
  have h := congrArg (fun xs : List GTerm => xs[i.val]?) ha
  simpa [List.getElem?_ofFn, i.isLt] using h

private theorem decode_inj {n : Nat} {xs ys : List Bool} (hx : xs.length = n) (hy : ys.length = n)
    (h : decode n xs = decode n ys) : xs = ys := by
  have hb : assignment (n := n) xs = assignment ys := pairOf_injective n h
  rw [← ofFn_assignment hx, ← ofFn_assignment hy, hb]

/-- The unrestricted symbolic plan denotes all `2^n` distinct decoded pairs
while its stored factor representation has `3*n` records. -/
theorem unrestricted_exact (n : Nat) :
    pairs (unrestricted n) = FiniteSource.Domain n ∧
      (enumerate (unrestricted n)).length = 2 ^ n ∧ (enumerate (unrestricted n)).Nodup ∧
      FiniteFactors.records (factors (unrestricted n)) = 3 * n := by
  have hp : pairs (unrestricted n) = FiniteSource.Domain n := by
    ext p
    exact ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, unrestricted_agrees v, h⟩⟩
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp [enumerate, unrestricted_factors, FiniteFactors.booleanProduct_enumerate_length]
  · rw [enumerate, unrestricted_factors]
    apply List.Nodup.map_on (d := FiniteFactors.booleanProduct_enumerate_nodup n)
    intro xs hxs ys hys he
    have hx := (FiniteFactors.booleanProduct_accepts_iff n xs).mp (FiniteFactors.mem_enumerate.mp hxs)
    have hy := (FiniteFactors.booleanProduct_accepts_iff n ys).mp (FiniteFactors.mem_enumerate.mp hys)
    exact decode_inj hx hy he
  · rw [unrestricted_factors, FiniteFactors.booleanProduct_records]

/-- Guarded source with no pins denotes the entire Boolean tuple domain. -/
theorem unpinned_source (P : Program) (n : Nat) (hs : P.sorts.lookup "bit" = some bitDeclaration) :
    compile P n (pinnedSpan (n := n) []) = some (unrestricted n, 0) ∧
      P.pairs (.span (pinnedSpan (n := n) [])) = FiniteSource.Domain n := by
  have hc : compile P n (pinnedSpan (n := n) []) = some (unrestricted n, 0) := compile_pinnedSpan [] hs
  exact ⟨hc, (compile_correct hc).symm.trans (unrestricted_exact n).1⟩

def fullPins {n : Nat} (values : Fin n → Bool) : List (Pin n) :=
  List.ofFn fun i => ⟨i, values i⟩

private theorem agrees_fullPins {n : Nat} (values candidate : Fin n → Bool) :
    Agrees (restrict (unrestricted n) (fullPins values)).1 candidate ↔ candidate = values := by
  rw [restrict_exact]
  constructor
  · rintro ⟨_, h⟩
    funext i
    exact h ⟨i, values i⟩ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro rfl
    refine ⟨unrestricted_agrees _, fun pin hp => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rfl

private theorem fullPins_factors {n : Nat} (values : Fin n → Bool) :
    factors (restrict (unrestricted n) (fullPins values)).1 = List.ofFn (fun i => [values i]) := by
  let plan := (restrict (unrestricted n) (fullPins values)).1
  have hval : Agrees plan values := (agrees_fullPins values values).mpr rfl
  have hfixed (i : Fin n) : (plan.get i).factor = [values i] := by
    have single (b : Bool) (hb : b ∈ (plan.get i).factor) : b = values i := by
      let changed := Function.update values i b
      have hc : Agrees plan changed := by
        intro j
        by_cases h : j = i
        · subst j
          simpa [changed] using hb
        · simpa [changed, Function.update_of_ne h] using hval j
      have hsame := (agrees_fullPins values changed).mp hc
      simpa [changed] using congrFun hsame i
    have hi := hval i
    cases hs : plan.get i with
    | conflict => simp [hs, Slot.factor] at hi
    | fixed bit =>
      exact congrArg List.singleton (single bit (by simp [hs, Slot.factor]))
    | free =>
      have hbad := single (!values i) (by rw [hs]; cases values i <;> decide)
      have hne : (!values i) ≠ values i := by cases values i <;> decide
      exact (hne hbad).elim
  unfold factors
  exact congrArg List.ofFn (funext hfixed)

private theorem singleton_records (values : List Bool) :
    FiniteFactors.records (values.map List.singleton) = 2 * values.length := by
  induction values with
  | nil => rfl
  | cons b bs ih => simp [FiniteFactors.records, ih, Nat.mul_succ, List.singleton]

/-- Fixing each coordinate once in the source store yields a singleton.
The compilation charges `n` indexed restrictions, the witness inspects `n`
factors, and the final product stores exactly `2*n` factor/candidate records.
The indexed state itself contains `n` slots. -/
theorem fully_pinned {P : Program} {n : Nat} (values : Fin n → Bool)
    (hsort : P.sorts.lookup "bit" = some bitDeclaration) :
    ∃ plan, compile P n (pinnedSpan (fullPins values)) = some (plan, n) ∧
      P.pairs (.span (pinnedSpan (fullPins values))) = {pairOf values} ∧
      witness plan = (some (pairOf values), n) ∧ FiniteFactors.records (factors plan) = 2 * n := by
  let plan := (restrict (unrestricted n) (fullPins values)).1
  have hw : (restrict (unrestricted n) (fullPins values)).2 = n := by
    simp [restrict_work, fullPins]
  have hcompile : compile P n (pinnedSpan (fullPins values)) = some (plan, n) := by
    simpa only [← hw, plan, Prod.eta] using compile_pinnedSpan (fullPins values) hsort
  have hp : pairs plan = {pairOf values} := by
    ext p
    change (∃ candidate, Agrees plan candidate ∧ pairOf candidate = p) ↔ p = pairOf values
    constructor
    · rintro ⟨candidate, hc, rfl⟩
      rw [(agrees_fullPins values candidate).mp hc]
    · intro he
      exact ⟨values, (agrees_fullPins values values).mpr rfl, he.symm⟩
  have hrecord : FiniteFactors.records (factors plan) = 2 * n := by
    rw [fullPins_factors values]
    simpa only [List.map_ofFn, List.length_ofFn, Function.comp_def, List.singleton] using singleton_records (List.ofFn values)
  refine ⟨plan, hcompile, (compile_correct hcompile).symm.trans hp, ?_, hrecord⟩
  have hchoose := (witness_exact plan).2
  cases hwit : witness plan with
  | mk output work =>
    rw [hwit] at hchoose
    cases output with
    | none =>
      have hsome : pairOf values ∈ pairs plan := by rw [hp]; simp
      rw [hchoose] at hsome
      exact hsome.elim
    | some p =>
      have he := hchoose.1
      rw [hp, Set.mem_singleton_iff] at he
      have hc : work = n := hchoose.2
      rw [he, hc]

/-- A subsequent checked pin batch intersects an existing product with the
relation of its own guarded source span. -/
theorem incremental_source_restrict {P : Program} {n : Nat} (plan : Plan n) (pins : List (Pin n))
    (hsort : P.sorts.lookup "bit" = some bitDeclaration) :
    pairs (restrict plan pins).1 = pairs plan ∩ P.pairs (.span (pinnedSpan pins)) := by
  rw [← compile_correct (compile_pinnedSpan pins hsort)]
  ext p
  constructor
  · rintro ⟨values, h, rfl⟩
    obtain ⟨hprior, hpins⟩ := (restrict_exact plan pins values).mp h
    exact ⟨⟨values, hprior, rfl⟩,
      ⟨values, (restrict_exact _ pins values).mpr ⟨unrestricted_agrees _, hpins⟩, rfl⟩⟩
  · rintro ⟨⟨values, h, rfl⟩, candidate, hc, he⟩
    have hvalues := pairOf_injective n he
    subst candidate
    have hpins := (restrict_exact _ pins values).mp hc |>.2
    exact ⟨values, (restrict_exact plan pins values).mpr ⟨h, hpins⟩, rfl⟩

section Examples

private def program : Program := ⟨[], [("bit", bitDeclaration)]⟩

private def parity : Span :=
  ⟨tuplePattern 2, resultPattern, guards 2 ++ [FiniteSource.opposite 0 1]⟩

-- Coupled parity needs the circuit solver.
example : compile program 2 parity = none := by decide

example : (FiniteSource.compile program 2 (.span parity)).isSome = true := by decide

-- Opposite pins on the same coordinate make the plan empty.
example : (compile program 1 (pinnedSpan (n := 1) [⟨0, false⟩, ⟨0, true⟩])).map
    (fun (plan, work) => ((witness plan).1.isNone, work)) = some (true, 2) := by decide

-- The unrestricted plan stays compact with forty independent coordinates.
example : (compile program 40 (pinnedSpan (n := 40) [])).map
    (fun (plan, work) => (FiniteFactors.records (factors plan), work)) = some (120, 0) := by decide

private def alternating (i : Fin 40) : Bool := i.val % 2 == 0

-- Compilation, factor export and first witness require no product enumeration.
example : (compile program 40 (pinnedSpan (fullPins alternating))).map
    (fun (plan, updates) =>
      let (answer, scanned) := witness plan
      (FiniteFactors.records (factors plan), updates, answer.isSome, scanned)) =
      some (80, 40, true, 40) := by decide

end Examples

end RwLog.Optimized.FiniteProductPlan
