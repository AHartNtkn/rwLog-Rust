import Mathlib.Data.List.Basic
import RwLog.Trusted.Syntax

/-!
# Complete finite Boolean circuit solving

Variable indices carry their arity. Partial evaluation can close a branch
only when the same result holds for every completion of the known bits.
Unresolved states split on the next bit in a finite prefix.
-/

namespace RwLog.Optimized.FiniteSolver

inductive Circuit (n : Nat) where
  | const (value : Bool)
  | input (index : Fin n)
  | neg (arg : Circuit n)
  | conj (left right : Circuit n)
  | xor (left right : Circuit n)
  deriving Repr

variable {n : Nat}

/-- Evaluate a circuit on a total assignment. -/
def Circuit.eval : Circuit n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .input i, values => values i
  | .neg c, values => !(c.eval values)
  | .conj a b, values => a.eval values && b.eval values
  | .xor a b, values => Bool.xor (a.eval values) (b.eval values)

private def partialAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def partialXor : Option Bool → Option Bool → Option Bool
  | some a, some b => some (Bool.xor a b)
  | _, _ => none

/-- Propagate known values and absorbing false inputs through the circuit. -/
def Circuit.propagate : Circuit n → (Fin n → Option Bool) → Option Bool
  | .const b, _ => some b
  | .input i, known => known i
  | .neg c, known => (c.propagate known).map Bool.not
  | .conj a b, known => partialAnd (a.propagate known) (b.propagate known)
  | .xor a b, known => partialXor (a.propagate known) (b.propagate known)

/-- A total value agrees with a partial bit if the bit is still unknown or
records that value. -/
def Agrees (knownBit : Option Bool) (value : Bool) : Prop :=
  knownBit = none ∨ knownBit = some value

private theorem partialAnd_agrees {a b : Option Bool} {x y : Bool} (ha : Agrees a x) (hb : Agrees b y) :
    Agrees (partialAnd a b) (x && y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases x <;> cases y <;> simp [Agrees, partialAnd]

private theorem partialXor_agrees {a b : Option Bool} {x y : Bool} (ha : Agrees a x) (hb : Agrees b y) :
    Agrees (partialXor a b) (Bool.xor x y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Agrees, partialXor]

private theorem map_agrees {a : Option Bool} {b : Bool} (h : Agrees a b) (f : Bool → Bool) :
    Agrees (a.map f) (f b) := by
  rcases h with rfl | rfl <;> simp [Agrees]

/-- Every known result of propagation holds for all total extensions. -/
theorem Circuit.propagate_agrees (c : Circuit n) {known : Fin n → Option Bool} {values : Fin n → Bool}
    (h : ∀ i, Agrees (known i) (values i)) : Agrees (c.propagate known) (c.eval values) := by
  induction c with
  | const _ => exact Or.inr rfl
  | input i => exact h i
  | neg _ ih => exact map_agrees ih _
  | conj _ _ ihA ihB => exact partialAnd_agrees ihA ihB
  | xor _ _ ihA ihB => exact partialXor_agrees ihA ihB

theorem Circuit.propagate_sound {c : Circuit n} {known : Fin n → Option Bool} {values : Fin n → Bool}
    {b : Bool} (h : ∀ i, Agrees (known i) (values i)) (hb : c.propagate known = some b) :
    c.eval values = b := by
  have he := c.propagate_agrees h
  rw [hb] at he
  simpa [Agrees, eq_comm] using he

private theorem Circuit.propagate_total (c : Circuit n) {known : Fin n → Option Bool} {values : Fin n → Bool}
    (h : ∀ i, known i = some (values i)) : c.propagate known = some (c.eval values) := by
  induction c with
  | const _ => rfl
  | input i => exact h i
  | neg a ih => simp [Circuit.propagate, Circuit.eval, ih]
  | conj a b ihA ihB =>
    simp only [Circuit.propagate, Circuit.eval, ihA, ihB]
    cases a.eval values <;> cases b.eval values <;> rfl
  | xor a b ihA ihB => simp [Circuit.propagate, Circuit.eval, ihA, ihB, partialXor]

/-- Read a list of assigned bits. The solver's public results have exactly
`n` bits, so evaluation of a result never needs a missing-bit default. -/
def assignment (bits : List Bool) (i : Fin n) : Bool := bits[i.val]?.getD false

/-- A satisfying assignment gives one bit for every input and evaluates true. -/
def Satisfies (c : Circuit n) (bits : List Bool) : Prop :=
  bits.length = n ∧ c.eval (assignment bits) = true

private theorem prefix_agrees (fixed suffix : List Bool) (i : Fin n) :
    Agrees fixed[i.val]? (assignment (fixed ++ suffix) i) := by
  cases he : fixed[i.val]? with
  | none => exact Or.inl rfl
  | some b =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he
    exact Or.inr (by simp [assignment, List.getElem?_append_left hi, he])

private theorem known_total {bits : List Bool} (hlen : bits.length = n) (i : Fin n) :
    bits[i.val]? = some (assignment bits i) := by
  have hi : i.val < bits.length := hlen.symm ▸ i.isLt
  simp [assignment, List.getElem?_eq_getElem hi]

/-- Continue from a fixed prefix with the given number of undecided inputs.
The complete solver starts with an empty prefix and the circuit arity. -/
def solveFrom (c : Circuit n) (fixed : List Bool) (remaining : Nat) : Option (List Bool) × Nat :=
  match c.propagate (fun i => fixed[i.val]?) with
  | some true => (some (fixed ++ List.replicate remaining false), 1)
  | some false => (none, 1)
  | none =>
    match remaining with
    | 0 => (none, 1)
    | r + 1 =>
      let left := solveFrom c (fixed ++ [false]) r
      match left.1 with
      | some bits => (some bits, left.2 + 1)
      | none =>
        let right := solveFrom c (fixed ++ [true]) r
        (right.1, left.2 + right.2 + 1)
termination_by structural remaining

private def SuffixModel (c : Circuit n) (fixed : List Bool) (remaining : Nat) (suffix : List Bool) : Prop :=
  suffix.length = remaining ∧ c.eval (assignment (fixed ++ suffix)) = true

private def Correct (c : Circuit n) (fixed : List Bool) (remaining : Nat) : Option (List Bool) → Prop
  | some bits => ∃ suffix, bits = fixed ++ suffix ∧ SuffixModel c fixed remaining suffix
  | none => ¬ ∃ suffix, SuffixModel c fixed remaining suffix

private theorem child_witness {c : Circuit n} {fixed bits : List Bool} {remaining : Nat} {b : Bool}
    (h : Correct c (fixed ++ [b]) remaining (some bits)) : Correct c fixed (remaining + 1) (some bits) := by
  obtain ⟨suffix, hbits, hl, he⟩ := h
  exact ⟨b :: suffix, by simpa [List.append_assoc] using hbits, by simp [hl],
    by simpa [List.append_assoc] using he⟩

private theorem solveFrom_spec (c : Circuit n) (fixed : List Bool) (remaining : Nat)
    (hlen : fixed.length + remaining = n) : Correct c fixed remaining (solveFrom c fixed remaining).1 := by
  rw [solveFrom.eq_def]
  cases hp : c.propagate (fun i => fixed[i.val]?) with
  | some b =>
    cases b with
    | false =>
      intro h
      obtain ⟨suffix, _, he⟩ := h
      have hf := Circuit.propagate_sound (prefix_agrees fixed suffix) hp
      rw [he] at hf
      contradiction
    | true =>
      exact ⟨List.replicate remaining false, rfl, List.length_replicate,
        Circuit.propagate_sound (prefix_agrees fixed _) hp⟩
  | none =>
    cases remaining with
    | zero =>
      have h := c.propagate_total (known_total (by simpa using hlen))
      rw [hp] at h
      contradiction
    | succ r =>
      have hl := solveFrom_spec c (fixed ++ [false]) r (by simp; omega)
      cases hleft : (solveFrom c (fixed ++ [false]) r).1 with
      | some bits =>
        rw [hleft] at hl
        simpa only [hleft] using (child_witness hl)
      | none =>
        rw [hleft] at hl
        have hr := solveFrom_spec c (fixed ++ [true]) r (by simp; omega)
        cases hright : (solveFrom c (fixed ++ [true]) r).1 with
        | some bits =>
          rw [hright] at hr
          simpa only [hleft, hright] using (child_witness hr)
        | none =>
          rw [hright] at hr
          simp only [hleft, hright]
          rintro ⟨suffix, hs, he⟩
          cases suffix with
          | nil => simp at hs
          | cons b tail =>
            cases b
            · exact hl ⟨tail, by simpa using hs, by simpa [List.append_assoc] using he⟩
            · exact hr ⟨tail, by simpa using hs, by simpa [List.append_assoc] using he⟩
termination_by remaining

/-- Maximum number of visited nodes at a given number of unassigned bits. -/
def nodeBound : Nat → Nat
  | 0 => 1
  | k + 1 => nodeBound k + nodeBound k + 1

theorem nodeBound_eq (k : Nat) : nodeBound k = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nodeBound, ih, Nat.pow_succ 2 (k + 1)]
    have hp : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    omega

theorem solveFrom_visited_le (c : Circuit n) (fixed : List Bool) (remaining : Nat) :
    (solveFrom c fixed remaining).2 ≤ nodeBound remaining := by
  induction remaining generalizing fixed with
  | zero =>
    rw [solveFrom.eq_def]
    cases c.propagate (fun i => fixed[i.val]?) with
    | none => simp [nodeBound]
    | some b => cases b <;> simp [nodeBound]
  | succ r ih =>
    rw [solveFrom.eq_def]
    cases c.propagate (fun i => fixed[i.val]?) with
    | some b => cases b <;> simp [nodeBound]
    | none =>
      have hl := ih (fixed ++ [false])
      have hr := ih (fixed ++ [true])
      cases hleft : (solveFrom c (fixed ++ [false]) r).1 <;>
        simp only [hleft, nodeBound] <;> omega

/-- Decide finite circuit satisfiability, returning a witness and the number
of visited nodes. Every unresolved branch consumes one of the `n` inputs. -/
def solveWithWork (c : Circuit n) : Option (List Bool) × Nat := solveFrom c [] n

def solve (c : Circuit n) : Option (List Bool) := (solveWithWork c).1

/-- Each visited node performs one propagation. This bound counts circuit
passes and does not identify a pass with one primitive operation. -/
theorem solveWithWork_visited_le (c : Circuit n) : (solveWithWork c).2 ≤ 2 ^ (n + 1) - 1 := by
  exact nodeBound_eq n ▸ solveFrom_visited_le c [] n

theorem solve_some {c : Circuit n} {bits : List Bool} (h : solve c = some bits) : Satisfies c bits := by
  have hc := solveFrom_spec c [] n (by simp)
  change Correct c [] n (solve c) at hc
  rw [h] at hc
  obtain ⟨suffix, rfl, hm⟩ := hc
  exact hm

/-- A negative result refutes every total assignment of the declared arity. -/
theorem solve_none_iff (c : Circuit n) : solve c = none ↔ ¬ ∃ bits, Satisfies c bits := by
  cases hs : solve c with
  | none =>
    have hc := solveFrom_spec c [] n (by simp)
    change Correct c [] n (solve c) at hc
    rw [hs] at hc
    exact ⟨fun _ h => hc h, fun _ => rfl⟩
  | some bits =>
    have h : Satisfies c bits := solve_some hs
    constructor
    · intro hn; cases hn
    · exact fun hnone => (hnone ⟨bits, h⟩).elim

theorem assignment_ofFn (values : Fin n → Bool) : assignment (List.ofFn values) = values := by
  funext i
  simp [assignment, i.isLt]

/-- The decision covers every assignment function on the indexed inputs. -/
theorem solve_isSome_iff (c : Circuit n) : (solve c).isSome = true ↔ ∃ values, c.eval values = true := by
  cases hs : solve c with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨values, hv⟩
    apply (solve_none_iff c).mp hs
    exact ⟨List.ofFn values, List.length_ofFn, by simpa only [assignment_ofFn] using hv⟩
  | some bits =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨assignment bits, (solve_some hs).2⟩

section Transfer

variable {α : Type} {c : Circuit n} {domain accepts : α → Prop}

/-- The decoder enumerates precisely the declared source domain, and the
Boolean circuit decides source membership on that domain. -/
structure Encoding (c : Circuit n) (domain accepts : α → Prop) where
  decode : List Bool → α
  decoded_in_domain : ∀ bits, bits.length = n → domain (decode bits)
  covers_domain : ∀ value, domain value → ∃ bits, bits.length = n ∧ decode bits = value
  exact_membership : ∀ bits, bits.length = n → (c.eval (assignment bits) = true ↔ accepts (decode bits))

/-- Return a decoded source witness on the declared finite domain. -/
def solveEncoded (encoding : Encoding c domain accepts) : Option α := (solve c).map encoding.decode

theorem solveEncoded_some (encoding : Encoding c domain accepts) {value : α}
    (h : solveEncoded encoding = some value) : domain value ∧ accepts value := by
  obtain ⟨bits, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl, hv⟩ := solve_some hb
  exact ⟨encoding.decoded_in_domain bits hl, (encoding.exact_membership bits hl).mp hv⟩

/-- Refutation transfers exactly to the domain spelled out by the encoding. -/
theorem solveEncoded_none_iff (encoding : Encoding c domain accepts) :
    solveEncoded encoding = none ↔ ¬ ∃ value, domain value ∧ accepts value := by
  have hnone : solveEncoded encoding = none ↔ solve c = none := by
    cases h : solve c <;> simp [solveEncoded, h]
  rw [hnone, solve_none_iff]
  constructor
  · rintro h ⟨value, hd, hv⟩
    obtain ⟨bits, hl, rfl⟩ := encoding.covers_domain value hd
    exact h ⟨bits, hl, (encoding.exact_membership bits hl).mpr hv⟩
  · rintro h ⟨bits, hl, hv⟩
    exact h ⟨encoding.decode bits, encoding.decoded_in_domain bits hl,
      (encoding.exact_membership bits hl).mp hv⟩

/-- A refutation for an unrestricted source query requires evidence that every
satisfying source value is in the declared finite domain. -/
theorem solveEncoded_none_iff_unrestricted (encoding : Encoding c domain accepts)
    (covered : ∀ value, accepts value → domain value) :
    solveEncoded encoding = none ↔ ¬ ∃ value, accepts value := by
  rw [solveEncoded_none_iff]
  constructor
  · rintro h ⟨value, hv⟩
    exact h ⟨value, covered value hv, hv⟩
  · rintro h ⟨value, _, hv⟩
    exact h ⟨value, hv⟩

end Transfer

/-- An odd-parity constraint on the chosen inputs. Repeating an input counts
its occurrences in the parity equation. -/
def parity : List (Fin n) → Circuit n
  | [] => .const false
  | i :: rest => .xor (.input i) (parity rest)

@[simp] theorem eval_parity (indices : List (Fin n)) (values : Fin n → Bool) :
    (parity indices).eval values = indices.foldr (fun i tail => Bool.xor (values i) tail) false := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp [parity, Circuit.eval, ih]

namespace Examples

private def twoBitParity : Circuit 2 := parity [0, 1]
private def parityConflict : Circuit 2 := .conj twoBitParity (.neg twoBitParity)

example : solveWithWork twoBitParity = (some [false, true], 4) := by decide
example : solveWithWork parityConflict = (none, 7) := by decide
example : solveWithWork (.conj (.const false) twoBitParity) = (none, 1) := by decide

private def bitTerm : Bool → GTerm
  | false => .sym "bit0"
  | true => .sym "bit1"

private def bitValue : GTerm → Bool
  | .sym name => name == "bit1"
  | _ => false

private theorem bitValue_bitTerm (b : Bool) : bitValue (bitTerm b) = b := by
  cases b <;> rfl

private theorem bitTerm_ne_outside (b : Bool) : bitTerm b ≠ .sym "outside" := by
  cases b <;> decide

/-- Both ground coordinates are explicitly restricted to the two bit symbols. -/
def bitPairDomain (terms : GTerm × GTerm) : Prop :=
  (∃ b, terms.1 = bitTerm b) ∧ (∃ b, terms.2 = bitTerm b)

/-- Exactly one of the two ground terms represents a set bit. -/
def oddPair (terms : GTerm × GTerm) : Prop :=
  Bool.xor (bitValue terms.1) (bitValue terms.2) = true

private def decodePair (bits : List Bool) : GTerm × GTerm :=
  (bitTerm (assignment bits (0 : Fin 2)), bitTerm (assignment bits (1 : Fin 2)))

private def pairEncoding {c : Circuit 2} {accepts : GTerm × GTerm → Prop}
    (exactMembership : ∀ bits, bits.length = 2 → (c.eval (assignment bits) = true ↔ accepts (decodePair bits))) :
    Encoding c bitPairDomain accepts where
  decode := decodePair
  decoded_in_domain bits _ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  covers_domain := by
    rintro ⟨x, y⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only at ha hb
    subst x y
    exact ⟨[a, b], rfl, rfl⟩
  exact_membership := exactMembership

private def parityEncoding : Encoding twoBitParity bitPairDomain oddPair := pairEncoding (by
  intro bits _
  simp [twoBitParity, decodePair, oddPair, bitValue_bitTerm])

/-- The Boolean witness transfers to an accepted source valuation. -/
theorem oddPair_witness : bitPairDomain (.sym "bit0", .sym "bit1") ∧ oddPair (.sym "bit0", .sym "bit1") :=
  solveEncoded_some parityEncoding (by decide)

/-- Conflicting parity constraints on the bit domain, with an additional
source alternative involving a symbol outside that domain. -/
def conflictOrOutside (terms : GTerm × GTerm) : Prop :=
  (oddPair terms ∧ ¬ oddPair terms) ∨ terms.1 = .sym "outside"

private def conflictEncoding : Encoding parityConflict bitPairDomain conflictOrOutside := pairEncoding (by
  intro bits _
  simp [parityConflict, Circuit.eval, twoBitParity, conflictOrOutside, oddPair,
    decodePair, bitValue_bitTerm, bitTerm_ne_outside])

/-- The refutation on the finite bit domain coexists with an unrestricted
source witness. The finite-domain coverage premise cannot hold here. -/
theorem conflict_refuted_on_domain_with_outside_witness :
    (¬ ∃ terms, bitPairDomain terms ∧ conflictOrOutside terms) ∧
    (∃ terms, conflictOrOutside terms) :=
  ⟨(solveEncoded_none_iff conflictEncoding).mp (by decide),
    ⟨(.sym "outside", .sym "bit0"), Or.inr rfl⟩⟩

end Examples

end RwLog.Optimized.FiniteSolver
