import Mathlib.Data.Set.Card
import RwLogVerified.DirectReference.Normalization

/-! ACASE06's independent Boolean coordinates, fixed word, and public observations. -/
namespace RwLogVerified.BooleanProduct

open Aeneas Aeneas.Std RwLog
open SourceCertificate (RawExpr RawProgram RawTerm rawPattern sourceRel)
open DirectReference (sourceProgram)

def bitName (bit : Bool) : Sym := if bit then "1" else "0"

private theorem bitName_injective : Function.Injective bitName := by
  intro a b equal
  cases a <;> cases b <;> simp_all [bitName]

def unguarded (left right : RawTerm) : RawExpr :=
  .Span ⟨left, right, alloc.vec.Vec.new _⟩

def prepend (bit : Bool) : RawExpr :=
  unguarded (.Var 0#usize) (.App (.Sym (bitName bit)) (.Var 0#usize))

def coordinate : RawExpr := .Or (prepend false) (prepend true)

/-- Each successive coordinate wraps the word built by the earlier coordinates. -/
def choices : Nat → RawExpr
  | 0 => unguarded (.Var 0#usize) (.Var 0#usize)
  | 1 => coordinate
  | n + 2 => .Seq (choices (n + 1)) coordinate

def word : (n : Nat) → (Fin n → Bool) → GTerm → GTerm
  | 0, _, tail => tail
  | n + 1, bits, tail => .app (.sym (bitName (bits (Fin.last n)))) (word n (Fin.init bits) tail)

def nil : GTerm := .sym "nil"

def rawWord : (n : Nat) → (Fin n → Bool) → RawTerm
  | 0, _ => .Sym "nil"
  | n + 1, bits => .App (.Sym (bitName (bits (Fin.last n)))) (rawWord n (Fin.init bits))

def restriction (n : Nat) (bits : Fin n → Bool) : RawExpr :=
  .And (choices n) (unguarded (.Sym "nil") (rawWord n bits))

/-- Position zero uses `0`, as in the native parameterized fixture. -/
def alternating {n : Nat} (position : Fin n) : Bool := decide (position.val % 2 = 1)

private theorem prepend_den (M : Interp) (ρ : Name → PRel) (bit : Bool) (left right : GTerm) :
    (left, right) ∈ denoteAt M ρ (sourceRel (prepend bit)) ↔
      right = .app (.sym (bitName bit)) left := by
  constructor
  · rintro ⟨σ, atLeft, atRight, _⟩
    change left = σ 0 at atLeft
    change right = .app (.sym (bitName bit)) (σ 0) at atRight
    rw [← atLeft] at atRight
    exact atRight
  · intro rightAt
    exact ⟨fun _ => left, rfl, rightAt, fun _ missing => by cases missing⟩

private theorem coordinate_den (M : Interp) (ρ : Name → PRel) (left right : GTerm) :
    (left, right) ∈ denoteAt M ρ (sourceRel coordinate) ↔
      ∃ bit : Bool, right = .app (.sym (bitName bit)) left := by
  change ((left, right) ∈ denoteAt M ρ (sourceRel (prepend false)) ∨
    (left, right) ∈ denoteAt M ρ (sourceRel (prepend true))) ↔ _
  rw [prepend_den, prepend_den]
  constructor
  · rintro (zero | one)
    · exact ⟨false, zero⟩
    · exact ⟨true, one⟩
  · rintro ⟨bit, named⟩
    cases bit
    · exact .inl named
    · exact .inr named

private theorem choices_succ_den (M : Interp) (ρ : Name → PRel) (n : Nat) (left right : GTerm) :
    (left, right) ∈ denoteAt M ρ (sourceRel (choices (n + 1))) ↔
      ∃ bits : Fin (n + 1) → Bool, right = word (n + 1) bits left := by
  induction n generalizing right with
  | zero =>
    change (left, right) ∈ denoteAt M ρ (sourceRel coordinate) ↔ _
    rw [coordinate_den]
    exact ⟨fun ⟨bit, matched⟩ => ⟨fun _ => bit, matched⟩,
      fun ⟨bits, matched⟩ => ⟨bits (Fin.last 0), matched⟩⟩
  | succ n earlier =>
    change (∃ middle, (left, middle) ∈ denoteAt M ρ (sourceRel (choices (n + 1))) ∧
      (middle, right) ∈ denoteAt M ρ (sourceRel coordinate)) ↔ _
    simp only [earlier, coordinate_den]
    constructor
    · rintro ⟨middle, ⟨bits, rfl⟩, bit, matched⟩
      exact ⟨Fin.snoc bits bit, by simpa only [word, Fin.snoc_last, Fin.init_snoc] using matched⟩
    · rintro ⟨bits, rfl⟩
      exact ⟨word (n + 1) (Fin.init bits) left, ⟨Fin.init bits, rfl⟩, bits (Fin.last (n + 1)), rfl⟩

theorem choices_den (M : Interp) (ρ : Name → PRel) (n : Nat) (left right : GTerm) :
    (left, right) ∈ denoteAt M ρ (sourceRel (choices n)) ↔
      ∃ bits : Fin n → Bool, right = word n bits left := by
  cases n with
  | succ n => exact choices_succ_den M ρ n left right
  | zero =>
    constructor
    · rintro ⟨σ, atLeft, atRight, _⟩
      exact ⟨fun position => Fin.elim0 position, atRight.trans atLeft.symm⟩
    · rintro ⟨_, atTail⟩
      exact ⟨fun _ => left, rfl, atTail, fun _ missing => by cases missing⟩

private theorem word_injective (n : Nat) (tail : GTerm) : Function.Injective (fun bits => word n bits tail) := by
  induction n with
  | zero => intro first second _; funext position; exact Fin.elim0 position
  | succ n shorter =>
    intro first second same
    obtain ⟨head, suffix⟩ := Term.app.inj same
    have last : first (Fin.last n) = second (Fin.last n) := bitName_injective (Term.sym.inj head)
    rw [← Fin.snoc_init_self first, ← Fin.snoc_init_self second, last, shorter suffix]

def nilPairs (n : Nat) : PRel := Set.range (fun bits : Fin n → Bool => (nil, word n bits nil))

theorem unrestricted_on_nil (P : Program) (n : Nat) :
    P.pairs (sourceRel (choices n)) ∩ {pair | pair.1 = nil} = nilPairs n := by
  ext ⟨left, right⟩
  change ((left, right) ∈ denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) (sourceRel (choices n)) ∧
    left = nil) ↔ ∃ bits, (nil, word n bits nil) = (left, right)
  rw [choices_den]
  constructor
  · rintro ⟨⟨bits, rfl⟩, rfl⟩
    exact ⟨bits, rfl⟩
  · rintro ⟨bits, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨⟨bits, rfl⟩, rfl⟩

/-- Restricting only the tail to `nil` leaves exactly one distinct word per assignment. -/
theorem nilPairs_encard (n : Nat) : (nilPairs n).encard = (2 : ℕ∞) ^ n := by
  have distinct : Function.Injective (fun bits : Fin n → Bool => (nil, word n bits nil)) :=
    fun _ _ same => word_injective n nil (congrArg Prod.snd same)
  rw [nilPairs, distinct.encard_range]
  simp

private theorem rawWord_bind (n : Nat) (bits : Fin n → Bool) (σ : Nat → GTerm) :
    (rawPattern (rawWord n bits)).bind σ = word n bits nil := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rawWord, rawPattern, Term.bind_app, Term.bind_sym, word, ih]

private theorem fixed_den (M : Interp) (ρ : Name → PRel) (n : Nat) (bits : Fin n → Bool) :
    denoteAt M ρ (sourceRel (unguarded (.Sym "nil") (rawWord n bits))) = {(nil, word n bits nil)} := by
  ext ⟨left, right⟩
  constructor
  · rintro ⟨σ, atLeft, atRight, _⟩
    change right = (rawPattern (rawWord n bits)).bind σ at atRight
    rw [rawWord_bind] at atRight
    exact Set.mem_singleton_iff.mpr (Prod.ext atLeft atRight)
  · intro member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp member)
    exact ⟨fun _ => nil, rfl, (rawWord_bind n bits _).symm, fun _ missing => by cases missing⟩

theorem restricted_den (M : Interp) (ρ : Name → PRel) (n : Nat) (bits : Fin n → Bool) :
    denoteAt M ρ (sourceRel (restriction n bits)) = {(nil, word n bits nil)} := by
  change denoteAt M ρ (sourceRel (choices n)) ∩
    denoteAt M ρ (sourceRel (unguarded (.Sym "nil") (rawWord n bits))) = _
  rw [fixed_den]
  exact Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ((choices_den M ρ n nil _).mpr ⟨bits, rfl⟩))

def fixtureProgram (n : Nat) (bits : Fin n → Bool) (named : Bool) : RawProgram :=
  ⟨if named then alloc.vec.Vec.from [("bits", restriction n bits)] (by scalar_tac)
    else alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def forward (n : Nat) (bits : Fin n → Bool) (named : Bool) : RawExpr :=
  if named then .Call "bits" else restriction n bits

def fixtureQuery (n : Nat) (bits : Fin n → Bool) (named backward : Bool) : RawExpr :=
  if backward then .Conv (forward n bits named) else forward n bits named

def answer (n : Nat) (bits : Fin n → Bool) (backward : Bool) : GTerm × GTerm :=
  if backward then (word n bits nil, nil) else (nil, word n bits nil)

theorem fixture_exact (n : Nat) (bits : Fin n → Bool) (named backward : Bool) :
    (sourceProgram (fixtureProgram n bits named)).pairs (sourceRel (fixtureQuery n bits named backward)) =
      {answer n bits backward} := by
  let program := sourceProgram (fixtureProgram n bits named)
  have expected : program.pairs (sourceRel (forward n bits named)) = {(nil, word n bits nil)} := by
    cases named
    · exact restricted_den _ _ _ _
    · change program.meaningAt program.sorts.interp "bits" = _
      rw [ProgramOf.meaningAt_eq]
      have body : program.body "bits" = sourceRel (restriction n bits) := by
        simp [program, sourceProgram, fixtureProgram, ProgramOf.body]
      rw [body]
      exact restricted_den _ _ _ _
  cases backward
  · exact expected
  · change (program.pairs (sourceRel (forward n bits named))).inv = {(word n bits nil, nil)}
    rw [expected]
    ext ⟨left, right⟩
    simp [PRel.inv, Prod.mk.injEq, and_comm]

end RwLogVerified.BooleanProduct
