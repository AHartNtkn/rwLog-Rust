import RwLog.Optimized.WordGrammar
import RwLog.Trusted.Runtime

/-!
# Exact symbolic answers for checked word intersections

Two finite automaton views recognize the same encoded word. A report can
use the word as the output of a source generator or as both endpoints of
an equality-linked relation. Membership and word projection use the two
views directly. Emptiness explores the finite state product.
-/

namespace RwLog.Optimized.WordAnswer

open WordAutomata (DFA encode classify)

/-- The two starts may share their checked transition table. -/
structure Family (states : Nat) where
  left : DFA (Fin states)
  right : DFA (Fin states)

namespace Family

variable {states : Nat} (family : Family states)

/-- The term is decoded once, and its word is read by both automata. -/
def contains (term : GTerm) : Bool :=
  (classify (family.left.intersection family.right) term).getD false

def words : Set GTerm :=
  {term | ∃ word, encode word = term ∧ family.left.accepts word = true ∧ family.right.accepts word = true}

@[simp] theorem contains_exact (term : GTerm) : family.contains term = true ↔ term ∈ family.words := by
  change _ ↔ ∃ word, _
  simp [contains, Option.getD_eq_iff, WordAutomata.classify_eq_some_iff, Bool.and_eq_true]

@[simp] theorem contains_encode (word : List Bool) :
    family.contains (encode word) = (family.left.accepts word && family.right.accepts word) := by
  simp [contains]

/-- The emptiness certificate ranges over states, with no word length limit. -/
def isEmpty : Bool := (family.left.intersection family.right).isEmpty

@[simp] theorem isEmpty_exact : family.isEmpty = true ↔ family.words = ∅ := by
  rw [isEmpty, DFA.isEmpty_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h term ⟨word, _, hl, hr⟩
    simpa [hl, hr] using h word
  · intro h word
    cases hl : family.left.accepts word <;> cases hr : family.right.accepts word <;>
      simp [hl, hr]
    exact (h (encode word) ⟨word, rfl, hl, hr⟩).elim

end Family

inductive Shape where
  | fromNil
  | toNil
  | diagonal

def Shape.embed : Shape → GTerm → GTerm × GTerm
  | .fromNil, term => (.sym "nil", term)
  | .toNil, term => (term, .sym "nil")
  | .diagonal, term => (term, term)

theorem Shape.embed_injective (shape : Shape) : Function.Injective shape.embed := by
  intro x y h
  cases shape
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst h

def Shape.swap : Shape → Shape
  | .fromNil => .toNil
  | .toNil => .fromNil
  | .diagonal => .diagonal

@[simp] theorem Shape.embed_swap (shape : Shape) (term : GTerm) :
    shape.swap.embed term = (shape.embed term).swap := by
  cases shape <;> rfl

/-- A projected endpoint is either the shared word language or the fixed
nil term, whose presence depends on whether that language has a word. -/
inductive Projection (states : Nat) where
  | words (family : Family states)
  | nilIfAny (family : Family states)

namespace Projection

variable {states : Nat}

def den : Projection states → Set GTerm
  | .words family => family.words
  | .nilIfAny family => {term | term = .sym "nil" ∧ family.words.Nonempty}

def contains : Projection states → GTerm → Bool
  | .words family, term => family.contains term
  | .nilIfAny family, term => decide (term = .sym "nil") && !family.isEmpty

@[simp] theorem contains_exact (projection : Projection states) (term : GTerm) :
    projection.contains term = true ↔ term ∈ projection.den := by
  cases projection
  · exact Family.contains_exact _ _
  · simp [contains, den, ← Bool.not_eq_true, Set.nonempty_iff_ne_empty]

end Projection

structure Report (states : Nat) where
  family : Family states
  shape : Shape

namespace Report

variable {states : Nat}

def den (report : Report states) : PRel := report.shape.embed '' report.family.words

instance : Answer (Report states) where
  den _ := den
  swap report := { report with shape := report.shape.swap }
  den_swap _ report := by
    ext ⟨l, r⟩
    change (∃ term ∈ report.family.words, report.shape.swap.embed term = (l, r)) ↔
      ∃ term ∈ report.family.words, report.shape.embed term = (r, l)
    simp only [Shape.embed_swap]
    constructor
    · rintro ⟨t, hw, he⟩
      exact ⟨t, hw, by simpa using congrArg Prod.swap he⟩
    · rintro ⟨t, hw, he⟩
      exact ⟨t, hw, by simpa using congrArg Prod.swap he⟩

def fromNil (family : Family states) : Report states := ⟨family, .fromNil⟩

def diagonal (family : Family states) : Report states := ⟨family, .diagonal⟩

@[simp] theorem mem_fromNil (family : Family states) (p : GTerm × GTerm) :
    p ∈ (fromNil family).den ↔ p.1 = .sym "nil" ∧ p.2 ∈ family.words := by
  rcases p with ⟨l, r⟩
  change (∃ term ∈ family.words, (.sym "nil", term) = (l, r)) ↔ l = .sym "nil" ∧ r ∈ family.words
  simp [@eq_comm GTerm (Term.sym "nil"), and_comm]

@[simp] theorem mem_diagonal (family : Family states) (p : GTerm × GTerm) :
    p ∈ (diagonal family).den ↔ p.1 = p.2 ∧ p.1 ∈ family.words := by
  rcases p with ⟨l, r⟩
  change (∃ term ∈ family.words, (term, term) = (l, r)) ↔ l = r ∧ l ∈ family.words
  constructor
  · rintro ⟨term, ht, he⟩
    cases he
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨l, hl, rfl⟩

variable (report : Report states)

def contains (p : GTerm × GTerm) : Bool :=
  match report.shape with
  | .fromNil => decide (p.1 = .sym "nil") && report.family.contains p.2
  | .toNil => decide (p.2 = .sym "nil") && report.family.contains p.1
  | .diagonal => decide (p.1 = p.2) && report.family.contains p.1

@[simp] theorem contains_exact (p : GTerm × GTerm) : report.contains p = true ↔ p ∈ report.den := by
  rcases report with ⟨family, shape⟩
  rcases p with ⟨l, r⟩
  cases shape
  · change (fromNil family).contains (l, r) = true ↔ (l, r) ∈ (fromNil family).den
    rw [mem_fromNil]
    simp [contains, fromNil]
  · change _ ↔ ∃ t ∈ family.words, (t, .sym "nil") = (l, r)
    simp [contains, @eq_comm GTerm (Term.sym "nil"), and_comm]
  · change (diagonal family).contains (l, r) = true ↔ (l, r) ∈ (diagonal family).den
    rw [mem_diagonal]
    simp [contains, diagonal]

theorem den_infinite (h : report.family.words.Infinite) : report.den.Infinite :=
  h.image report.shape.embed_injective.injOn

def isEmpty : Bool := report.family.isEmpty

@[simp] theorem isEmpty_exact : report.isEmpty = true ↔ report.den = ∅ := by
  rw [isEmpty, Family.isEmpty_exact, den, Set.image_eq_empty]

/-- `false` selects the input and `true` selects the output. Word
projection keeps the compiled automata and defers any emptiness check. -/
def project (side : Bool) : Projection states :=
  match report.shape, side with
  | .fromNil, false | .toNil, true => .nilIfAny report.family
  | _, _ => .words report.family

theorem project_exact (side : Bool) :
    (report.project side).den = (fun p : GTerm × GTerm => if side then p.2 else p.1) '' report.den := by
  rcases report with ⟨family, shape⟩
  ext term
  cases shape <;> cases side <;>
    simp [project, Projection.den, den, Shape.embed, Set.Nonempty, @eq_comm GTerm (Term.sym "nil"), and_comm]

/-- For a diagonal both projections retain exactly the same word index. -/
@[simp] theorem project_diagonal (family : Family states) (side : Bool) :
    (diagonal family).project side = .words family := by
  cases side <;> rfl

end Report

/-- The actual named call intersection produces pairs of the form `(nil,w)`. -/
def generatorQuery (first second : Name) : Rel := .and (.call first) (.call second)

/-- Compose through the common nil endpoint and require both resulting
endpoints to be the same word. -/
def diagonalQuery (first second : Name) : Rel :=
  let generator := generatorQuery first second
  .and (.seq (.conv generator) generator) (.span ⟨.var 0, .var 0, []⟩)

inductive Compilation (states : Nat) where
  | exact (family : Family states)
  | unsupported
  | stateLimit

/-- Check the grammar and both starts. No product is built during
compilation, so its reachable size does not affect membership or projection. -/
def compile (P : Program) (names : List Name) (first second : Name) (capacity : Nat) :
    Compilation names.length :=
  match WordGrammar.compile P names capacity with
  | .stateLimit => .stateLimit
  | .unsupported => .unsupported
  | .compiled grammar =>
    match names.finIdxOf? first, names.finIdxOf? second with
    | some left, some right => .exact ⟨grammar.automaton left, grammar.automaton right⟩
    | _, _ => .unsupported

theorem compile_stateLimit_iff (P : Program) (names : List Name) (first second : Name) (capacity : Nat) :
    compile P names first second capacity = .stateLimit ↔ capacity < names.length := by
  rw [← WordGrammar.compile_stateLimit_iff P names capacity]
  cases h : WordGrammar.compile P names capacity <;> simp [compile, h]
  split <;> simp

/-- An accepted compilation is a whole answer to the source generator query. -/
theorem compile_generator_exact {P : Program} {names : List Name} {first second : Name} {capacity : Nat}
    {family : Family names.length} (h : compile P names first second capacity = .exact family) :
    P.pairs (generatorQuery first second) = (Report.fromNil family).den := by
  unfold compile at h
  split at h
  · contradiction
  · contradiction
  · rename_i grammar hgrammar
    split at h
    · rename_i left right hleft hright
      cases h
      have hl : WordGrammar.label names left = first := (List.finIdxOf?_eq_some_iff.mp hleft).1
      have hr : WordGrammar.label names right = second := (List.finIdxOf?_eq_some_iff.mp hright).1
      have hv := WordGrammar.compile_valid hgrammar
      change P.pairs (.call first) ∩ P.pairs (.call second) = _
      rw [← hl, ← hr, grammar.pairs_call hv left left, grammar.pairs_call hv right right]
      ext p
      rw [Report.mem_fromNil]
      change ((∃ word, p.1 = .sym "nil" ∧ p.2 = encode word ∧ (grammar.automaton left).accepts word = true) ∧
        (∃ word, p.1 = .sym "nil" ∧ p.2 = encode word ∧ (grammar.automaton right).accepts word = true)) ↔ _
      constructor
      · rintro ⟨⟨word, hn, he, ha⟩, ⟨other, _, ho, hb⟩⟩
        have eq := WordAutomata.encode_injective (he.symm.trans ho)
        subst other
        exact ⟨hn, word, he.symm, ha, hb⟩
      · rintro ⟨hn, word, he, ha, hb⟩
        exact ⟨⟨word, hn, he.symm, ha⟩, ⟨word, hn, he.symm, hb⟩⟩
    · contradiction

private theorem mem_identity_span (M : Interp) (p : GTerm × GTerm) :
    p ∈ (⟨.var 0, .var 0, []⟩ : Span).denAt M ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨σ, hleft, hright, _⟩
    exact hleft.trans hright.symm
  · intro h
    exact ⟨fun _ => p.1, rfl, h.symm, by simp⟩

/-- The derived source query has one shared word across its two endpoints. -/
theorem compile_diagonal_exact {P : Program} {names : List Name} {first second : Name} {capacity : Nat}
    {family : Family names.length} (h : compile P names first second capacity = .exact family) :
    P.pairs (diagonalQuery first second) = (Report.diagonal family).den := by
  change ((P.pairs (generatorQuery first second)).inv.comp (P.pairs (generatorQuery first second))) ∩
    (⟨.var 0, .var 0, []⟩ : Span).denAt P.sorts.interp = _
  rw [compile_generator_exact h]
  ext p
  change (∃ middle, (middle, p.1) ∈ (Report.fromNil family).den ∧
    (middle, p.2) ∈ (Report.fromNil family).den) ∧ _ ↔ _
  simp only [Report.mem_fromNil, Report.mem_diagonal, mem_identity_span]
  constructor
  · rintro ⟨⟨_, ⟨_, hl⟩, _⟩, he⟩
    exact ⟨he, hl⟩
  · rintro ⟨he, hl⟩
    exact ⟨⟨.sym "nil", ⟨rfl, hl⟩, ⟨rfl, he ▸ hl⟩⟩, he⟩

section InfiniteExample

private abbrev exampleNames : List Name := ["any", "even", "odd"]

private def exampleGrammar : WordGrammar.Grammar exampleNames :=
  ⟨[⟨true, 0, 0⟩, ⟨true, 1, 2⟩, ⟨false, 2, 1⟩], rfl, by decide⟩

/-- One start accepts every binary word; the other accepts even parity. -/
def exampleProgram : Program :=
  ⟨[("any", WordGrammar.renderRow exampleNames (exampleGrammar.row 0)),
    ("even", WordGrammar.renderRow exampleNames (exampleGrammar.row 1)),
    ("odd", WordGrammar.renderRow exampleNames (exampleGrammar.row 2))], []⟩

private def exampleFamily : Family exampleNames.length :=
  ⟨exampleGrammar.automaton 0, exampleGrammar.automaton 1⟩

private theorem example_compiles : compile exampleProgram exampleNames "any" "even" 3 = .exact exampleFamily := by
  rfl

private theorem repeats_at_start {State : Type} (a : DFA State) (bit : Bool)
    (h : a.step a.start bit = a.start) (n : Nat) : a.runFrom a.start (List.replicate n bit) = a.start := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, DFA.runFrom_cons, h, ih]

private theorem example_words_infinite : exampleFamily.words.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n => encode (List.replicate n false))
  · intro n m he
    simpa using congrArg List.length (WordAutomata.encode_injective he)
  · intro n
    refine ⟨List.replicate n false, rfl, ?_, ?_⟩
    · rw [DFA.accepts, repeats_at_start _ false (by rfl)]
      rfl
    · rw [DFA.accepts, repeats_at_start _ false (by rfl)]
      rfl

/-- A successful report denotes all answers for both queries, even when
there are infinitely many answers to each. -/
theorem example_reports_infinite :
    (exampleProgram.pairs (generatorQuery "any" "even")).Infinite ∧
    (exampleProgram.pairs (diagonalQuery "any" "even")).Infinite := by
  rw [compile_generator_exact example_compiles, compile_diagonal_exact example_compiles]
  exact ⟨(Report.fromNil exampleFamily).den_infinite example_words_infinite,
    (Report.diagonal exampleFamily).den_infinite example_words_infinite⟩

#guard !(Report.diagonal exampleFamily).isEmpty
#guard (Report.diagonal exampleFamily).contains (encode [true, true], encode [true, true])
#guard !(Report.diagonal exampleFamily).contains (encode [true, true], encode [false])
#guard !(Report.diagonal exampleFamily).contains (encode [true], encode [true])
#guard !(Report.diagonal exampleFamily).contains (.sym "other", .sym "other")
#guard ((Report.diagonal exampleFamily).project false).contains (encode (List.replicate 128 false))
#guard !((Report.diagonal exampleFamily).project true).contains (encode [false, true])
#guard match compile exampleProgram exampleNames "any" "missing" 3 with
  | .unsupported => true
  | _ => false
#guard match compile exampleProgram exampleNames "any" "even" 2 with
  | .stateLimit => true
  | _ => false

end InfiniteExample

end RwLog.Optimized.WordAnswer
