import RwLog.Optimized.WordAutomata
import Mathlib.Data.List.Forall2

/-!
# Ordered compilation of finite right-linear word grammars

Each selected definition supplies an optional nil seed and one recursive
transition for each bit. The selected names determine the order of dense
states. Calls use the program's ordinary first-declaration lookup before
their successors are translated into bounded state indices.
-/

namespace RwLog.Optimized.WordGrammar

open WordAutomata (DFA seedClause prefixClause bitSymbol stateBody language)

structure Row (states : Nat) where
  accepting : Bool
  zero : Fin states
  one : Fin states
  deriving DecidableEq

def label (names : List Name) (i : Fin names.length) : Name := names.get i

theorem label_injective {names : List Name} (h : names.Nodup) : Function.Injective (label names) :=
  fun _ _ eq => h.get_inj_iff.mp eq

private theorem label_of_find {names : List Name} {name : Name} {i : Fin names.length}
    (h : names.finIdxOf? name = some i) : label names i = name :=
  (List.finIdxOf?_eq_some_iff.mp h).1

@[simp] theorem find_label {names : List Name} (h : names.Nodup) (i : Fin names.length) :
    names.finIdxOf? (label names i) = some i := by
  refine List.finIdxOf?_eq_some_iff.mpr ⟨rfl, ?_⟩
  intro j hj he
  have hne : j ≠ i.val := Nat.ne_of_lt hj
  exact hne (h.getElem_inj_iff.mp he)

def renderRow (names : List Name) (row : Row names.length) : Rel :=
  .or (seedClause row.accepting)
    (.or (prefixClause false (label names row.zero)) (prefixClause true (label names row.one)))

private def readSeed (body : Rel) : Option Bool :=
  if body = .zero then some false else if body = seedClause true then some true else none

private theorem readSeed_exact {body : Rel} {accepted : Bool} :
    readSeed body = some accepted ↔ body = seedClause accepted := by
  cases accepted <;> simp [readSeed, seedClause]
  split <;> simp_all

private def wrapSpan (bit : Bool) : Rel :=
  .span ⟨.var 0, .app (.sym (bitSymbol bit)) (.var 0), []⟩

private def readPrefix (bit : Bool) : Rel → Option Name
  | .seq (.call successor) wrapper => if wrapper = wrapSpan bit then some successor else none
  | _ => none

private theorem readPrefix_exact {bit : Bool} {body : Rel} {target : Name} :
    readPrefix bit body = some target ↔ body = prefixClause bit target := by
  cases body <;> simp [readPrefix, prefixClause]
  case seq call wrapper =>
    cases call <;> simp [wrapSpan]
    by_cases he : wrapper = wrapSpan bit <;> simp [wrapSpan] at he <;> simp [he]

/-- Parse one row and resolve its two successor names inside the supplied
state order. A call outside that order makes the row unsupported. -/
def readRow (names : List Name) : Rel → Option (Row names.length)
  | .or seed (.or zeroCase oneCase) => do
    let accepting ← readSeed seed
    let zeroName ← readPrefix false zeroCase
    let oneName ← readPrefix true oneCase
    let zero ← names.finIdxOf? zeroName
    let one ← names.finIdxOf? oneName
    some ⟨accepting, zero, one⟩
  | _ => none

theorem readRow_sound {names : List Name} {body : Rel} {row : Row names.length}
    (h : readRow names body = some row) : body = renderRow names row := by
  cases body <;> simp [readRow] at h
  case or seed branches =>
    cases branches <;> simp at h
    case or zeroCase oneCase =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨accepted, ha, zeroName, hzero, oneName, hone, zero, hz, one, ho, rfl⟩ := h
      rw [readSeed_exact.mp ha, readPrefix_exact.mp hzero, readPrefix_exact.mp hone,
        ← label_of_find hz, ← label_of_find ho]
      rfl

theorem readRow_render {names : List Name} (h : names.Nodup) (row : Row names.length) :
    readRow names (renderRow names row) = some row := by
  have ha := readSeed_exact.mpr (rfl : seedClause row.accepting = seedClause row.accepting)
  have hz := readPrefix_exact.mpr (rfl : prefixClause false (label names row.zero) = _)
  have ho := readPrefix_exact.mpr (rfl : prefixClause true (label names row.one) = _)
  simp [renderRow, readRow, ha, hz, ho, find_label h]

theorem readRow_iff {names : List Name} (h : names.Nodup) {body : Rel} {row : Row names.length} :
    readRow names body = some row ↔ body = renderRow names row :=
  ⟨readRow_sound, fun he => he ▸ readRow_render h row⟩

/-- Both prefix calls must stay inside the selected word grammar. -/
theorem readRow_missing_successor (names : List Name) (accepted bit : Bool) (zero one : Name)
    (h : (if bit then one else zero) ∉ names) :
    readRow names (.or (seedClause accepted) (.or (prefixClause false zero) (prefixClause true one))) = none := by
  have ha := readSeed_exact.mpr (rfl : seedClause accepted = seedClause accepted)
  have hz := readPrefix_exact.mpr (rfl : prefixClause false zero = _)
  have ho := readPrefix_exact.mpr (rfl : prefixClause true one = _)
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp [readRow, ha, hz, ho, List.finIdxOf?_eq_none_iff.mpr h]
  · simp only [↓reduceIte] at h
    cases names.finIdxOf? zero <;>
      simp [readRow, ha, hz, ho, List.finIdxOf?_eq_none_iff.mpr h]

private theorem mapM_some_iff {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons, List.forall₂_cons_left_iff]
    cases f x <;> simp [Option.bind_eq_some_iff, ih]
    constructor <;> rintro ⟨rest, hr, he⟩ <;> exact ⟨rest, hr, he.symm⟩

private theorem mapM_none_iff {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f = none ↔ ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases hx : f x with
    | none => simp [hx]
    | some value =>
      cases hm : xs.mapM f <;> simp_all

structure Grammar (names : List Name) where
  rows : List (Row names.length)
  length_eq : rows.length = names.length
  unique_names : names.Nodup

variable {names : List Name}

def Grammar.row (grammar : Grammar names) (state : Fin names.length) : Row names.length :=
  grammar.rows[state.val]'(by rw [grammar.length_eq]; exact state.isLt)

def Grammar.automaton (grammar : Grammar names) (start : Fin names.length) : DFA (Fin names.length) where
  start := start
  step state bit := if bit then (grammar.row state).one else (grammar.row state).zero
  accepting state := (grammar.row state).accepting

def Grammar.ValidFor (grammar : Grammar names) (P : Program) : Prop :=
  ∀ state, P.body (label names state) = renderRow names (grammar.row state)

theorem Grammar.pairs_call (grammar : Grammar names) {P : Program} (h : grammar.ValidFor P)
    (state start : Fin names.length) : P.pairs (.call (label names state)) =
      language (grammar.automaton start) state :=
  WordAutomata.pairs_stateBody P (grammar.automaton start) (label names)
    (label_injective grammar.unique_names) h state

/-- Ground word classification at a selected state recognizes precisely
the pairs of its source call. -/
theorem Grammar.classify_pair_iff (grammar : Grammar names) {P : Program} (h : grammar.ValidFor P)
    (state : Fin names.length) (term : GTerm) :
    WordAutomata.classify (grammar.automaton state) term = some true ↔
      (.sym "nil", term) ∈ P.pairs (.call (label names state)) := by
  rw [WordAutomata.classify_eq_some_iff, grammar.pairs_call h state state]
  constructor
  · rintro ⟨word, he, ha⟩
    exact ⟨word, rfl, he.symm, ha⟩
  · rintro ⟨word, _, he, ha⟩
    exact ⟨word, he.symm, ha⟩

inductive Compilation (names : List Name) where
  | compiled (grammar : Grammar names)
  | unsupported
  | stateLimit

def readDefinition (P : Program) (names : List Name) (name : Name) : Option (Row names.length) :=
  readRow names (P.body name)

/-- The row capacity is checked first. Within that bound an unresolved
successor, duplicate state name, or unrecognized source shape declines the
plan without producing a Boolean decision. -/
def compile (P : Program) (names : List Name) (rowCapacity : Nat) : Compilation names :=
  if names.length > rowCapacity then .stateLimit
  else if h : names.Nodup then
    match he : names.mapM (readDefinition P names) with
    | none => .unsupported
    | some rows => .compiled ⟨rows, ((mapM_some_iff _ _ _).mp he).length_eq.symm, h⟩
  else .unsupported

theorem compile_rows {P : Program} {names : List Name} {capacity : Nat} {grammar : Grammar names}
    (h : compile P names capacity = .compiled grammar) :
    names.length ≤ capacity ∧ names.mapM (readDefinition P names) = some grammar.rows := by
  unfold compile at h
  split at h
  · contradiction
  · rename_i hcap
    split at h
    · split at h
      · contradiction
      · rename_i rows hrows
        cases h
        exact ⟨Nat.le_of_not_gt hcap, hrows⟩
    · contradiction

theorem compile_valid {P : Program} {names : List Name} {capacity : Nat} {grammar : Grammar names}
    (h : compile P names capacity = .compiled grammar) : grammar.ValidFor P := by
  have hr := (mapM_some_iff _ _ _).mp (compile_rows h).2
  intro state
  have hs : state.val < grammar.rows.length := by simpa only [grammar.length_eq] using state.isLt
  exact readRow_sound (hr.get state.isLt hs)

theorem compile_of_valid {P : Program} {names : List Name} (grammar : Grammar names)
    (capacity : Nat) (hcap : names.length ≤ capacity) (h : grammar.ValidFor P) :
    compile P names capacity = .compiled grammar := by
  have hrows : names.mapM (readDefinition P names) = some grammar.rows := by
    apply (mapM_some_iff _ _ _).mpr
    apply List.forall₂_of_length_eq_of_get grammar.length_eq.symm
    intro i hi _
    exact (readRow_iff grammar.unique_names).mpr (h ⟨i, hi⟩)
  unfold compile
  rw [ite_eq_right (Nat.not_lt.mpr hcap), dite_eq_left grammar.unique_names]
  split
  · rename_i hn
    rw [hrows] at hn
    contradiction
  · rename_i rows he
    rw [hrows] at he
    cases he
    rfl

@[simp] theorem compile_stateLimit_iff (P : Program) (names : List Name) (capacity : Nat) :
    compile P names capacity = .stateLimit ↔ capacity < names.length := by
  unfold compile
  split
  · simp_all
  · split
    · split <;> simp_all
    · simp_all

/-- Source mismatch is reported after checking row capacity. Under that
capacity, exact row failures include missing transitions outside the
selected list, while over-capacity attempts do not inspect source rows. -/
theorem compile_unsupported_iff (P : Program) (names : List Name) (capacity : Nat) :
    compile P names capacity = .unsupported ↔ names.length ≤ capacity ∧
      (¬names.Nodup ∨ ∃ name ∈ names, readRow names (P.body name) = none) := by
  unfold compile
  split
  · rename_i h
    simp [Nat.not_le_of_gt h]
  · rename_i hcap
    have hb : names.length ≤ capacity := Nat.le_of_not_gt hcap
    split
    · rename_i hnodup
      split
      · rename_i hrows
        have hm := (mapM_none_iff _ _).mp hrows
        simp [hb, hnodup, readDefinition] at hm ⊢
        exact hm
      · rename_i rows hrows
        have hn : names.mapM (readDefinition P names) ≠ none := by simp [hrows]
        simpa [hb, hnodup, mapM_none_iff, readDefinition] using hn
    · rename_i hnodup
      simp [hb, hnodup]

/-- Product emptiness on dense states is exact for the source call
intersection, including the open source signature. -/
theorem Grammar.intersection_empty_iff (grammar : Grammar names) {P : Program} (h : grammar.ValidFor P)
    (left right : Fin names.length) :
    ((grammar.automaton left).intersection (grammar.automaton right)).isEmpty = true ↔
      P.pairs (.and (.call (label names left)) (.call (label names right))) = ∅ := by
  change _ ↔ P.pairs (.call (label names left)) ∩ P.pairs (.call (label names right)) = ∅
  rw [grammar.pairs_call h left left, grammar.pairs_call h right right, DFA.isEmpty_iff]
  simp only [DFA.intersection_accepts]
  constructor
  · intro hreject
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro pair ⟨⟨a, _, ha, hl⟩, ⟨b, _, hb, hr⟩⟩
    have he := WordAutomata.encode_injective (ha.symm.trans hb)
    subst b
    change (grammar.automaton left).accepts a = true at hl
    change (grammar.automaton right).accepts a = true at hr
    specialize hreject a
    simp [hl, hr] at hreject
  · intro hrel word
    cases hl : (grammar.automaton left).accepts word
    · rfl
    · cases hr : (grammar.automaton right).accepts word
      · rfl
      · have hp : (Term.sym "nil", WordAutomata.encode word) ∈
            language (grammar.automaton left) left ∩ language (grammar.automaton right) right :=
          ⟨⟨word, rfl, rfl, hl⟩, ⟨word, rfl, rfl, hr⟩⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hrel _ hp).elim

inductive IntersectionDecision where
  | decided (empty : Bool)
  | unsupported
  | stateLimit
  | productLimit
  deriving DecidableEq, Repr

/-- Both query names must denote rows before the product capacity is
checked. The product budget bounds states, and no word length bound is used. -/
def compileIntersectionEmpty (P : Program) (names : List Name) (first second : Name)
    (rowCapacity productCapacity : Nat) : IntersectionDecision :=
  match compile P names rowCapacity with
  | .stateLimit => .stateLimit
  | .unsupported => .unsupported
  | .compiled grammar =>
    match names.finIdxOf? first, names.finIdxOf? second with
    | some left, some right =>
      if names.length * names.length ≤ productCapacity then
        .decided ((grammar.automaton left).intersection (grammar.automaton right)).isEmpty
      else .productLimit
    | _, _ => .unsupported

/-- A returned Boolean exactly decides the named source call intersection. -/
theorem compileIntersectionEmpty_spec {P : Program} {names : List Name} {first second : Name}
    {rowCapacity productCapacity : Nat} {empty : Bool}
    (h : compileIntersectionEmpty P names first second rowCapacity productCapacity = .decided empty) :
    empty = true ↔ P.pairs (.and (.call first) (.call second)) = ∅ := by
  unfold compileIntersectionEmpty at h
  split at h
  · contradiction
  · contradiction
  · rename_i grammar hgrammar
    split at h
    · rename_i left right hleft hright
      split at h
      · cases h
        rw [← label_of_find hleft, ← label_of_find hright]
        exact grammar.intersection_empty_iff (compile_valid hgrammar) left right
      · contradiction
    · contradiction

/-- Missing query starts decline the plan before its product capacity is checked. -/
theorem compileIntersectionEmpty_missing_start {P : Program} {names : List Name} {first second : Name}
    {rowCapacity productCapacity : Nat} {grammar : Grammar names}
    (h : compile P names rowCapacity = .compiled grammar) (hm : first ∉ names ∨ second ∉ names) :
    compileIntersectionEmpty P names first second rowCapacity productCapacity = .unsupported := by
  rcases hm with hleft | hright
  · simp [compileIntersectionEmpty, h, List.finIdxOf?_eq_none_iff.mpr hleft]
  · cases hi : names.finIdxOf? first <;>
      simp [compileIntersectionEmpty, h, hi, List.finIdxOf?_eq_none_iff.mpr hright]

theorem compileIntersectionEmpty_productLimit_iff (P : Program) (names : List Name)
    (first second : Name) (rowCapacity productCapacity : Nat) :
    compileIntersectionEmpty P names first second rowCapacity productCapacity = .productLimit ↔
      (∃ grammar, compile P names rowCapacity = .compiled grammar) ∧
        first ∈ names ∧ second ∈ names ∧ productCapacity < names.length * names.length := by
  cases hc : compile P names rowCapacity with
  | stateLimit => simp [compileIntersectionEmpty, hc]
  | unsupported => simp [compileIntersectionEmpty, hc]
  | compiled grammar =>
    cases hl : names.finIdxOf? first with
    | none => simp [compileIntersectionEmpty, hc, hl, List.finIdxOf?_eq_none_iff.mp hl]
    | some left =>
      cases hr : names.finIdxOf? second with
      | none => simp [compileIntersectionEmpty, hc, hl, hr, List.finIdxOf?_eq_none_iff.mp hr]
      | some right =>
        have hleft : first ∈ names := label_of_find hl ▸ List.getElem_mem left.isLt
        have hright : second ∈ names := label_of_find hr ▸ List.getElem_mem right.isLt
        by_cases hb : names.length * names.length ≤ productCapacity
        · simp [compileIntersectionEmpty, hc, hl, hr, hb, Nat.not_lt.mpr hb]
        · simp [compileIntersectionEmpty, hc, hl, hr, hb, hleft, hright, Nat.lt_of_not_ge hb]

section ThreeStateExample

private def sourceRow (accepting : Bool) (zero one : Name) : Rel :=
  .or (seedClause accepting) (.or (prefixClause false zero) (prefixClause true one))

private def cycleNames : List Name := ["two", "zero", "one"]

private def cycleProgram : Program :=
  ⟨[("zero", sourceRow true "zero" "one"), ("one", sourceRow false "one" "two"),
    ("two", sourceRow false "two" "zero"), ("zero", .zero)], []⟩

#guard match compile cycleProgram cycleNames 3 with
  | .compiled grammar =>
    grammar.rows.map (·.accepting) == [false, true, false] &&
      grammar.rows.map (·.zero.val) == [0, 1, 2] && grammar.rows.map (·.one.val) == [1, 2, 0]
  | _ => false

#guard match compile cycleProgram cycleNames 3 with
  | .compiled grammar =>
    ((grammar.automaton ⟨1, by decide⟩).intersection (grammar.automaton ⟨2, by decide⟩)).reachable.card == 3
  | _ => false

#guard compileIntersectionEmpty cycleProgram cycleNames "zero" "zero" 3 9 == .decided false
#guard compileIntersectionEmpty cycleProgram cycleNames "zero" "one" 3 8 == .productLimit
#guard compileIntersectionEmpty cycleProgram cycleNames "missing" "one" 3 0 == .unsupported
#guard compileIntersectionEmpty cycleProgram ["zero", "one"] "zero" "one" 2 4 == .unsupported
#guard compileIntersectionEmpty cycleProgram ["zero", "one"] "zero" "one" 1 4 == .stateLimit
#guard compileIntersectionEmpty cycleProgram ["zero", "one", "zero"] "zero" "one" 3 9 == .unsupported

private theorem three_state_source_intersection :
    cycleProgram.pairs (.and (.call "zero") (.call "one")) = ∅ :=
  (compileIntersectionEmpty_spec (P := cycleProgram) (names := cycleNames)
    (first := "zero") (second := "one") (rowCapacity := 3) (productCapacity := 9)
    (empty := true) (by decide)).mp rfl

end ThreeStateExample

end RwLog.Optimized.WordGrammar
