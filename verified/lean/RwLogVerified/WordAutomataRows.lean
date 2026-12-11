import RwLogVerified.WordAutomataProduct

/-!
# Two-state source rows and native automata

Each accepted source row supplies its nil seed and two transition targets.
The row order identifies the two Boolean states with native indices zero
and one.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.WordAutomataRows

open RwLog.Optimized.WordAutomata (DFA stateBody rowBody language pairs_stateBody)
open RwLogVerified.WordAutomata (RustDfa Valid States model rowAt)

abbrev NativeRow := word_automata.Row

def sourceRow (row : NativeRow) : RwLog.Optimized.WordAutomata.Row :=
  ⟨row.accepting, row.zero.val != 0, row.one.val != 0⟩

def binary (first second : NativeRow) (start : Bool) : DFA Bool where
  start := start
  step state bit :=
    let row := sourceRow (if state then second else first)
    if bit then row.one else row.zero
  accepting state := (sourceRow (if state then second else first)).accepting

@[simp] theorem binary_body (first second : NativeRow) (start : Bool) (names : Bool → Name)
    (state : Bool) : stateBody (binary first second start) names state =
      rowBody names (sourceRow (if state then second else first)) := rfl

private theorem toNat_nonzero {n : Nat} (h : n < 2) : (n != 0).toNat = n := by
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;> rfl

/-- Word acceptance agrees for the numeric Rust row indices and the
Boolean states used by the source grammar recognizer. -/
theorem native_language (dfa : RustDfa) (h : Valid dfa) (first second : NativeRow) (start : Bool)
    (hrows : dfa.rows.val = [first, second]) (hstart : dfa.start.val = start.toNat)
    (word : List Bool) : (model dfa h).accepts word = (binary first second start).accepts word := by
  let f (state : Bool) : States dfa := ⟨state.toNat, by rw [hrows]; cases state <;> simp⟩
  have hrow (state : Bool) : rowAt dfa (f state) = if state then second else first := by
    have hget : dfa.rows.val[(f state).val]? = some (if state then second else first) := by
      cases state <;> simp [f, hrows]
    exact (List.getElem?_eq_some_iff.mp hget).2
  have hStep (state bit : Bool) : (model dfa h).step (f state) bit =
      f ((binary first second start).step state bit) := by
    let row := if state then second else first
    have hv : row.zero.val < 2 ∧ row.one.val < 2 := by
      have hm := List.getElem_mem (f state).isLt
      have hh := h.2 (rowAt dfa (f state)) hm
      rw [hrow, RwLogVerified.WordAutomata.Admissible, hrows] at hh
      exact hh
    apply Fin.ext
    cases bit
    · change (rowAt dfa (f state)).zero.val = ((row.zero.val != 0).toNat)
      rw [hrow, toNat_nonzero hv.1]
    · change (rowAt dfa (f state)).one.val = ((row.one.val != 0).toNat)
      rw [hrow, toNat_nonzero hv.2]
  have hRun (state : Bool) (word : List Bool) :
      (model dfa h).runFrom (f state) word = f ((binary first second start).runFrom state word) := by
    induction word generalizing state with
    | nil => rfl
    | cons bit tail ih => simpa only [DFA.runFrom_cons, hStep] using ih _
  have hs : (model dfa h).start = f start := Fin.ext hstart
  unfold DFA.accepts
  rw [hs, hRun]
  exact congrArg word_automata.Row.accepting (hrow ((binary first second start).runFrom start word))

section Source

variable (P : Program) (names : Bool → Name) (first second : NativeRow)
variable (hnames : Function.Injective names)
variable (hbodies : ∀ state, P.body (names state) =
  rowBody names (sourceRow (if state then second else first)))
include hnames hbodies

theorem source_language (state : Bool) :
    P.pairs (.call (names state)) = language (binary first second state) state :=
  pairs_stateBody P (binary first second state) names hnames hbodies state

private theorem source_empty_iff :
    P.pairs (.and (.call (names false)) (.call (names true))) = ∅ ↔
    ∀ word, ((binary first second false).accepts word &&
      (binary first second true).accepts word) = false := by
  change P.pairs (.call (names false)) ∩ P.pairs (.call (names true)) = ∅ ↔ _
  rw [source_language P names first second hnames hbodies false,
    source_language P names first second hnames hbodies true]
  constructor
  · intro h word
    cases hl : (binary first second false).accepts word
    · rfl
    · cases hr : (binary first second true).accepts word
      · rfl
      · have hp : (Term.sym "nil", RwLog.Optimized.WordAutomata.encode word) ∈
            language (binary first second false) false ∩ language (binary first second true) true :=
          ⟨⟨word, rfl, rfl, hl⟩, ⟨word, rfl, rfl, hr⟩⟩
        exact (Set.eq_empty_iff_forall_notMem.mp h _ hp).elim
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨left, _, hl, ha⟩, ⟨right, _, hr, hb⟩⟩
    have hwords := RwLog.Optimized.WordAutomata.encode_injective (hl.symm.trans hr)
    subst right
    change (binary first second false).accepts left = true at ha
    change (binary first second true).accepts left = true at hb
    specialize h left
    simp [ha, hb] at h

/-- Two validated native tables bearing the checked rows decide exactly
the intersection of the two source calls. -/
theorem native_source_empty_spec (left right : RustDfa) (hl : Valid left) (hr : Valid right)
    (hrowsL : left.rows.val = [first, second]) (hrowsR : right.rows.val = [first, second])
    (hstartL : left.start.val = 0) (hstartR : right.start.val = 1) (budget : Usize) :
    word_automata.intersection_is_empty left right budget ⦃ res =>
      match res with
      | .Ok empty => empty = true ↔ P.pairs (.and (.call (names false)) (.call (names true))) = ∅
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (WordAutomataProduct.intersection_is_empty_language_spec left right hl hr budget) ?_
  intro res h
  cases res with
  | Err _ => trivial
  | Ok empty =>
    change empty = true ↔ ∀ word, ((model left hl).accepts word &&
      (model right hr).accepts word) = false at h
    simp only [native_language left hl first second false hrowsL hstartL,
      native_language right hr first second true hrowsR hstartR] at h
    exact h.trans (source_empty_iff P names first second hnames hbodies).symm

end Source

end RwLogVerified.WordAutomataRows
