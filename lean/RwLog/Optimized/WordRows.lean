import RwLog.Optimized.WordAnswer

/-!
# Joins between word reports and explicit rows

The finite side selects which endpoints to inspect. A join across a fixed
nil endpoint retains the complete word language with a finite list of
opposite endpoints.
-/

namespace RwLog.Optimized.WordRows

open WordAnswer (Family Report Shape)

abbrev Row := GTerm × GTerm

def rowsDen (rows : List Row) : PRel := {pair | pair ∈ rows}

inductive Joined (states : Nat) where
  | rows (rows : List Row)
  | fanout (language : Family states) (fixed : List GTerm)

variable {states : Nat}

def Joined.den : Joined states → PRel
  | .rows entries => rowsDen entries
  | .fanout language fixed => {pair | pair.1 ∈ language.words ∧ pair.2 ∈ fixed}

def Joined.contains : Joined states → Row → Bool
  | .rows entries, pair => entries.contains pair
  | .fanout language fixed, (word, target) => language.contains word && fixed.contains target

theorem Joined.contains_exact (answer : Joined states) (pair : Row) :
    answer.contains pair = true ↔ pair ∈ answer.den := by
  obtain ⟨left, right⟩ := pair
  cases answer with
  | rows rows => simp [Joined.contains, Joined.den, rowsDen]
  | fanout language fixed => simp [Joined.contains, Joined.den]

def Joined.isEmpty : Joined states → Bool
  | .rows entries => entries.isEmpty
  | .fanout language fixed => fixed.isEmpty || language.isEmpty

theorem Joined.isEmpty_exact (answer : Joined states) :
    answer.isEmpty = true ↔ answer.den = ∅ := by
  cases answer with
  | rows rows =>
    cases rows with
    | nil => simp [Joined.isEmpty, Joined.den, rowsDen]
    | cons item tail =>
      simp only [Joined.isEmpty, List.isEmpty_cons, Bool.false_eq_true, false_iff]
      intro h
      have present : item ∈ (Joined.rows (states := states) (item :: tail)).den := by
        simp [Joined.den, rowsDen]
      simp [h] at present
  | fanout language fixed =>
    simp only [Joined.isEmpty, Bool.or_eq_true, Family.isEmpty_exact,
      List.isEmpty_iff, Joined.den, Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro (rfl | empty) pair ⟨word, target⟩
      · simp at target
      · exact empty _ word
    · intro none
      by_cases hfixed : fixed = []
      · exact Or.inl hfixed
      · refine Or.inr fun word allowed => ?_
        obtain ⟨target, htarget⟩ := List.exists_mem_of_ne_nil fixed hfixed
        exact none (word, target) ⟨allowed, htarget⟩

/-- For a meet only the supplied explicit rows need to be visited. -/
def meetRows (report : Report states) (rows : List Row) : List Row :=
  rows.filter report.contains

theorem meetRows_exact (report : Report states) (rows : List Row) :
    rowsDen (meetRows report rows) = report.den ∩ rowsDen rows := by
  ext pair
  simp [rowsDen, meetRows, and_comm]

/-- Each row has one entry check. Only the finite endpoint list is
materialized in the fanout case. -/
def composeRows (report : Report states) (rows : List Row) : Joined states :=
  match report.shape with
  | .fromNil => .rows (rows.filterMap fun (left, right) =>
      if report.family.contains left then some (.sym "nil", right) else none)
  | .diagonal => .rows (rows.filter fun (left, _) => report.family.contains left)
  | .toNil => .fanout report.family (rows.filterMap fun (left, right) =>
      if left = .sym "nil" then some right else none)

def Joined.recordCount : Joined states → Nat
  | .rows entries => entries.length
  | .fanout _ endpoints => endpoints.length

theorem composeRows_recordCount (report : Report states) (rows : List Row) :
    (composeRows report rows).recordCount ≤ rows.length := by
  obtain ⟨_, shape⟩ := report
  cases shape
  · exact List.length_filterMap_le _ _
  · exact List.length_filterMap_le _ _
  · exact List.length_filter_le _ _

def Joined.restrictRight (answer : Joined states) (accept : GTerm → Bool) : Joined states :=
  match answer with
  | .rows entries => .rows (entries.filter fun row => accept row.2)
  | .fanout language endpoints => .fanout language (endpoints.filter accept)

theorem Joined.restrictRight_exact (answer : Joined states) (accept : GTerm → Bool)
    (pair : Row) :
    pair ∈ (answer.restrictRight accept).den ↔ pair ∈ answer.den ∧ accept pair.2 = true := by
  rcases pair with ⟨left, right⟩
  cases answer <;> simp [Joined.restrictRight, Joined.den, rowsDen, and_assoc]

def Joined.rightEndpoints : Joined states → List GTerm
  | .rows entries => entries.map Prod.snd
  | .fanout language endpoints => if language.isEmpty then [] else endpoints

theorem Joined.rightEndpoints_exact (answer : Joined states) (endpoint : GTerm) :
    endpoint ∈ answer.rightEndpoints ↔ endpoint ∈ Prod.snd '' answer.den := by
  cases answer with
  | rows entries => simp [Joined.rightEndpoints, Joined.den, rowsDen]
  | fanout language endpoints =>
    change endpoint ∈ (if language.isEmpty then [] else endpoints) ↔
      ∃ pair : Row, (pair.1 ∈ language.words ∧ pair.2 ∈ endpoints) ∧ pair.2 = endpoint
    cases h : language.isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      have hword : language.words.Nonempty := Set.nonempty_iff_ne_empty.mpr fun no =>
        Bool.false_ne_true (h.symm.trans ((Family.isEmpty_exact _).mpr no))
      obtain ⟨word, hw⟩ := hword
      exact ⟨fun member => ⟨(word, endpoint), ⟨hw, member⟩, rfl⟩,
        fun ⟨_, ⟨_, member⟩, he⟩ => he ▸ member⟩
    · have absent : language.words = ∅ := (Family.isEmpty_exact _).mp h
      simp [absent]

private theorem mem_toNil (family : Family states) (pair : Row) :
    pair ∈ (Report.den ⟨family, .toNil⟩) ↔ pair.1 ∈ family.words ∧ pair.2 = .sym "nil" := by
  rcases pair with ⟨left, right⟩
  change (∃ word ∈ family.words, (word, .sym "nil") = (left, right)) ↔ _
  simp [@eq_comm GTerm (Term.sym "nil")]

theorem composeRows_exact (report : Report states) (rows : List Row) :
    (composeRows report rows).den = PRel.comp report.den (rowsDen rows) := by
  obtain ⟨language, shape⟩ := report
  ext ⟨input, output⟩
  cases shape with
  | fromNil =>
    change ((input, output) ∈ rows.filterMap fun (left, right) =>
        if language.contains left then some (.sym "nil", right) else none) ↔
      ∃ middle, (input, middle) ∈ (Report.fromNil language).den ∧ (middle, output) ∈ rows
    simp only [Report.mem_fromNil, List.mem_filterMap]
    constructor
    · rintro ⟨⟨left, right⟩, row, result⟩
      dsimp only at result
      split at result
      · rename_i accepted
        cases result
        exact ⟨left, ⟨rfl, (Family.contains_exact _ _).mp accepted⟩, row⟩
      · contradiction
    · rintro ⟨middle, ⟨rfl, accepted⟩, row⟩
      exact ⟨(middle, output), row, ite_eq_left ((Family.contains_exact _ _).mpr accepted)⟩
  | diagonal =>
    change (input, output) ∈ rows.filter (fun (left, _) => language.contains left) ↔
      ∃ middle, (input, middle) ∈ (Report.diagonal language).den ∧ (middle, output) ∈ rows
    simp only [List.mem_filter, Family.contains_exact, Report.mem_diagonal]
    constructor
    · rintro ⟨row, accepted⟩
      exact ⟨input, ⟨rfl, accepted⟩, row⟩
    · rintro ⟨middle, ⟨rfl, accepted⟩, row⟩
      exact ⟨row, accepted⟩
  | toNil =>
    change input ∈ language.words ∧ output ∈ (rows.filterMap fun (left, right) =>
        if left = .sym "nil" then some right else none) ↔
      ∃ middle, (input, middle) ∈ (Report.den ⟨language, .toNil⟩) ∧ (middle, output) ∈ rows
    simp only [List.mem_filterMap, mem_toNil]
    constructor
    · rintro ⟨accepted, ⟨⟨left, right⟩, row, result⟩⟩
      dsimp only at result
      split at result
      · rename_i nilKey
        cases result
        exact ⟨left, ⟨accepted, nilKey⟩, row⟩
      · contradiction
    · rintro ⟨middle, ⟨accepted, rfl⟩, row⟩
      exact ⟨accepted, (.sym "nil", output), row, ite_eq_left rfl⟩

private def evenDfa : WordAutomata.DFA (Fin 2) where
  start := 0
  step := fun state bit => if bit then if state = 0 then 1 else 0 else state
  accepting := (· == 0)

private def even : Family 2 := ⟨evenDfa, evenDfa⟩
private def fixture : List Row :=
  [(.sym "nil", .sym "retained"), (.sym "fresh", .sym "ignored")]

#guard (composeRows ⟨even, Shape.toNil⟩ fixture).contains
  (WordAutomata.encode (List.replicate 160 true), .sym "retained")
#guard !(composeRows ⟨even, Shape.toNil⟩ fixture).contains
  (WordAutomata.encode [], .sym "ignored")
#guard !(composeRows ⟨even, Shape.toNil⟩ fixture).contains
  (WordAutomata.encode [true], .sym "retained")
#guard (composeRows ⟨even, Shape.toNil⟩ [(.sym "fresh", .sym "ignored")]).isEmpty

end RwLog.Optimized.WordRows
