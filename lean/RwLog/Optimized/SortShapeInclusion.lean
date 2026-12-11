import RwLog.Optimized.SortEvidence
import RwLog.Optimized.ExceptionInclusion

/-!
# Exact inclusion for recognized sort intersections

Empty, singleton, and finite-exclusion shapes have direct inclusion and
cardinality decisions. These decisions instantiate the existing verified
exception-aware backend for the recognized source sort tables.
-/

namespace RwLog.Optimized.SortShapeInclusion

open SortEvidence (Shape Key rootKey)
open ExceptionInclusion (Cardinality Conjunction conjunctionLanguage)

def includes : Shape → Shape → Bool
  | .empty, _ => true
  | .singleton _, .empty => false
  | .singleton a, .singleton b => decide (a = b)
  | .singleton a, .outside excluded => decide ((a, 0) ∉ excluded)
  | .outside _, .empty | .outside _, .singleton _ => false
  | .outside left, .outside right => right.all fun key => decide (key ∈ left)

def realize (key : Key) : GTerm :=
  Term.mk key.1 (List.replicate key.2 (.sym ""))

@[simp] theorem rootKey_realize (key : Key) : rootKey (realize key) = key := by
  obtain ⟨symbol, arity⟩ := key
  have hs := SortEvidence.rootKey_of_spine
    (Term.spine_mk (V := Empty) symbol (List.replicate arity (.sym "")))
  simpa only [realize, List.length_replicate] using hs

theorem includes_exact (left right : Shape) :
    includes left right = true ↔ left.den ⊆ right.den := by
  cases left with
  | empty => simp [includes, Shape.den]
  | singleton symbol =>
      cases right <;> simp [includes, Shape.den, rootKey, Set.singleton_subset_iff]
  | outside left =>
    cases right with
    | empty =>
      constructor
      · simp [includes]
      · intro h
        exact (Set.finite_empty.not_infinite ((SortEvidence.outside_infinite left).mono h)).elim
    | singleton symbol =>
      constructor
      · simp [includes]
      · intro h
        exact ((Set.finite_singleton (.sym symbol : GTerm)).not_infinite
          ((SortEvidence.outside_infinite left).mono h)).elim
    | outside right =>
      simp only [includes, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h term ht
        change rootKey term ∉ right
        exact fun hm => ht (h (rootKey term) hm)
      · intro h key hk
        by_contra hn
        have ht : realize key ∈ (Shape.outside left).den := by
          simpa [Shape.den] using hn
        have hs : realize key ∈ (Shape.outside right).den := h ht
        exact hs (by simpa using hk)

def cardinality : Shape → Cardinality
  | .empty => .empty
  | .singleton symbol => .singleton (.sym symbol)
  | .outside _ => .infinite

theorem cardinality_exact (shape : Shape) :
    (cardinality shape).Valid shape.den := by
  cases shape with
  | empty | singleton _ => rfl
  | outside excluded => exact SortEvidence.outside_infinite excluded

def recognizedShape (S : Sorts) (h : SortEvidence.recognizes S = true) (ns : Conjunction) : Shape :=
  match hr : SortEvidence.intersection S ns with
  | some shape => shape
  | none => False.elim (by
    obtain ⟨_, he⟩ := SortEvidence.intersection_exists h ns
    simp [hr] at he)

theorem recognizedShape_exact (S : Sorts) (h : SortEvidence.recognizes S = true) (ns : Conjunction) :
    (recognizedShape S h ns).den = conjunctionLanguage S ns := by
  unfold recognizedShape
  split
  · exact SortEvidence.intersection_correct (by assumption)
  · rename_i hn
    obtain ⟨_, he⟩ := SortEvidence.intersection_exists h ns
    simp [hn] at he

def backend (S : Sorts) (h : SortEvidence.recognizes S = true) :
    ExceptionInclusion.RootBackend Conjunction :=
  ExceptionInclusion.compileSortBackend S
    (fun a => cardinality (recognizedShape S h a))
    (fun a b => includes (recognizedShape S h a) (recognizedShape S h b))
    (fun a => by
      rw [← recognizedShape_exact S h a]
      exact cardinality_exact _)
    (fun a b => by
      rw [← recognizedShape_exact S h a, ← recognizedShape_exact S h b]
      exact includes_exact _ _)

def tryExcept (S : Sorts) (source target : Conjunction) (exceptions : List GTerm) : Option Bool :=
  if h : SortEvidence.recognizes S = true then
    some (ExceptionInclusion.decideOutside (backend S h) source target exceptions)
  else none

theorem tryExcept_exact {S : Sorts} {source target : Conjunction}
    {exceptions : List GTerm} {answer : Bool}
    (h : tryExcept S source target exceptions = some answer) :
    answer = true ↔
      ExceptionInclusion.Outside (conjunctionLanguage S source) (conjunctionLanguage S target) exceptions := by
  unfold tryExcept at h
  split at h
  · rename_i hs
    obtain rfl := Option.some.inj h
    exact ExceptionInclusion.decideOutside_correct (backend S hs) source target exceptions
  · contradiction

private def testSorts : Sorts :=
  [("all", ⟨[], some ([], none)⟩),
   ("outside", ⟨[], some ([("skip", 0)], none)⟩),
   ("unit", ⟨[("skip", [])], none⟩)]

#guard tryExcept testSorts ["all"] ["outside"] [] == some false
#guard tryExcept testSorts ["all"] ["outside"] [.sym "skip"] == some true
#guard tryExcept testSorts ["unit"] ["outside"] [] == some false
#guard tryExcept testSorts ["unit"] ["outside"] [.sym "skip"] == some true
#guard tryExcept testSorts ["absent"] ["outside"] [] == some true

end RwLog.Optimized.SortShapeInclusion
