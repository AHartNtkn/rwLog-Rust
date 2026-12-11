import RwLog.Optimized.SortShapeInclusion

/-!
For recognized root shapes, only a nullary-root difference can be
covered by a finite list of exceptions. An admitted positive-arity
root has infinitely many choices of its first child.
-/

namespace RwLog.Optimized.SortShapeOutside

open SortEvidence (Shape Key rootKey rootKey_of_spine)
open ExceptionInclusion (Outside Conjunction conjunctionLanguage)

def atomMask : List GTerm → List Sym
  | [] => []
  | .sym symbol :: terms => symbol :: atomMask terms
  | _ :: terms => atomMask terms

@[simp] theorem atomMask_append (left right : List GTerm) :
    atomMask (left ++ right) = atomMask left ++ atomMask right := by
  induction left with
  | nil => rfl
  | cons term left ih =>
    cases term with
    | var v => cases v
    | sym f => simp [atomMask, ih]
    | app l r => simp [atomMask, ih]

@[simp] theorem mem_atomMask (terms : List GTerm) (symbol : Sym) :
    symbol ∈ atomMask terms ↔ Term.sym symbol ∈ terms := by
  induction terms with
  | nil => simp [atomMask]
  | cons term terms ih =>
    cases term with
    | var v => cases v
    | sym f => simp [atomMask, ih]
    | app l r => simp [atomMask, ih]

private theorem rootKey_nullary {term : GTerm} {symbol : Sym}
    (h : rootKey term = (symbol, 0)) : term = .sym symbol := by
  cases term with
  | var v => cases v
  | sym f => simpa [rootKey] using h
  | app l r => simp [rootKey] at h

/-- Positive-arity root fibres have infinitely many ground terms. -/
theorem positive_fibre_infinite (symbol : Sym) (arity : Nat) :
    {term : GTerm | rootKey term = (symbol, arity + 1)}.Infinite := by
  let child (n : Nat) : GTerm := Term.mk "" (List.replicate n (.sym ""))
  let args (n : Nat) : List GTerm := child n :: List.replicate arity (.sym "")
  let term (n : Nat) : GTerm := Term.mk symbol (args n)
  have hc (n : Nat) : rootKey (child n) = ("", n) := by
    simpa [child] using rootKey_of_spine (Term.spine_mk (V := Empty) "" (List.replicate n (.sym "")))
  have hs (n : Nat) : (term n).spine = some (symbol, args n) := Term.spine_mk _ _
  have hinj : Function.Injective term := by
    intro m n h
    have he := congrArg Term.spine h
    rw [hs m, hs n, Option.some.injEq, Prod.mk.injEq] at he
    have hchild : child m = child n := (List.cons.inj he.2).1
    exact congrArg Prod.snd ((hc m).symm.trans ((congrArg rootKey hchild).trans (hc n)))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  change rootKey (term n) = _
  simpa [args, Nat.add_comm] using rootKey_of_spine (hs n)

def includesOutside (left right : Shape) (mask : List Sym) : Bool :=
  match left with
  | .empty => true
  | .singleton symbol =>
    if symbol ∈ mask then true else SortShapeInclusion.includes left right
  | .outside excluded =>
    match right with
    | .outside target =>
      target.all fun key => decide (key ∈ excluded ∨ key.2 = 0 ∧ key.1 ∈ mask)
    | _ => false

private theorem finite_target_impossible {A B : Set GTerm} (ha : A.Infinite) (hb : B.Finite)
    (exceptions : List GTerm) : ¬ Outside A B exceptions := by
  intro h
  refine ha.not_finite ((hb.union exceptions.finite_toSet).subset ?_)
  intro t ht
  by_cases he : t ∈ exceptions
  · exact Or.inr he
  · exact Or.inl (h t ht he)

theorem includesOutside_exact (left right : Shape) (exceptions : List GTerm) :
    includesOutside left right (atomMask exceptions) = true ↔
      Outside left.den right.den exceptions := by
  cases left with
  | empty => simp [includesOutside, Outside, Shape.den]
  | singleton symbol =>
    by_cases hex : Term.sym symbol ∈ exceptions
    · have hm := (mem_atomMask exceptions symbol).mpr hex
      simp [includesOutside, hm, Outside, Shape.den, hex]
    · have hm := mt (mem_atomMask exceptions symbol).mp hex
      simp only [includesOutside, hm, ite_false, SortShapeInclusion.includes_exact]
      constructor
      · intro h t ht _
        exact h ht
      · intro h term hterm
        have he : term = .sym symbol := hterm
        subst term
        exact h _ rfl hex
  | outside excluded =>
    cases right with
    | empty =>
      simp only [includesOutside, Bool.false_eq_true, false_iff]
      exact finite_target_impossible (SortEvidence.outside_infinite excluded) Set.finite_empty exceptions
    | singleton symbol =>
      simp only [includesOutside, Bool.false_eq_true, false_iff]
      exact finite_target_impossible (SortEvidence.outside_infinite excluded)
        (Set.finite_singleton _) exceptions
    | outside target =>
      simp only [includesOutside, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro accepted t ht hn htarget
        rcases accepted (rootKey t) htarget with h | ⟨hzero, hm⟩
        · exact ht h
        · have hk : rootKey t = ((rootKey t).1, 0) := Prod.ext rfl hzero
          have he := rootKey_nullary hk
          exact hn (he.symm ▸ (mem_atomMask _ _).mp hm)
      · intro h key hk
        by_cases hl : key ∈ excluded
        · exact Or.inl hl
        · refine Or.inr ?_
          rcases key with ⟨symbol, arity⟩
          cases arity with
          | zero =>
            refine ⟨rfl, (mem_atomMask _ _).mpr ?_⟩
            by_contra hn
            exact h (.sym symbol) hl hn hk
          | succ arity =>
            exfalso
            refine (positive_fibre_infinite symbol arity).not_finite
              (exceptions.finite_toSet.subset ?_)
            intro term ht
            change rootKey term = (symbol, arity + 1) at ht
            by_contra hn
            exact h term (by simpa only [Shape.den, Set.mem_ofPred_eq, ht] using hl)
              hn (by simpa only [ht] using hk)

theorem agrees_tryExcept {S : Sorts} (hS : SortEvidence.recognizes S = true)
    {source target : Conjunction} {left right : Shape}
    (hl : left.den = conjunctionLanguage S source)
    (hr : right.den = conjunctionLanguage S target)
    (exceptions : List GTerm) :
    SortShapeInclusion.tryExcept S source target exceptions =
      some (includesOutside left right (atomMask exceptions)) := by
  let answer := ExceptionInclusion.decideOutside (SortShapeInclusion.backend S hS) source target exceptions
  have hanswer : SortShapeInclusion.tryExcept S source target exceptions = some answer := by
    simp [SortShapeInclusion.tryExcept, hS, answer]
  rw [hanswer, Option.some.injEq, Bool.eq_iff_iff]
  rw [includesOutside_exact, hl, hr]
  exact SortShapeInclusion.tryExcept_exact hanswer

end RwLog.Optimized.SortShapeOutside
