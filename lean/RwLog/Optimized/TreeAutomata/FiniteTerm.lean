import RwLog.Optimized.TreeAutomata

/-! An exact bottom-up automaton for a finite list of ground terms. -/

namespace RwLog.Optimized.TreeAutomata.FiniteTerm

private def subterms : GTerm → List GTerm
  | .var impossible => nomatch impossible
  | .sym name => [.sym name]
  | .app left right => .app left right :: (subterms left ++ subterms right)

private theorem subterms_root (term : GTerm) : term ∈ subterms term := by
  cases term with
  | var impossible => nomatch impossible
  | sym name => simp [subterms]
  | app left right => simp [subterms]

private theorem subterms_children (term left right : GTerm) (present : .app left right ∈ subterms term) :
    left ∈ subterms term ∧ right ∈ subterms term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => simp [subterms] at present
  | app first second ihFirst ihSecond =>
    simp only [subterms, List.mem_cons, List.mem_append] at present ⊢
    rcases present with root | inLeft | inRight
    · cases root
      exact ⟨Or.inr (Or.inl (subterms_root _)), Or.inr (Or.inr (subterms_root _))⟩
    · exact ⟨Or.inr (Or.inl (ihFirst inLeft).1), Or.inr (Or.inl (ihFirst inLeft).2)⟩
    · exact ⟨Or.inr (Or.inr (ihSecond inRight).1), Or.inr (Or.inr (ihSecond inRight).2)⟩

/-- The final index represents terms outside this finite subtree table. -/
def basis (terms : List GTerm) : List GTerm := terms.flatMap subterms

private theorem basis_root {terms : List GTerm} {term : GTerm} (present : term ∈ terms) : term ∈ basis terms :=
  List.mem_flatMap.mpr ⟨term, present, subterms_root term⟩

private theorem basis_children {terms : List GTerm} {left right : GTerm} (present : .app left right ∈ basis terms) :
    left ∈ basis terms ∧ right ∈ basis terms := by
  obtain ⟨stored, inList, occurs⟩ := List.mem_flatMap.mp present
  obtain ⟨hasLeft, hasRight⟩ := subterms_children stored left right occurs
  exact ⟨List.mem_flatMap.mpr ⟨stored, inList, hasLeft⟩, List.mem_flatMap.mpr ⟨stored, inList, hasRight⟩⟩

private def atomName : GTerm → Option Sym
  | .sym name => some name
  | _ => none

private def tracked (terms : List GTerm) : Finset Sym := ((basis terms).filterMap atomName).toFinset

private theorem tracked_iff (terms : List GTerm) (name : Sym) : name ∈ tracked terms ↔ .sym name ∈ basis terms := by
  simp only [tracked, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨term, present, found⟩
    cases term with
    | var impossible => nomatch impossible
    | sym value =>
      have same : value = name := Option.some.inj found
      exact same ▸ present
    | app _ _ => contradiction
  · exact fun present => ⟨.sym name, present, rfl⟩

private def stateFor (terms : List GTerm) (term : GTerm) : Fin ((basis terms).length + 1) :=
  ⟨(basis terms).idxOf term, Nat.lt_succ_of_le List.idxOf_le_length⟩

private def readState (terms : List GTerm) (state : Fin ((basis terms).length + 1)) : Option GTerm :=
  (basis terms)[state.val]?

private def other (terms : List GTerm) : Fin ((basis terms).length + 1) := Fin.last (basis terms).length

private theorem readState_other (terms : List GTerm) : readState terms (other terms) = none := by
  exact getElem?_neg (basis terms) ((basis terms).length) (Nat.lt_irrefl _)

private theorem readState_for (terms : List GTerm) (term : GTerm) :
    readState terms (stateFor terms term) = if term ∈ basis terms then some term else none := by
  by_cases present : term ∈ basis terms
  · simp only [ite_eq_left present, readState, stateFor, List.getElem?_idxOf present]
  · have past : ¬ (basis terms).idxOf term < (basis terms).length := fun within => present (List.idxOf_lt_length_iff.mp within)
    rw [ite_eq_right present]
    exact getElem?_neg (basis terms) ((basis terms).idxOf term) past

private def application (terms : List GTerm) (left right : Fin ((basis terms).length + 1)) :
    Fin ((basis terms).length + 1) :=
  match readState terms left, readState terms right with
  | some first, some second => stateFor terms (.app first second)
  | _, _ => other terms

def machine (terms : List GTerm) : Automaton (Fin ((basis terms).length + 1)) where
  tracked := tracked terms
  atom
    | none => other terms
    | some name => stateFor terms (.sym name.val)
  apply := application terms
  accepting state := (readState terms state).any (fun term => terms.contains term)

private theorem run_exact (terms : List GTerm) (term : GTerm) :
    readState terms ((machine terms).run term) = if term ∈ basis terms then some term else none := by
  induction term with
  | var impossible => nomatch impossible
  | sym name =>
    change readState terms ((machine terms).symbol name) = _
    by_cases present : .sym name ∈ basis terms
    · have h : name ∈ (machine terms).tracked := (tracked_iff terms name).mpr present
      rw [Automaton.symbol_tracked _ h]
      exact readState_for terms (.sym name)
    · have h : name ∉ (machine terms).tracked := fun seen => present ((tracked_iff terms name).mp seen)
      rw [Automaton.symbol_untracked _ h, ite_eq_right present]
      exact readState_other terms
  | app left right ihLeft ihRight =>
    change readState terms (application terms ((machine terms).run left) ((machine terms).run right)) = _
    unfold application
    rw [ihLeft, ihRight]
    by_cases hasLeft : left ∈ basis terms <;> by_cases hasRight : right ∈ basis terms
    · rw [ite_eq_left hasLeft, ite_eq_left hasRight]
      exact readState_for terms (.app left right)
    · rw [ite_eq_left hasLeft, ite_eq_right hasRight, ite_eq_right (fun found => hasRight (basis_children found).2)]
      exact readState_other terms
    · rw [ite_eq_right hasLeft, ite_eq_left hasRight, ite_eq_right (fun found => hasLeft (basis_children found).1)]
      exact readState_other terms
    · rw [ite_eq_right hasLeft, ite_eq_right hasRight, ite_eq_right (fun found => hasLeft (basis_children found).1)]
      exact readState_other terms

theorem accepts_exact (terms : List GTerm) (term : GTerm) : (machine terms).accepts term = true ↔ term ∈ terms := by
  change (readState terms ((machine terms).run term)).any (fun value => terms.contains value) = true ↔ _
  rw [run_exact]
  by_cases present : term ∈ basis terms
  · simp [present]
  · simp [present]
    exact fun target => present (basis_root target)

#guard (machine [.app (.sym "a") (.sym "b")]).accepts (.app (.sym "a") (.sym "b"))
#guard !(machine [.app (.sym "a") (.sym "b")]).accepts (.app (.sym "b") (.sym "a"))
#guard !(machine [.app (.sym "a") (.sym "b")]).accepts (.sym "a")

end RwLog.Optimized.TreeAutomata.FiniteTerm
