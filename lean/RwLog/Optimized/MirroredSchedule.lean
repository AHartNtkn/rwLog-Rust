import RwLog.Optimized.CanonicalDemand
import RwLog.Optimized.CompetingSchedule

/-!
# Mirrored observation of protected service

Both directions start from the same canonical demand and feed the
same key and slot to the guide. Consumer orientation changes only
the public answer view. A self-converse key also publishes the
swapped view of each partial answer.
-/

namespace RwLog.Optimized.MirroredSchedule

open CanonicalDemand (Facing choose)
open CompetingSchedule (Cursor Selection Event Charges)

abbrev Guide := Rel → Selection

def cursor (R A : Runtime) (P : Program) (q : Rel) : Cursor R A :=
  Cursor.start R A P (choose q).goal

def selection (guide : Guide) (q : Rel) : Selection :=
  CompetingSchedule.guided (guide (choose q).goal)

theorem cursor_eq (R A : Runtime) (P : Program) (q : Rel) :
    cursor R A P (.conv q) = cursor R A P q := by
  simp only [cursor, CanonicalDemand.choose_same_key]

theorem selection_eq (guide : Guide) (q : Rel) :
    selection guide (.conv q) = selection guide q := by
  simp only [selection, CanonicalDemand.choose_same_key]

def trace (R A : Runtime) (guide : Guide) (P : Program) (q : Rel) (fuel : Nat) : List (Event R A) :=
  CompetingSchedule.audit (selection guide q) (cursor R A P q) fuel

theorem trace_eq (R A : Runtime) (guide : Guide) (P : Program) (q : Rel) (fuel : Nat) :
    trace R A guide P (.conv q) fuel = trace R A guide P q fuel := by
  simp only [trace, cursor_eq, selection_eq]

def work {R A : Runtime} (cost : Charges R A) (guide : Guide) (P : Program)
    (q : Rel) (fuel : Nat) : Nat :=
  cost.requiredSetup + cost.alternativeSetup +
    CompetingSchedule.workFrom cost (selection guide q) (cursor R A P q) fuel

theorem work_eq {R A : Runtime} (cost : Charges R A) (guide : Guide) (P : Program)
    (q : Rel) (fuel : Nat) :
    work cost guide P (.conv q) fuel = work cost guide P q fuel := by
  simp only [work, cursor_eq, selection_eq]

def peakFrom {R A : Runtime} (records : Cursor R A → Nat) (select : Selection) :
    Cursor R A → Nat → Nat
  | state, 0 => records state
  | state, fuel + 1 =>
    match CompetingSchedule.tick select state with
    | .done _ => records state
    | .emit _ next => max (records state) (peakFrom records select next fuel)

def peak {R A : Runtime} (records : Cursor R A → Nat) (guide : Guide) (P : Program)
    (q : Rel) (fuel : Nat) : Nat :=
  peakFrom records (selection guide q) (cursor R A P q) fuel

theorem peak_eq {R A : Runtime} (records : Cursor R A → Nat) (guide : Guide) (P : Program)
    (q : Rel) (fuel : Nat) :
    peak records guide P (.conv q) fuel = peak records guide P q fuel := by
  simp only [peak, cursor_eq, selection_eq]

variable {Report : Type} [Answer Report]

def orient (facing : Facing) (answers : List Report) : List Report :=
  if facing.selfConverse then answers ++ answers.map Answer.swap
  else answers.map fun a => if facing.flipped then Answer.swap a else a

def orientEvent (facing : Facing) : Shown Report → Shown Report
  | .answers answers => .answers (orient facing answers)
  | .final answers => .final (orient facing answers)

theorem orient_preserves_count (q : Rel) (answers : List Report) :
    (orient (choose (.conv q)) answers).length = (orient (choose q) answers).length := by
  simp only [orient, CanonicalDemand.choose_same_selfConverse]
  split <;> simp

private theorem pairs_swapped (M : Interp) (answers : List Report) :
    Answer.pairs M (answers.map Answer.swap) = (Answer.pairs M answers).inv := by
  ext pair
  simp [Answer.pairs, PRel.inv, Answer.den_swap]

private theorem pairs_append (M : Interp) (left right : List Report) :
    Answer.pairs M (left ++ right) = Answer.pairs M left ∪ Answer.pairs M right := by
  ext pair
  simp [Answer.pairs, or_and_right, exists_or]

private theorem inv_twice (r : PRel) : r.inv.inv = r := rfl

private theorem inv_union (left right : PRel) :
    (left ∪ right).inv = left.inv ∪ right.inv := rfl

theorem orient_den {facing : Facing} (M : Interp) (answers : List Report) :
    Answer.pairs M (orient facing answers) =
      if facing.selfConverse then Answer.pairs M answers ∪ (Answer.pairs M answers).inv
      else CanonicalDemand.observe facing (Answer.pairs M answers) := by
  cases hs : facing.selfConverse
  · cases hf : facing.flipped <;>
      simp [orient, CanonicalDemand.observe, hs, hf, pairs_swapped]
  · simp [orient, hs, pairs_append, pairs_swapped]

theorem orient_converse (M : Interp) (q : Rel) (answers : List Report) :
    Answer.pairs M (orient (choose (.conv q)) answers) =
      (Answer.pairs M (orient (choose q) answers)).inv := by
  simp only [orient_den, CanonicalDemand.choose_same_selfConverse]
  cases hs : (choose q).selfConverse
  · cases hf : (choose q).flipped <;>
      simp [hs, hf, CanonicalDemand.observe, CanonicalDemand.choose_swap_view, inv_twice]
  · simp [inv_union, inv_twice, Set.union_comm]

theorem exact_oriented_report (P : Program) (q : Rel) (answers : List Report)
    (canonical : Answer.pairs P.sorts.interp answers = P.pairs (choose q).goal) :
    Answer.pairs P.sorts.interp (orient (choose q) answers) = P.pairs q := by
  rw [orient_den, canonical]
  cases hs : (choose q).selfConverse
  · simpa only [hs, Bool.false_eq_true, ite_false] using CanonicalDemand.choose_exact P q
  · have self := CanonicalDemand.choose_self_converse P q hs
    rw [ite_eq_left rfl, self, Set.union_self]
    cases hf : (choose q).flipped
    · simpa [CanonicalDemand.observe, hf] using CanonicalDemand.choose_exact P q
    · simpa [CanonicalDemand.observe, hf, self] using CanonicalDemand.choose_exact P q

def shownAnswers : Shown Report → List Report
  | .answers answers | .final answers => answers

def shownFinal : Shown Report → Bool
  | .answers _ => false
  | .final _ => true

def publicTrace (R A : Runtime) (guide : Guide) (P : Program) (q : Rel) (fuel : Nat) :
    List (Shown (CompetingSchedule.Published R.Ans A.Ans)) :=
  (trace R A guide P q fuel).map fun event => orientEvent (choose q) event.publish

def MirrorAt (M : Interp) (forward backward : Shown Report) : Prop :=
  shownFinal forward = shownFinal backward ∧
    (shownAnswers forward).length = (shownAnswers backward).length ∧
    Answer.pairs M (shownAnswers backward) = (Answer.pairs M (shownAnswers forward)).inv

theorem publicTrace_mirror (R A : Runtime) (guide : Guide) (P : Program) (q : Rel) (fuel : Nat) :
    List.Forall₂ (MirrorAt P.sorts.interp)
      (publicTrace R A guide P q fuel) (publicTrace R A guide P (.conv q) fuel) := by
  simp only [publicTrace, trace_eq]
  generalize trace R A guide P q fuel = events
  induction events with
  | nil => exact .nil
  | cons event _ ih =>
    refine .cons ?_ ih
    change MirrorAt P.sorts.interp (orientEvent (choose q) event.publish)
      (orientEvent (choose (.conv q)) event.publish)
    generalize event.publish = shown
    cases shown with
    | answers answers | final answers =>
      exact ⟨rfl, (orient_preserves_count q answers).symm, orient_converse P.sorts.interp q answers⟩

end RwLog.Optimized.MirroredSchedule
