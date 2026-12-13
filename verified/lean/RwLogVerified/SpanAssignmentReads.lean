import RwLogVerified.SpanGuards

/-! Successful read-only binding lookups follow a unique path for a slot. -/
namespace RwLogVerified.SpanAssignmentReads

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open family_membership (Port)
open SourceCertificate (returnedBind)
open span_match (Binding)
open SpanGuards (metered_loop spend_exact)

private def link (cell : Binding) (remainder : Usize) : Usize :=
  if remainder = 1#usize then cell.odd else cell.even

private inductive Route (cells : Slice Binding) : Usize → Usize → Option Port → Prop where
  | root {index : Usize} {cell : Binding}
      (read : cells.val[index.val]? = some cell) : Route cells 0#usize index cell.value
  | missing {slot index remainder : Usize} {cell : Binding}
      (nonzero : slot ≠ 0#usize) (read : cells.val[index.val]? = some cell)
      (digit : (slot % 2#usize : Result Usize) = .ok remainder) (empty : link cell remainder = 0#usize) :
      Route cells slot index none
  | follow {slot index remainder smaller : Usize} {cell : Binding} {value : Option Port}
      (nonzero : slot ≠ 0#usize) (read : cells.val[index.val]? = some cell)
      (digit : (slot % 2#usize : Result Usize) = .ok remainder) (present : link cell remainder ≠ 0#usize)
      (halve : (slot / 2#usize : Result Usize) = .ok smaller)
      (tail : Route cells smaller (link cell remainder) value) : Route cells slot index value

private theorem Route.unique {cells : Slice Binding} {slot index : Usize} {a b : Option Port}
    (first : Route cells slot index a) (second : Route cells slot index b) : a = b := by
  induction first generalizing b with
  | root read =>
    cases second with
    | root other => exact congrArg Binding.value (Option.some.inj (read.symm.trans other))
    | missing nonzero _ _ _ | follow nonzero _ _ _ _ _ => exact (nonzero rfl).elim
  | missing nonzero read digit empty =>
    cases second with
    | root _ => exact (nonzero rfl).elim
    | missing _ _ _ _ => rfl
    | follow _ found selected present _ _ =>
      obtain rfl := Option.some.inj (read.symm.trans found)
      obtain rfl := Result.ok_injective (digit.symm.trans selected)
      exact (present empty).elim
  | follow nonzero read digit present halve _ ih =>
    cases second with
    | root _ => exact (nonzero rfl).elim
    | missing _ found selected empty =>
      obtain rfl := Option.some.inj (read.symm.trans found)
      obtain rfl := Result.ok_injective (digit.symm.trans selected)
      exact (present empty).elim
    | follow _ found selected _ reduced tail =>
      obtain rfl := Option.some.inj (read.symm.trans found)
      obtain rfl := Result.ok_injective (digit.symm.trans selected)
      obtain rfl := Result.ok_injective (halve.symm.trans reduced)
      exact ih tail

private theorem checked {cells : Slice Binding} {slot fuel left : Usize} {out : Option (Option Port)}
    (ran : span_match.read_binding cells slot fuel = .ok (out, left)) :
    left.val ≤ fuel.val ∧ ∀ result, out = some result → Route cells slot 0#usize result := by
  let meaning (cursor : Usize × Usize × Usize) (answer : Option (Option Port) × Usize) :=
    answer.2.val ≤ cursor.2.1.val ∧
      ∀ result, answer.1 = some result → Route cells cursor.1 cursor.2.2 result
  unfold span_match.read_binding span_match.read_binding_loop at ran
  suffices proof : meaning (slot, fuel, 0#usize) (out, left) from proof
  refine metered_loop (fuel := fun cursor => cursor.2.1.val) (valid := fun _ => True)
    (meaning := meaning) ?_ trivial ran
  rintro ⟨slot, start, index⟩ _ event ran
  simp only [span_match.read_binding_loop.body] at ran
  obtain ⟨⟨paid, balance⟩, charge, working⟩ := returnedBind ran
  have used := spend_exact charge
  cases paid with
  | false =>
    obtain rfl := (Result.ok_injective working).symm
    exact ⟨used.1, by simp⟩
  | true =>
    obtain ⟨fetched, read, working⟩ := returnedBind working
    have stored := Result.ok_injective ((Runtime.Term.slice_get_list cells index).symm.trans read)
    cases fetched with
    | none =>
      obtain rfl := (Result.ok_injective working).symm
      exact ⟨used.1, by simp⟩
    | some cell =>
      change (if slot = 0#usize then _ else _) = Result.ok event at working
      by_cases zero : slot = 0#usize
      · rw [ite_eq_left zero] at working
        obtain rfl := (Result.ok_injective working).symm
        refine ⟨used.1, ?_⟩
        intro value same
        obtain rfl := Option.some.inj same
        exact zero.symm ▸ Route.root stored
      · rw [ite_eq_right zero] at working
        obtain ⟨remainder, digit, working⟩ := returnedBind working
        obtain ⟨next, picked, working⟩ := returnedBind working
        have selected : next = link cell remainder := by
          by_cases odd : remainder = 1#usize
          · rw [ite_eq_left odd] at picked
            rw [link, ite_eq_left odd]
            exact (Result.ok_injective picked).symm
          · rw [ite_eq_right odd] at picked
            rw [link, ite_eq_right odd]
            exact (Result.ok_injective picked).symm
        subst next
        by_cases empty : link cell remainder = 0#usize
        · rw [ite_eq_left empty] at working
          obtain rfl := (Result.ok_injective working).symm
          refine ⟨used.1, ?_⟩
          intro value same
          obtain rfl := Option.some.inj same
          exact .missing zero stored digit empty
        · rw [ite_eq_right empty] at working
          obtain ⟨smaller, halved, done⟩ := returnedBind working
          obtain rfl := (Result.ok_injective done).symm
          refine ⟨used.2 rfl, trivial, ?_⟩
          intro answer later
          exact ⟨later.1.trans used.1, fun value same =>
            .follow zero stored digit empty halved (later.2 value same)⟩

theorem read_binding_fuel {cells : Slice Binding} {slot fuel left : Usize} {out : Option (Option Port)}
    (ran : span_match.read_binding cells slot fuel = .ok (out, left)) : left.val ≤ fuel.val :=
  (checked ran).1

/-- Successful reads of the same slot agree even with different fuel budgets. -/
theorem read_binding_agrees {cells : Slice Binding} {slot fuelA fuelB leftA leftB : Usize}
    {a b : Option Port}
    (first : span_match.read_binding cells slot fuelA = .ok (some a, leftA))
    (second : span_match.read_binding cells slot fuelB = .ok (some b, leftB)) : a = b :=
  ((checked first).2 a rfl).unique ((checked second).2 b rfl)

end RwLogVerified.SpanAssignmentReads
