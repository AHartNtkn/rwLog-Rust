import RwLogVerified.Gate

/-! Splitting and comparing actual reference credits, independently of the
public gate's interleaved graph credits. -/

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result rwlog_certificate

/-- Every strict prefix of a reference run is resumable at the exact
physical cursor and retains its ordered emissions. -/
theorem ReferenceRun.split_pending {before final : machine.Reference}
    {steps cut : Nat} {rows : List Usize} {status : gate.Status}
    (run : ReferenceRun before steps rows status final) (inside : cut < steps) :
    ∃ middle seen later, ReferenceRun before cut seen .Pending middle ∧
      ReferenceRun middle (steps - cut) later status final ∧ rows = seen ++ later := by
  induction run generalizing cut with
  | pause _ => omega
  | complete executed =>
    have : cut = 0 := by omega
    subst cut
    exact ⟨_, [], [], .pause _, .complete executed, rfl⟩
  | @pending start middle final n rows status executed rest ih =>
    cases cut with
    | zero => exact ⟨start, [], rows, .pause _, .pending executed rest, rfl⟩
    | succ k =>
      obtain ⟨paused, seen, later, earlier, remaining, emitted⟩ := ih (cut := k) (by omega)
      exact ⟨paused, seen, later, .pending executed earlier, by simpa using remaining, emitted⟩
  | @emit start middle final n row rows status executed rest ih =>
    cases cut with
    | zero => exact ⟨start, [], row :: rows, .pause _, .emit executed rest, rfl⟩
    | succ k =>
      obtain ⟨paused, seen, later, earlier, remaining, emitted⟩ := ih (cut := k) (by omega)
      exact ⟨paused, row :: seen, later, .emit executed earlier, by simpa using remaining,
        congrArg (List.cons row) emitted⟩

/-- At the last credit the original trace already describes the observation;
every earlier credit has an actual pending prefix and suffix. -/
theorem ReferenceRun.split {before final : machine.Reference}
    {steps cut : Nat} {rows : List Usize} {status : gate.Status}
    (run : ReferenceRun before steps rows status final) (inside : cut ≤ steps) :
    cut = steps ∨
      ∃ middle seen later, ReferenceRun before cut seen .Pending middle ∧
        ReferenceRun middle (steps - cut) later status final ∧ rows = seen ++ later :=
  if h : cut = steps then .inl h else .inr (run.split_pending (by omega))

/-- Reference steps are functional. Equal credit histories from a single
cursor have equal emitted rows, status and final cursor. -/
theorem ReferenceRun.unique {before first second : machine.Reference}
    {steps : Nat} {a b : List Usize} {p q : gate.Status}
    (left : ReferenceRun before steps a p first) (right : ReferenceRun before steps b q second) :
    a = b ∧ p = q ∧ first = second := by
  induction left generalizing b q second with
  | pause _ => cases right; exact ⟨rfl, rfl, rfl⟩
  | complete taken =>
    cases right with
    | complete other =>
      have same := congrArg Prod.snd (Result.ok_injective (taken.symm.trans other))
      exact ⟨rfl, rfl, same⟩
    | pending other _ => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
    | emit other _ => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
  | pending taken _ ih =>
    cases right with
    | complete other => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
    | pending other remaining =>
      have same := congrArg Prod.snd (Result.ok_injective (taken.symm.trans other))
      cases same
      exact ih remaining
    | emit other _ => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
  | emit taken _ ih =>
    cases right with
    | complete other => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
    | pending other _ => cases congrArg Prod.fst (Result.ok_injective (taken.symm.trans other))
    | emit other remaining =>
      obtain ⟨sameRow, rfl⟩ := Prod.mk.inj (Result.ok_injective (taken.symm.trans other))
      obtain ⟨rfl, rfl, rfl⟩ := ih remaining
      exact ⟨by rw [machine.Step.Emit.inj sameRow], rfl, rfl⟩

/-- A shorter actual run is the unique prefix of the longer one. At equal
credits their whole observations agree. -/
theorem ReferenceRun.compare {before middle final : machine.Reference}
    {short long : Nat} {seen rows : List Usize} {p q : gate.Status}
    (earlier : ReferenceRun before short seen p middle)
    (later : ReferenceRun before long rows q final) (within : short ≤ long) :
    (short = long ∧ seen = rows ∧ p = q ∧ middle = final) ∨
    (short < long ∧ p = .Pending ∧ ∃ rest,
      ReferenceRun middle (long - short) rest q final ∧ rows = seen ++ rest) := by
  by_cases same : short = long
  · subst long
    exact .inl ⟨rfl, earlier.unique later⟩
  · have below : short < long := by omega
    obtain ⟨paused, prefixRows, rest, start, finish, appended⟩ := later.split_pending below
    obtain ⟨rfl, pending, rfl⟩ := earlier.unique start
    exact .inr ⟨below, pending, rest, finish, appended⟩

end RwLogVerified.Gate
