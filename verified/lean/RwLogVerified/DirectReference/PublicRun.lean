import RwLogVerified.DirectReference.AdvancePrefix

/-! Protected cursor observations across actual public calls. -/

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result rwlog_certificate

/-- The credit count sums the reference slots of actual Rust advances.
Graph slots can affect the next reservation. -/
inductive PublicRun : gate.Query → Nat → gate.Query → Prop where
  | stop (query : gate.Query) : PublicRun query 0 query
  | more {before middle after : gate.Query} {work : Usize} {available : Bool}
      {out : gate.Advance} {credits : Nat}
      (executed : before.advance work available = .ok (out, middle))
      (suffix : PublicRun middle credits after) :
      PublicRun before (out.spent.val - out.graph_slots.val + credits) after

private theorem PublicRun.stays {before after : gate.Query} {credits : Nat}
    (actual : PublicRun before credits after) (idle : before.status ≠ .Pending ∨ credits = 0) :
    after.reference = before.reference ∧ after.status = before.status ∧
    after.published.val = before.published.val ∧ credits = 0 := by
  induction actual with
  | stop _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | more executed _ ih =>
    obtain ⟨ref, status, rows, used⟩ := advance_stays_reference executed (idle.imp_right (by omega))
    obtain ⟨refTail, statusTail, rowsTail, tail⟩ := ih (idle.imp (by simp [status]) (by omega))
    exact ⟨refTail.trans ref, statusTail.trans status, rowsTail.trans rows, by omega⟩

/-- Each native call extends the same physical reference prefix. A complete
plan bounds the charged work of any sequence, including calls made after
the returned status becomes terminal. -/
theorem PublicRun.compare {before after : gate.Query} {credits : Nat}
    (actual : PublicRun before credits after) (pending : before.status = .Pending)
    {steps : Nat} {rows : List Usize} {status : gate.Status} {target : machine.Reference}
    (planned : ReferenceRun before.reference steps rows status target)
    (enough : credits ≤ steps ∨ status = .Complete) :
    ∃ seen, ReferenceRun before.reference credits seen after.status after.reference ∧
      after.published.val = before.published.val ++ seen ∧
      ((credits = steps ∧ seen = rows ∧ after.status = status ∧ after.reference = target) ∨
       (credits < steps ∧ after.status = .Pending ∧ ∃ remaining,
        ReferenceRun after.reference (steps - credits) remaining status target ∧ rows = seen ++ remaining)) := by
  induction actual generalizing steps rows status target with
  | stop start =>
    have idle : ReferenceRun start.reference 0 [] start.status start.reference := by rw [pending]; exact .pause _
    exact ⟨[], idle, by simp, idle.compare planned (Nat.zero_le _)⟩
  | @more before middle after work available out credits executed suffix ih =>
    have firstFits : out.spent.val - out.graph_slots.val ≤ steps := by
      rcases enough with bounded | rfl
      · omega
      · exact advance_credits_le_complete executed pending planned
    obtain ⟨seen, prefixRun, _, published, exactEnd | strictPrefix⟩ :=
      advance_matches_reference_prefix executed pending planned firstFits
    · obtain ⟨used, emitted, finish, restState⟩ := exactEnd
      have idle : middle.status ≠ .Pending ∨ credits = 0 := by
        rcases enough with bounded | complete
        · exact .inr (by omega)
        · exact .inl (by simp [finish, complete])
      obtain ⟨ref, statusAt, rowsAt, tail⟩ := suffix.stays idle
      exact ⟨seen, by simpa only [tail, Nat.add_zero, ref, statusAt] using prefixRun,
        rowsAt.trans published, .inl ⟨by omega, emitted, statusAt.trans finish, ref.trans restState⟩⟩
    · obtain ⟨used, stillPending, remaining, residual, ordered⟩ := strictPrefix
      have allowed : credits ≤ steps - (out.spent.val - out.graph_slots.val) ∨ status = .Complete :=
        enough.imp_left (by omega)
      obtain ⟨later, afterRun, appended, observation⟩ := ih stillPending residual allowed
      rw [stillPending] at prefixRun
      refine ⟨seen ++ later, prefixRun.append_pending afterRun,
        appended.trans (by rw [published, List.append_assoc]), ?_⟩
      rcases observation with reached | strict
      · obtain ⟨count, allRows, terminal, finalState⟩ := reached
        exact .inl ⟨by omega, by rw [ordered, allRows], terminal, finalState⟩
      · obtain ⟨less, pendingAgain, rest, restRun, exactRows⟩ := strict
        have arithmetic : steps - (out.spent.val - out.graph_slots.val + credits) =
            steps - (out.spent.val - out.graph_slots.val) - credits := by omega
        exact .inr ⟨by omega, pendingAgain, rest, arithmetic.symm ▸ restRun,
          by rw [ordered, exactRows, List.append_assoc]⟩

/-- Two successful call sequences from the same public query see the same
ordered answers for common reference credits, across budget boundaries. -/
theorem PublicRun.compare_observations {before earlier later : gate.Query} {short long : Nat}
    (first : PublicRun before short earlier) (second : PublicRun before long later)
    (pending : before.status = .Pending) {steps : Nat} {rows : List Usize} {status : gate.Status}
    {target : machine.Reference} (planned : ReferenceRun before.reference steps rows status target)
    (enough : long ≤ steps ∨ status = .Complete) (within : short ≤ long) :
    earlier.published.val <+: later.published.val ∧
      ((short = long ∧ earlier.status = later.status ∧ earlier.reference = later.reference) ∨
       (short < long ∧ earlier.status = .Pending ∧ ∃ rows,
        ReferenceRun earlier.reference (long - short) rows later.status later.reference ∧
          later.published.val = earlier.published.val ++ rows)) := by
  obtain ⟨a, aRun, aRows, _⟩ := first.compare pending planned (enough.imp_left (within.trans ·))
  obtain ⟨b, bRun, bRows, _⟩ := second.compare pending planned enough
  rcases aRun.compare bRun within with identical | prefixRun
  · obtain ⟨same, matched, statusAt, stateAt⟩ := identical
    exact ⟨⟨[], by rw [aRows, bRows, matched, List.append_nil]⟩, .inl ⟨same, statusAt, stateAt⟩⟩
  · obtain ⟨less, paused, suffix, ran, appended⟩ := prefixRun
    have taken : later.published.val = earlier.published.val ++ suffix := by
      rw [bRows, aRows, appended, List.append_assoc]
    exact ⟨⟨suffix, taken.symm⟩, .inr ⟨less, paused, suffix, ran, taken⟩⟩

private theorem advance_one {before : gate.Query} {rows : List Usize}
    {status : gate.Status} {target : machine.Reference}
    (plan : ReferenceRun before.reference 1 rows status target)
    (pending : before.status = .Pending) (room : before.published.val.length + 1 ≤ Usize.max) :
    ∃ out after, before.advance 1#usize false = .ok (out, after) ∧
      after.status = status ∧ after.reference = target ∧
      after.published.val = before.published.val ++ rows ∧ out.spent.val - out.graph_slots.val = 1 := by
  obtain ⟨⟨out, after⟩, ran, _, statusAt, next, appended, spentAt⟩ :=
    result_witness (advance_executes_native_run before 1#usize plan pending (by simp) (by simp) room)
  exact ⟨out, after, ran, statusAt, next, appended, by simpa [(advance_protected_credits ran).1] using spentAt⟩

/-- Any finite native plan is realized by successive unit-credit Rust
advances while the publication buffer has room for its rows and one more
slot. The total number of credits need only fit in Lean's natural numbers. -/
theorem ReferenceRun.realize_public {before : gate.Query} {steps : Nat} {rows : List Usize}
    {status : gate.Status} {target : machine.Reference}
    (plan : ReferenceRun before.reference steps rows status target)
    (pending : before.status = .Pending) (room : before.published.val.length + rows.length + 1 ≤ Usize.max) :
    ∃ after, PublicRun before steps after ∧ after.reference = target ∧
      after.status = status ∧ after.published.val = before.published.val ++ rows := by
  generalize atStart : before.reference = start at plan
  induction plan generalizing before with
  | pause =>
    exact ⟨before, .stop _, atStart, pending, by simp⟩
  | complete ran =>
    rw [← atStart] at ran
    obtain ⟨out, after, call, statusAt, next, emitted, used⟩ :=
      advance_one (.complete ran) pending (by simpa using room)
    exact ⟨after, by simpa only [used, Nat.add_zero] using PublicRun.more call (.stop _),
      next, statusAt, emitted⟩
  | @pending initial middle final n rows status ran _ ih =>
    rw [← atStart] at ran
    obtain ⟨out, afterFirst, call, pendingFirst, next, emitted, used⟩ :=
      advance_one (.pending ran (.pause _)) pending (by omega)
    obtain ⟨after, tail, target, returned, published⟩ :=
      ih pendingFirst (by simpa only [emitted, List.append_nil] using room) next
    refine ⟨after, ?_, target, returned, published.trans (by rw [emitted, List.append_nil])⟩
    simpa only [used, Nat.add_comm 1 n] using PublicRun.more call tail
  | @emit initial middle final n row rows status ran _ ih =>
    rw [← atStart] at ran
    obtain ⟨out, afterFirst, call, pendingFirst, next, emitted, used⟩ :=
      advance_one (.emit ran (.pause _)) pending (by simp at room; omega)
    have length : afterFirst.published.val.length = before.published.val.length + 1 := by simp [emitted]
    obtain ⟨after, tail, target, returned, published⟩ := ih pendingFirst (by simp at room; omega) next
    refine ⟨after, ?_, target, returned, published.trans (by rw [emitted, List.append_assoc]; rfl)⟩
    simpa only [used, Nat.add_comm 1 n] using PublicRun.more call tail

end RwLogVerified.Gate
