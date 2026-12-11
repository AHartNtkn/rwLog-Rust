import RwlogAnswers.Funs
import RwLogAnswers.MatchFinite

/-! Each successful slot ticket allocates exactly one empty register or
hands off the initialized vector. Capacity errors remain separate. -/

namespace RwLogAnswers.JoinSlots

open Aeneas Aeneas.Std Result rwlog_answers
open RwLogVerified.Runtime.Term (slot)
open RwLogAnswers (result_exact)

def StepAt {A : Type} (before after : List (Option A)) (width : Nat) :
    core.result.Result Bool AnswerError → Prop
  | .Ok true => after = before ∧ after.length = width
  | .Ok false => after = before ++ [none] ∧ before.length < width
  | .Err _ => True

def Allocates {A S : Type} (allocator : slots.AllocateSlot S A) : Prop :=
  ∀ slots, allocator.push_empty slots ⦃ outcome after =>
    match outcome with
    | .Ok _ => after.val = slots.val ++ [none]
    | .Err _ => True ⦄

theorem prepare_spec {A S : Type} {allocator : slots.AllocateSlot S A}
    (checked : Allocates allocator) (before : alloc.vec.Vec (Option A)) (width : Usize)
    (inRange : before.val.length ≤ width.val) :
    slots.prepare allocator before width ⦃ ready after => StepAt before.val after.val width.val ready ⦄ := by
  rw [slots.prepare]
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩
  · have available : before.val.length < width.val := by scalar_tac
    step with checked before as ⟨result, after, reserved⟩
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, StepAt]
    | Ok _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry', StepAt]; exact ⟨reserved, available⟩

inductive Padding {A S : Type} (allocator : slots.AllocateSlot S A) (width : Usize) :
    alloc.vec.Vec (Option A) → Nat → alloc.vec.Vec (Option A) → Prop where
  | start (slots : alloc.vec.Vec (Option A)) : Padding allocator width slots 0 slots
  | advance {start before after : alloc.vec.Vec (Option A)} {used : Nat} :
      Padding allocator width start used before →
      slots.prepare allocator before width = .ok (.Ok false, after) →
      Padding allocator width start (used + 1) after

theorem Padding.prepend {A S : Type} {allocator : slots.AllocateSlot S A} {width : Usize}
    {before next after : alloc.vec.Vec (Option A)} {used : Nat}
    (first : slots.prepare allocator before width = .ok (.Ok false, next))
    (rest : Padding allocator width next used after) : Padding allocator width before (used + 1) after := by
  induction rest with
  | start => exact .advance (.start before) first
  | advance _ proceeded ih => exact ih.advance proceeded

structure Prepared {A S : Type} (allocator : slots.AllocateSlot S A)
    (width : Usize) (start : alloc.vec.Vec (Option A)) : Prop where
  terminal : ∃ (used : Nat) (before after : alloc.vec.Vec (Option A)) (result : core.result.Result Bool AnswerError),
    Padding allocator width start used before ∧ slots.prepare allocator before width = .ok (result, after) ∧
    used ≤ width.val - start.val.length ∧
    match result with
    | .Ok true => after.val.length = width.val ∧ ∀ entry ∈ after.val, entry = none
    | .Ok false => False
    | .Err _ => True

theorem prepare_finishes {A S : Type} {allocator : slots.AllocateSlot S A} (checked : Allocates allocator)
    (before : alloc.vec.Vec (Option A)) (width : Usize) (inRange : before.val.length ≤ width.val)
    (empty : ∀ entry ∈ before.val, entry = none) : Prepared allocator width before := by
  obtain ⟨⟨result, after⟩, ran, effect⟩ := result_exact (prepare_spec checked before width inRange)
  cases result with
  | Err e => exact ⟨0, before, after, _, .start before, ran, Nat.zero_le _, trivial⟩
  | Ok ready =>
    cases ready with
    | true =>
      have ⟨kept, size⟩ : after.val = before.val ∧ after.val.length = width.val := effect
      exact ⟨0, before, after, _, .start before, ran, Nat.zero_le _,
        size, fun entry seen => empty entry (kept ▸ seen)⟩
    | false =>
      have ⟨extended, available⟩ : after.val = before.val ++ [none] ∧ before.val.length < width.val := effect
      have length : after.val.length = before.val.length + 1 := by simp [extended]
      have permitted : after.val.length ≤ width.val := by omega
      have clean (entry : Option A) (seen : entry ∈ after.val) : entry = none := by
        rw [extended] at seen
        exact (List.mem_append.mp seen).elim (empty entry) List.mem_singleton.mp
      have finishing := prepare_finishes checked after width permitted clean
      obtain ⟨used, last, final, result, trail, decided, paid, proved⟩ := finishing.terminal
      exact ⟨used + 1, last, final, result, trail.prepend ran, decided, by omega, proved⟩
termination_by width.val - before.val.length
decreasing_by omega

theorem all_empty_slots {environment : List (Option rwlog_term.view.View)}
    (empty : ∀ entry ∈ environment, entry = none) : ∀ v, slot environment v = none := by
  intro v
  unfold slot
  cases got : environment[v]? with
  | none => rfl
  | some entry =>
    have absent := empty entry (List.mem_of_getElem? got)
    exact absent

end RwLogAnswers.JoinSlots
