import RwLogVerified.RuntimeAgenda

/-! The production agenda instantiates the extracted FIFO interface with
`VecDeque`. Its standard library append and front-pop laws are the two
explicit premises. Ticket checks and branching are from the live Rust code. -/

open Aeneas Aeneas.Std Result rwlog_agenda

namespace RwLogVerified.RuntimeQueue

structure FifoAt {Storage T : Type} (native : queue.Fifo Storage T)
    (view : Storage → List T) : Prop where
  append (storage : Storage) (item : T) :
    native.append storage item ⦃ after => view after = view storage ++ [item] ⦄
  take (storage : Storage) :
    native.take_front storage ⦃ out => out.1 = (view storage).head? ∧ view out.2 = (view storage).tail ⦄

/-- Each admitted task receives the old allocation frontier and goes at
the rear once. Exhausted ticket space leaves the queue unchanged. -/
theorem schedule_spec {Storage T : Type} (native : queue.Fifo Storage (queue.Ticketed T))
    (view : Storage → List (queue.Ticketed T)) (laws : FifoAt native view)
    (storage : Storage) (allocated : U64) (work : T) :
    queue.schedule native storage allocated work ⦃ out =>
      match out.1 with
      | none => U64.max < allocated.val + 1 ∧ view out.2 = view storage
      | some after => after.val = allocated.val + 1 ∧
          view out.2 = view storage ++ [⟨allocated, work⟩] ⦄ := by
  unfold queue.schedule
  simp only [lift, Std.bind_ok]
  have checked := U64.checked_add_bv_spec allocated 1#u64
  cases added : allocated.checked_add 1#u64 with
  | none =>
    rw [added] at checked
    exact (WP.spec_ok _).mpr ⟨checked, rfl⟩
  | some after =>
    rw [added] at checked
    step with laws.append storage ⟨allocated, work⟩ as ⟨updated, entries⟩
    exact ⟨checked.2.1, entries⟩

def DispatchAt {T : Type} (before after : List (queue.Ticketed T)) (first allocated : U64)
    (out : queue.Dispatched T) : Prop :=
  after = before.tail ∧
  match out with
  | .Idle => before = []
  | .Invalid => ∃ ticket, before.head? = some ticket ∧
      (first.val ≠ ticket.ticket.val ∨ allocated.val ≤ ticket.ticket.val)
  | .Ready next work => ∃ ticket, before.head? = some ticket ∧ ticket.work = work ∧
      first = ticket.ticket ∧ ticket.ticket.val < allocated.val ∧ next.val = first.val + 1

/-- The scheduler services only a checked front ticket. A contradictory
ticket reports failure rather than handing a wrong task to dispatch. -/
theorem dispatch_spec {Storage T : Type} (native : queue.Fifo Storage (queue.Ticketed T))
    (view : Storage → List (queue.Ticketed T)) (laws : FifoAt native view)
    (storage : Storage) (first allocated : U64) :
    queue.dispatch native storage first allocated ⦃ out =>
      DispatchAt (view storage) (view out.2) first allocated out.1 ⦄ := by
  unfold queue.dispatch
  step with laws.take storage as ⟨result, _updated, head, rest⟩
  rcases result with _ | item
  · rw [WP.spec_ok]
    exact ⟨rest, List.head?_eq_none_iff.mp head.symm⟩
  · step with RwLogVerified.RuntimeAgenda.dispatch_ticket_spec first allocated item.ticket as ⟨next, ticket⟩
    cases next with
    | none =>
      rw [WP.spec_ok]
      exact ⟨rest, item, head.symm, ticket⟩
    | some advance =>
      rw [WP.spec_ok]
      exact ⟨rest, item, head.symm, rfl, UScalar.val_eq_imp _ _ ticket.1, ticket.2.1, ticket.2.2⟩

end RwLogVerified.RuntimeQueue
