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

def OfferAt {T : Type} (before after : List (queue.Ticketed T)) (first allocated : U64)
    (event : queue.Offer T) (next : U64) : Prop :=
  after = before.tail ∧
  match event with
  | .Idle => before = [] ∧ next = first
  | .Invalid => next = first ∧ ∃ ticket, before.head? = some ticket ∧
      (first.val ≠ ticket.ticket.val ∨ allocated.val ≤ ticket.ticket.val)
  | .Ready work => ∃ ticket, before.head? = some ticket ∧ ticket.work = work ∧
      first = ticket.ticket ∧ ticket.ticket.val < allocated.val ∧ next.val = first.val + 1

/-- The live offer updates the service frontier only when it returns a
checked entry. -/
theorem offer_spec {Storage T : Type} (native : queue.Fifo Storage (queue.Ticketed T))
    (view : Storage → List (queue.Ticketed T)) (laws : FifoAt native view)
    (storage : Storage) (first allocated : U64) :
    queue.offer native storage first allocated ⦃ (event, updated, next) =>
      OfferAt (view storage) (view updated) first allocated event next ⦄ := by
  unfold queue.offer
  step with laws.take storage as ⟨result, updated, head, rest⟩
  cases result with
  | none =>
    exact (WP.spec_ok _).mpr ⟨rest, List.head?_eq_none_iff.mp head.symm, rfl⟩
  | some item =>
    step with RwLogVerified.RuntimeAgenda.dispatch_ticket_spec first allocated item.ticket as ⟨next, ticket⟩
    cases next with
    | none =>
      exact (WP.spec_ok _).mpr ⟨rest, rfl, item, head.symm, ticket⟩
    | some advance =>
      exact (WP.spec_ok _).mpr ⟨rest, item, head.symm, rfl, UScalar.val_eq_imp _ _ ticket.1, ticket.2.1, ticket.2.2⟩

/-- Tickets retained by the queue form the half-open interval between
the service and allocation frontiers. -/
inductive Contiguous {T : Type} : Nat → Nat → List (queue.Ticketed T) → Prop where
  | empty (n : Nat) : Contiguous n n []
  | cons {first last : Nat} {head : queue.Ticketed T} {tail : List (queue.Ticketed T)} :
    head.ticket.val = first → Contiguous (first + 1) last tail → Contiguous first last (head :: tail)

theorem Contiguous.ordered {T : Type} {first last : Nat} {entries : List (queue.Ticketed T)}
    (aligned : Contiguous first last entries) : first ≤ last := by
  induction aligned with
  | empty => omega
  | cons _ _ ih => omega

theorem Contiguous.append {T : Type} {first last : Nat} {entries : List (queue.Ticketed T)}
    (aligned : Contiguous first last entries) (head : queue.Ticketed T) (current : head.ticket.val = last) :
    Contiguous first (last + 1) (entries ++ [head]) := by
  induction aligned with
  | empty n => exact .cons current (.empty (n + 1))
  | cons exactHead _ ih => exact .cons exactHead (ih current)

theorem Contiguous.concat {T : Type} {first middle last : Nat}
    {entries suffix : List (queue.Ticketed T)}
    (aligned : Contiguous first middle entries) (appended : Contiguous middle last suffix) :
    Contiguous first last (entries ++ suffix) := by
  induction aligned with
  | empty => exact appended
  | cons exactHead _ ih => exact .cons exactHead (ih appended)

private theorem Contiguous.head_tail {T : Type} {first last : Nat} {head : queue.Ticketed T}
    {tail : List (queue.Ticketed T)} (aligned : Contiguous first last (head :: tail)) :
    head.ticket.val = first ∧ Contiguous (first + 1) last tail := by
  cases aligned with
  | cons first rest => exact ⟨first, rest⟩

/-- Every queued identifier belongs to the native allocation interval. -/
theorem Contiguous.ticket_range {T : Type} {first last : Nat} {entries : List (queue.Ticketed T)}
    (aligned : Contiguous first last entries) (entry : queue.Ticketed T) (present : entry ∈ entries) :
    first ≤ entry.ticket.val ∧ entry.ticket.val < last := by
  induction aligned with
  | empty => simp at present
  | cons exactHead rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · have limit := rest.ordered
      omega
    · obtain ⟨lower, upper⟩ := ih later
      exact ⟨by omega, upper⟩

theorem Contiguous.head_not_mem_tail {T : Type} {first last : Nat} {head : queue.Ticketed T}
    {tail : List (queue.Ticketed T)} (aligned : Contiguous first last (head :: tail)) : head ∉ tail := by
  intro present
  obtain ⟨exactHead, rest⟩ := aligned.head_tail
  have range := rest.ticket_range head present
  omega

/-- Scheduling preserves ticket alignment. Capacity failure changes no
queued work. -/
theorem schedule_aligned {Storage T : Type} (native : queue.Fifo Storage (queue.Ticketed T))
    (view : Storage → List (queue.Ticketed T)) (laws : FifoAt native view)
    (storage : Storage) (first allocated : U64) (work : T)
    (aligned : Contiguous first.val allocated.val (view storage)) :
    queue.schedule native storage allocated work ⦃ (next, updated) =>
      Contiguous first.val (next.getD allocated).val (view updated) ⦄ := by
  apply WP.spec_mono (schedule_spec native view laws storage allocated work)
  rintro ⟨next, updated⟩ receipt
  change Contiguous first.val (next.getD allocated).val (view updated)
  cases next with
  | none => simpa only [Option.getD_none, receipt.2] using aligned
  | some after =>
    simp only [Option.getD_some, receipt.1, receipt.2]
    exact aligned.append ⟨allocated, work⟩ rfl

/-- A healthy live queue yields its actual head and retains the aligned
tail. Invalid offers are unreachable from aligned tickets. -/
theorem offer_aligned {Storage T : Type} (native : queue.Fifo Storage (queue.Ticketed T))
    (view : Storage → List (queue.Ticketed T)) (laws : FifoAt native view)
    (storage : Storage) (first allocated : U64)
    (aligned : Contiguous first.val allocated.val (view storage)) :
    queue.offer native storage first allocated ⦃ (event, updated, next) =>
      Contiguous next.val allocated.val (view updated) ∧
      match event with
      | .Idle => view storage = [] ∧ view updated = [] ∧ next = first
      | .Invalid => False
      | .Ready work => ∃ head, (view storage).head? = some head ∧ head.work = work ∧
          view updated = (view storage).tail ⦄ := by
  apply WP.spec_mono (offer_spec native view laws storage first allocated)
  rintro ⟨event, updated, next⟩ ⟨rest, receipt⟩
  cases event with
  | Idle =>
    exact ⟨by simpa [receipt.1, receipt.2, rest] using aligned, receipt.1, by simp [rest, receipt.1], receipt.2⟩
  | Invalid =>
    obtain ⟨_, ticket, existsHead, bad⟩ := receipt
    cases named : view storage with
    | nil => simp [named] at existsHead
    | cons head tail =>
      rw [named] at aligned
      have selected : head = ticket := by simpa [named] using existsHead
      subst ticket
      obtain ⟨ticket, tailAligned⟩ := aligned.head_tail
      have enough := tailAligned.ordered
      exact False.elim (bad.elim (fun mismatch => mismatch ticket.symm) (fun unavailable => by omega))
  | Ready work =>
    obtain ⟨ticket, atHead, same, _, _, advanced⟩ := receipt
    refine ⟨?_, ticket, atHead, same, rest⟩
    cases named : view storage with
    | nil => simp [named] at atHead
    | cons head tail =>
      rw [named] at aligned
      simpa [advanced, rest, named] using aligned.head_tail.2


/-- Every ticket after a queue write was already present or satisfies the
condition for tickets introduced by that write. -/
def NewTickets {Work : Type} (before after : List (queue.Ticketed Work))
    (accepted : queue.Ticketed Work → Prop) : Prop :=
  ∀ ticket ∈ after, ticket ∈ before ∨ accepted ticket

namespace NewTickets

variable {Work : Type} {before middle after : List (queue.Ticketed Work)}
  {accepted permitted : queue.Ticketed Work → Prop}

theorem stable (same : after = before) : NewTickets before after accepted :=
  fun _ present => .inl (same ▸ present)

theorem trans (early : NewTickets before middle accepted) (late : NewTickets middle after accepted) :
    NewTickets before after accepted :=
  fun ticket present => (late ticket present).elim (early ticket) Or.inr

theorem mono (earlier : NewTickets before after accepted) (implies : ∀ ticket, accepted ticket → permitted ticket) :
    NewTickets before after permitted :=
  fun ticket present => (earlier ticket present).imp id (implies ticket)

theorem append {ticket : queue.Ticketed Work} (written : after = before ++ [ticket])
    (allowed : accepted ticket) : NewTickets before after accepted := by
  rw [written]
  intro candidate present
  rcases List.mem_append.mp present with old | fresh
  · exact .inl old
  · exact .inr ((List.mem_singleton.mp fresh).symm ▸ allowed)

end NewTickets

end RwLogVerified.RuntimeQueue
