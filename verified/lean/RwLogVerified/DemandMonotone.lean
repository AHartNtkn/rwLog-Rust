import RwLogVerified.DemandLog

/-! Facts retained by the demand log. A listener can only be appended
before its answer becomes known, so retiring a wake cursor is permanent. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

def subscribed (input : machine.Input) (s : Tables) (k : Key) :=
  ∃ slot, s.slots.val[address input k]? = some slot ∧ slot.asked = true

variable {input : machine.Input} {s t : Tables} {k : Key} {i : Nat} {r : Resume} {j : Job}

theorem Tick.posted (tick : Tick input s t) (h : posted s j) : posted t j := by
  unfold Closure.posted at h ⊢
  cases tick with
  | idle => exact h
  | grow _ _ _ _ jobs _ _ => rwa [jobs]
  | work _ _ _ _ _ u _ =>
    rw [u.jobs]
    exact List.mem_append_left _ h

theorem Tick.known (tick : Tick input s t) (h : known input s k) : known input t k := by
  obtain ⟨x, y, read⟩ := h
  refine ⟨x, y, ?_⟩
  change s.store.bits.val[address input k]? = some true at read
  change t.store.bits.val[address input k]? = some true
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  cases tick with
  | idle => exact read
  | grow _ _ bits _ _ _ _ => rwa [bits, List.getElem?_append_left lt]
  | @work _ job _ _ _ _ _ _ _ _ u _ =>
    rw [u.bits]
    by_cases same : index input job = address input k
    · have found := u.knownAt
      rw [same] at found
      cases Option.some.inj (found.symm.trans read)
      rw [same, List.getElem?_set_self lt]
      rfl
    · rwa [List.getElem?_set_ne same]

private theorem retained (tick : Tick input s t) {a : Nat} {old : Slot}
    (read : s.slots.val[a]? = some old) :
    ∃ next, t.slots.val[a]? = some next ∧ (old.asked = true → next.asked = true) ∧
      old.listeners.val <+: next.listeners.val := by
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  cases tick with
  | idle => exact ⟨old, read, id, ⟨[], List.append_nil _⟩⟩
  | grow _ _ _ slots _ _ _ =>
    exact ⟨old, by rwa [slots, List.getElem?_append_left lt], id, ⟨[], List.append_nil _⟩⟩
  | @work _ job _ _ _ _ _ _ _ _ u _ =>
    obtain ⟨next, asked, listeners, slots⟩ := u.write
    rw [slots]
    by_cases same : index input job = a
    · have found := u.slotAt
      rw [same] at found
      cases Option.some.inj (found.symm.trans read)
      exact ⟨next, by rw [same, List.getElem?_set_self lt], fun h => by simp [asked, h],
        by rw [listeners]; exact List.prefix_append _ _⟩
    · exact ⟨old, by rwa [List.getElem?_set_ne same], id, ⟨[], List.append_nil _⟩⟩

theorem Tick.subscribed (tick : Tick input s t) (h : subscribed input s k) :
    subscribed input t k := by
  obtain ⟨_, read, asked⟩ := h
  obtain ⟨slot, found, keep, _⟩ := retained tick read
  exact ⟨slot, found, keep asked⟩

theorem Tick.waiting (tick : Tick input s t) (h : waiting input s k i r) :
    waiting input t k i r := by
  obtain ⟨_, read, listener⟩ := h
  obtain ⟨slot, found, _, more, eq⟩ := retained tick read
  refine ⟨slot, found, ?_⟩
  rwa [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp listener).choose]

private theorem no_listener {slot : Slot} {e : Effect} (event : Event input slot true j e) :
    e.listen = none := by
  cases event with
  | expand =>
    unfold expansion
    dsimp only
    split_ifs <;> rfl
  | _ => rfl

theorem Tick.waiting_iff (tick : Tick input s t) (hit : Closure.known input s k) :
    Closure.waiting input t k i r ↔ Closure.waiting input s k i r := by
  refine ⟨?_, tick.waiting⟩
  rintro ⟨slot, read, listener⟩
  cases tick with
  | idle => exact ⟨slot, read, listener⟩
  | grow _ _ _ slots _ _ _ =>
    rw [slots] at read
    by_cases inside : address input k < s.slots.val.length
    · rw [List.getElem?_append_left inside] at read
      exact ⟨slot, read, listener⟩
    have last : address input k = s.slots.val.length := by
      have bound := (List.getElem?_eq_some_iff.mp read).choose
      simp only [List.length_append, List.length_singleton] at bound
      omega
    rw [last, List.getElem?_append_right le_rfl, Nat.sub_self] at read
    cases Option.some.inj read
    simp [blank, alloc.vec.Vec.new] at listener
  | @work _ job old _ _ _ _ _ _ _ u event =>
    obtain ⟨next, _, listeners, slots⟩ := u.write
    rw [slots] at read
    by_cases same : index input job = address input k
    · have found := u.slotAt
      have was := u.knownAt
      rw [same] at was found
      cases Option.some.inj (was.symm.trans hit.2.2)
      rw [no_listener event, Option.toList_none, List.append_nil] at listeners
      rw [same, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose] at read
      cases Option.some.inj read
      exact ⟨old, found, by rwa [← listeners]⟩
    · rw [List.getElem?_set_ne same] at read
      exact ⟨slot, read, listener⟩

theorem Tick.outcome (tick : Tick input s t) (h : Outcome input s j) : Outcome input t j := by
  cases j with
  | Roots x y =>
    refine ⟨tick.posted h.1, fun more => ?_⟩
    obtain ⟨a, b, ha, hb, pos, old⟩ := h.2 more
    exact ⟨a, b, ha, hb, pos, tick.posted old⟩
  | Expand k m =>
    obtain ⟨rec, more, hit, read, digit, leafAt, jobs⟩ := h
    exact ⟨rec, more, hit, read, digit, leafAt, fun _ mem => tick.posted (jobs _ mem)⟩
  | Need k c =>
    exact ⟨tick.posted h.1, fun r eq => (h.2 r eq).imp tick.posted
      (fun ⟨i, old⟩ => ⟨i, tick.waiting old⟩)⟩
  | Emit k => exact tick.known h
  | Wake k cursor =>
    refine ⟨tick.known h.1, fun r listener => ?_⟩
    obtain ⟨sent, n, next, wake⟩ := h.2 r ((tick.waiting_iff h.1).mp listener)
    exact ⟨tick.posted sent, n, next, tick.posted wake⟩

end RwLogVerified.Closure
