import RwLogVerified.DemandMonotone

/-! Every retired job leaves a persistent consequence in the agenda or a
subscription on its producer. At quiescence no obligation can be missing. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

structure History (input : machine.Input) (s : Tables) : Prop where
  first : posted s (.Roots 0#usize 0#usize)
  requestedAt : ∀ k, inside input k → subscribed input s k → posted s (.Expand k 0#usize)
  wakeAt : ∀ k, inside input k → known input s k → posted s (.Wake k 0#usize)
  retired : ∀ i : Nat, i < s.next.val → ∀ j, s.jobs.val[i]? = some j →
    inside input (focus input j) ∧ Outcome input s j

variable {input : machine.Input} {s t : Tables} {j : Job} {slot : Slot} {hit : Bool} {e : Effect}

theorem init_history (fresh : Fresh s) : History input s := by
  refine ⟨by simp [posted, fresh.jobs], ?_, ?_, ?_⟩
  · simp [subscribed, fresh.slots]
  · simp [known, present, fresh.bits]
  · simp [fresh.pos]

private theorem enqueue (write : Applied s t (index input j) slot hit e)
    {a : Job} (mem : a ∈ added e) : posted t a := by
  unfold posted
  rw [write.jobs]
  exact List.mem_append_right _ mem

private theorem updated (write : Applied s t (index input j) slot hit e) :
    ∃ after, t.slots.val[index input j]? = some after ∧
      after.asked = (slot.asked || e.ask) ∧
      after.listeners.val = slot.listeners.val ++ e.listen.toList := by
  obtain ⟨after, ask, wait, set⟩ := write.write
  refine ⟨after, ?_, ask, wait⟩
  simp [set, (List.getElem?_eq_some_iff.mp write.slotAt).choose]

private theorem bit (write : Applied s t (index input j) slot hit e) :
    t.store.bits.val[index input j]? = some (hit || e.emit) := by
  simp [write.bits, (List.getElem?_eq_some_iff.mp write.knownAt).choose]

set_option maxHeartbeats 550000 in
private theorem retired (old : History input s)
    (valid : inside input (focus input j))
    (write : Applied s t (index input j) slot hit e)
    (action : Event input slot hit j e)
    (wake : ∀ k i, j = .Wake k i → hit = true) :
    Outcome input t j := by
  cases action with
  | @roots x y more next =>
    refine ⟨enqueue write (by simp [added,spawn]), ?_⟩
    intro lt
    cases more with
    | none =>
      obtain ⟨ex,ey⟩ := next
      have eq := congrArg (· * width input) ex
      rw [Nat.add_mul, Nat.one_mul] at eq
      omega
    | some a =>
      cases a <;> try contradiction
      exact ⟨_, _, next.1, next.2.1, next.2.2, enqueue write (by simp [added, spawn])⟩
  | expand read digit leafAt => exact ⟨_, _, _, read, digit, leafAt, fun _ h => enqueue write h⟩
  | need k c =>
    constructor
    · cases asked : slot.asked with
      | false => exact enqueue write (by simp [added, asked])
      | true =>
        have prev := old.requestedAt k valid ⟨slot,write.slotAt,asked⟩
        unfold posted at *
        rw [write.jobs]
        exact List.mem_append_left _ prev
    · rintro r rfl
      cases hit with
      | true => exact .inl (enqueue write (by simp [added]))
      | false =>
        obtain ⟨after, atSlot, _, listeners⟩ := updated write
        exact .inr ⟨slot.listeners.val.length, after, atSlot, by simp [listeners]⟩
  | emit k =>
    exact ⟨valid.2.1, valid.2.2, by
      have h := bit write
      cases hit <;> simpa [index, focus, address, spawn] using h⟩
  | @wake k i n r found succ =>
    obtain rfl := wake k i rfl
    have yes := bit write
    simp only [Bool.true_or] at yes
    refine ⟨⟨valid.2.1, valid.2.2, yes⟩, ?_⟩
    rintro other ⟨after, now, read⟩
    obtain ⟨u, atSlot, _, listeners⟩ := updated write
    cases Option.some.inj (now.symm.trans atSlot)
    simp only [listeners, spawn, Option.toList_none, List.append_nil, found] at read
    cases Option.some.inj read
    exact ⟨enqueue write (by simp [added,spawn]), n, succ, enqueue write (by simp [added,spawn])⟩
  | @endWake k i missing =>
    obtain rfl := wake k i rfl
    have yes := bit write
    simp only [Bool.true_or] at yes
    refine ⟨⟨valid.2.1, valid.2.2, yes⟩, ?_⟩
    rintro other ⟨after, now, read⟩
    obtain ⟨u, atSlot, _, listeners⟩ := updated write
    cases Option.some.inj (now.symm.trans atSlot)
    simp [listeners, spawn, missing] at read


private theorem starts (action : Event input slot hit j e) (asked : slot.asked = false)
    (now : e.ask = true) : Job.Expand (focus input j) 0#usize ∈ added e := by
  cases action with
  | need => simp [added, focus, asked]
  | emit => cases hit <;> simp [spawn] at now
  | @expand k m more r =>
    rcases k with ⟨_,_,_⟩
    rcases r with ⟨_,_,_,_,_⟩
    simp only [expansion] at now
    split_ifs at now <;> cases now
  | _ => cases now

private theorem wakes (action : Event input slot false j e)
    (now : e.emit = true) : Job.Wake (focus input j) 0#usize ∈ added e := by
  cases action with
  | emit => simp [added,focus]
  | @expand k m more r =>
    rcases k with ⟨_,_,_⟩
    rcases r with ⟨_,_,_,_,_⟩
    simp only [expansion] at now
    split_ifs at now <;> cases now
  | _ => cases now

private theorem flags (old : History input s) (tick : Tick input s t)
    (valid : inside input (focus input j)) (write : Applied s t (index input j) slot hit e)
    (action : Event input slot hit j e) (k : Key) (hk : inside input k) :
    (subscribed input t k → posted t (.Expand k 0#usize)) ∧
    (known input t k → posted t (.Wake k 0#usize)) := by
  by_cases same : address input k = index input j
  · have eq := address_inj hk valid same
    subst k
    constructor
    · rintro ⟨after, now, ask⟩
      obtain ⟨u, atSlot, changed, _⟩ := updated write
      cases Option.some.inj (now.symm.trans atSlot)
      rw [changed, Bool.or_eq_true] at ask
      cases prev : slot.asked with
      | true => exact tick.posted (old.requestedAt _ valid ⟨_, write.slotAt, prev⟩)
      | false => exact enqueue write (starts action prev (ask.resolve_left (by simp [prev])))
    · rintro ⟨_, _, seen⟩
      have yes := Option.some.inj ((bit write).symm.trans seen)
      cases hit with
      | true => exact tick.posted (old.wakeAt _ valid ⟨valid.2.1, valid.2.2, write.knownAt⟩)
      | false => exact enqueue write (wakes action (by simpa using yes))
  · have diff := Ne.symm same
    constructor
    · rintro ⟨after, now, ask⟩
      obtain ⟨_, _, _, saved⟩ := write.write
      rw [saved, List.getElem?_set_ne diff] at now
      exact tick.posted (old.requestedAt k hk ⟨_, now, ask⟩)
    · rintro ⟨a, b, seen⟩
      change t.store.bits.val[address input k]? = some true at seen
      rw [write.bits, List.getElem?_set_ne diff] at seen
      exact tick.posted (old.wakeAt k hk ⟨a, b, seen⟩)

theorem tick_history (old : History input s) (tick : Tick input s t)
    (woken : ∀ k i, Job.Wake k i ∈ pending s →
      s.store.bits.val[address input k]? = some true) : History input t := by
  have first := tick.posted old.first
  have prior {a} (h : Outcome input s a) := tick.outcome h
  cases tick with
  | idle => exact old
  | grow _ _ bits slots jobs pos _ =>
    refine ⟨first, ?_, ?_, ?_⟩
    · rintro k hk ⟨slot, atSlot, ask⟩
      rw [slots] at atSlot
      have prev : s.slots.val[address input k]? = some slot := by
        by_cases h : address input k < s.slots.val.length
        · rwa [List.getElem?_append_left h] at atSlot
        rw [List.getElem?_append_right (by omega)] at atSlot
        have eq : slot = blank := List.mem_singleton.mp (List.mem_of_getElem? atSlot)
        simp [eq, blank] at ask
      rw [posted, jobs]
      exact old.requestedAt _ hk ⟨_, prev, ask⟩
    · rintro k hk ⟨a,b,seen⟩
      rw [bits] at seen
      have prev : s.store.bits.val[address input k]? = some true := by
        change (s.store.bits.val ++ [false])[address input k]? = some true at seen
        by_cases h : address input k < s.store.bits.val.length
        · rwa [List.getElem?_append_left h] at seen
        rw [List.getElem?_append_right (by omega)] at seen
        have bad := List.mem_of_getElem? seen
        simp at bad
      rw [posted, jobs]
      exact old.wakeAt _ hk ⟨a,b,prev⟩
    · intro i lt j read
      rw [pos] at lt
      rw [jobs] at read
      obtain ⟨v,h⟩ := old.retired i lt j read
      exact ⟨v,prior h⟩
  | @work t j slot hit e active full read valid digit write action =>
    have tr := Tick.work active full read valid digit write action
    have both := flags old tr valid write action
    refine ⟨first, fun k hk => (both k hk).1, fun k hk => (both k hk).2, ?_⟩
    intro i lt job found
    rw [write.count] at lt
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    rw [write.jobs, List.getElem?_append_left (by omega)] at found
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | now
    · obtain ⟨v,h⟩ := old.retired i before job found
      exact ⟨v,prior h⟩
    subst i
    cases Option.some.inj (read.symm.trans found)
    refine ⟨valid, retired old valid write action ?_⟩
    rintro k m rfl
    have postedNow : Job.Wake k m ∈ pending s := by
      rw [(write.pending_eq read).1]
      exact List.mem_cons_self ..
    exact Option.some.inj (write.knownAt.symm.trans (woken k m postedNow))

theorem History.exhausted (old : History input s) (done : s.next.val = s.jobs.val.length) :
    Exhausted input s := by
  have read {j} (h : posted s j) : inside input (focus input j) ∧ Outcome input s j := by
    obtain ⟨i, atJob⟩ := List.mem_iff_getElem?.mp h
    exact old.retired i (by rw [done]; exact (List.getElem?_eq_some_iff.mp atJob).choose) j atJob
  exact ⟨old.first, fun _ h => (read h).2, fun k yes v => old.wakeAt k v yes, fun _ h => (read h).1⟩

end RwLogVerified.Closure
