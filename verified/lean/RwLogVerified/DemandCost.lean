import RwLogVerified.DemandEvents

/-! Amortized work of the demand queue. Each fresh request can spend its
expansion credit once. A subscription prepays both the resume and its place in
the eventual wake chain. Publishing transfers these credits to the wake cursor. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

private theorem zip_charge {α β : Type} (f : α × β → Nat) {xs : List α} {ys : List β}
    {i : Nat} {x : α} {y : β} (hx : xs[i]? = some x) (hy : ys[i]? = some y) (a : α) (b : β) :
    ((((xs.set i a).zip (ys.set i b)).map f).sum + f (x, y)) =
      ((xs.zip ys).map f).sum + f (a, b) := by
  induction i generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp at hx hy
    subst_vars
    simp only [List.set_cons_zero, List.zip_cons_cons, List.map_cons, List.sum_cons]
    omega
  | succ i ih =>
    cases xs <;> cases ys <;> simp at hx hy
    specialize ih hx hy
    simp only [List.set_cons_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
    omega

private theorem drop_charge {α : Type} (f : α → Nat) {xs : List α} {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    ((xs.drop i).map f).sum = f x + ((xs.drop (i+1)).map f).sum := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

private theorem root_limit {input : machine.Input} (fits : Fits input) :
    2 * (width input * width input) + capacity input * (16 * width input + 1) ≤
      24 * period input := by
  have wide : 1 ≤ width input := Nat.succ_pos _
  have p := Nat.mul_le_mul_right (width input) (Nat.mul_le_mul_right (width input) fits.1)
  simp only [Nat.succ_eq_add_one, zero_add, one_mul] at p
  change width input * width input ≤ capacity input at p
  have h := Nat.mul_le_mul_left (capacity input) wide
  rw [Nat.mul_one] at h
  rw [period, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (capacity input) 16]
  omega

variable {input : machine.Input} {s t : Tables} {slot : Slot} {known : Bool} {e : Effect}
    {j : Job} {a : Nat}

private def listenerCost (r : Resume) := if r.2.isSome then 5 else 2

private def suspended (rs : List Resume) := (rs.map listenerCost).sum

private def credit (w : Nat) (asked yes : Bool) (rs : List Resume) :=
  (if asked then 0 else 16 * w) + (if yes then 0 else 1 + suspended rs)

private def bucket (w : Nat) (p : Slot × Bool) :=
  credit w p.1.asked p.2 p.1.listeners.val

private def reserves (input : machine.Input) (s : Tables) :=
  ((s.slots.val.zip s.store.bits.val).map (bucket (width input))).sum

private def readers (s : Tables) (a : Nat) :=
  match s.slots.val[a]? with
  | some slot => slot.listeners.val
  | none => []

private def weight (input : machine.Input) (s : Tables) : Job → Nat
  | .Roots x y => 2 * max 1 (width input * width input - (x.val * width input + y.val))
  | .Expand _ m => 16 * max 1 (width input - m.val)
  | .Need _ none => 1
  | .Need _ (some r) => 2 + listenerCost r
  | .Emit _ => 1
  | .Wake k i => 1 + suspended ((readers s (address input k)).drop i.val)

private def expense (input : machine.Input) (s : Tables) (q : List Job) :=
  (q.map (weight input s)).sum

private def potential (input : machine.Input) (s : Tables) :=
  s.next.val + expense input s (pending s) + reserves input s

structure Cost (input : machine.Input) (s : Tables) : Prop where
  size : s.store.bits.val.length ≤ capacity input
  slots : s.slots.val.length = s.store.bits.val.length
  cursor : s.next.val ≤ s.jobs.val.length
  closed : s.closed = true ↔ s.next.val = s.jobs.val.length
  sum : (s.slots.val.map (fun slot => slot.listeners.val.length)).sum ≤ s.next.val
  wake : ∀ k i, Job.Wake k i ∈ pending s → s.store.bits.val[address input k]? = some true
  fuel : potential input s ≤ 2 * (width input * width input) +
    s.store.bits.val.length * (16 * width input + 1)

theorem Cost.listeners (cost : Cost input s) :
    ∀ slot ∈ s.slots.val, slot.listeners.val.length ≤ s.next.val := by
  intro slot mem
  have lengths := List.mem_map_of_mem (f := fun slot : Slot => slot.listeners.val.length) mem
  exact le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ lengths) cost.sum

private theorem Cost.total (cost : Cost input s) (fits : Fits input) :
    potential input s ≤ 24 * period input :=
  cost.fuel.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ cost.size) _).trans (root_limit fits))

theorem Cost.next (cost : Cost input s) (fits : Fits input) : s.next.val ≤ 24 * period input := by
  have h := cost.total fits
  unfold potential at h
  omega

theorem Cost.jobs (cost : Cost input s) (fits : Fits input) :
    s.jobs.val.length ≤ 24 * period input := by
  have h := cost.total fits
  have price : ∀ l : List Job, l.length ≤ expense input s l := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons j js ih =>
      have pos : 1 ≤ weight input s j := by
        cases j <;> simp only [weight] <;> (try split) <;> omega
      change _ ≤ weight input s j + expense input s js
      rw [List.length_cons]
      omega
  specialize price (pending s)
  have len : (pending s).length = s.jobs.val.length - s.next.val := List.length_drop
  unfold potential at h
  omega

theorem init_cost (fresh : Fresh s) : Cost input s := by
  have wide : 1 ≤ width input := Nat.succ_pos _
  have square : 1 ≤ width input * width input := Nat.mul_pos wide wide
  constructor <;> simp [fresh.bits, fresh.jobs, fresh.active, fresh.slots, fresh.pos, potential,
    reserves, expense, pending, weight, max_eq_right square]

private def fees (input : machine.Input) (t : Tables) (slot : Slot) (known : Bool) (e : Effect) :=
  1 + expense input t (added e) +
    credit (width input) (slot.asked || e.ask) (known || e.emit)
      (slot.listeners.val ++ e.listen.toList)

private theorem spent_spawn {f g : Option Job} :
    fees input t slot known (spawn f g) =
      1 + expense input t (f.toList ++ g.toList) + bucket (width input) (slot,known) := by
  simp [fees, added, spawn, bucket]

private theorem resume_price (r : Resume) :
    1 + weight input t (Closure.resume r) = listenerCost r := by
  rcases r with ⟨k,_|b⟩ <;> rfl

private theorem expand_price {k : Key} {m : Usize} {more : Option Usize}
    {r : RelationalSource.Record} {leafHit : Bool} (next : Digit (width input) m more) :
    fees input t slot known (expansion input k m more r leafHit) ≤
      weight input s (.Expand k m) + bucket (width input) (slot,known) := by
  rcases r with ⟨op,a,b,first,last⟩
  rcases k with ⟨k,x,y⟩
  unfold expansion
  dsimp only
  split_ifs <;> rw [spent_spawn, weight] <;>
    simp only [expense, demandRule, Option.toList_none, Option.toList_some, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight,
      listenerCost, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
      ite_true] <;> try omega
  all_goals cases more <;> simp [Digit] at next <;> simp [weight] <;> omega

private theorem need_price (k : Key) (c : Option Resume) :
    fees input t slot known ⟨true,false,if known then none else c,
      if slot.asked then none else some (.Expand k 0#usize),
      if known then c.map Closure.resume else none⟩ ≤
      weight input s (.Need k c) + bucket (width input) (slot,known) := by
  have wide : 1 ≤ width input := Nat.succ_pos _
  have pr := fun r => resume_price (input := input) (t := t) r
  cases c with
  | none =>
    cases h : slot.asked <;> cases known <;>
      simp [fees, expense, added, bucket, credit, h, weight, max_eq_right wide, Nat.add_assoc]
  | some r =>
    specialize pr r
    simp [weight, suspended] at pr
    cases h : slot.asked <;> cases known <;>
      simp [fees, expense, added, bucket, credit, h, weight, max_eq_right wide, suspended] <;> omega

private theorem readers_write (u : Applied s t a slot known e) :
    readers t a = slot.listeners.val ++ e.listen.toList := by
  obtain ⟨b, _, eq, write⟩ := u.write
  simp [readers, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp u.slotAt).choose, eq]

private theorem event_price (u : Applied s t (index input j) slot known e)
    (event : Event input slot known j e) :
    fees input t slot known e ≤ weight input s j + bucket (width input) (slot,known) := by
  cases event with
  | @roots x y more next =>
    rw [spent_spawn]
    cases more with
    | none => simp [expense, weight]
    | some n =>
      cases n <;> try exact next.elim
      rename_i a b
      obtain ⟨left, right, inc⟩ := next
      have place := Nat.mul_le_mul_right (width input) left
      rw [Nat.succ_mul] at place
      simp [expense, weight]
      omega
  | expand _ next _ => exact expand_price next
  | need k c => exact need_price k c
  | emit k =>
    cases known
    · have rs := readers_write u
      simp only [index, focus, Bool.false_eq_true, ite_false, Option.toList_none,
        List.append_nil] at rs
      simp [fees, expense, added, weight, rs, bucket, credit]
      omega
    · simp [fees, expense, added, weight, spawn, bucket]
  | @wake k i n r found succ =>
    have rs := readers_write u
    have old : readers s (address input k) = slot.listeners.val := by
      have get := u.slotAt
      simp only [index, focus] at get
      simp [readers, get]
    simp only [index, focus, spawn, Option.toList_none, List.append_nil] at rs
    have paid := drop_charge listenerCost found
    have pr := resume_price (input := input) (t := t) r
    rw [spent_spawn]
    simp only [expense, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [weight, old, rs, succ, suspended] at pr ⊢
    omega
  | endWake => rw [spent_spawn]; simp [expense, weight]

private theorem quiet (event : Event input slot known j e) (hit : known = true) :
    e.listen = none := by
  subst known
  cases event with
  | expand =>
    unfold expansion
    dsimp only
    split_ifs <;> rfl
  | _ => rfl

private theorem new_wake (event : Event input slot known j e) {k : Key} {i : Usize}
    (prior : ∀ b n, j = .Wake b n → known = true)
    (addedWake : Job.Wake k i ∈ added e) :
    address input k = index input j ∧ (known || e.emit) = true := by
  have notResume : ∀ r, Closure.resume r ≠ .Wake k i := by
    rintro ⟨_, _ | _⟩ <;> simp [Closure.resume]
  cases event with
  | @roots x y more next =>
    cases more with
    | none => simp [added, spawn] at addedWake
    | some n =>
      cases n <;> simp [added, spawn] at addedWake next
  | @expand k m more _ _ _ _ _ =>
    unfold expansion at addedWake
    dsimp only at addedWake
    split_ifs at addedWake <;> cases more <;> simp [added, spawn, demandRule] at addedWake
  | need k c =>
    cases known <;> cases h : slot.asked <;> cases c <;>
      simp [added, h, Ne.symm (notResume _)] at addedWake
  | emit =>
    cases known <;> simp [added, spawn] at addedWake
    cases addedWake.1
    exact ⟨rfl,rfl⟩
  | wake =>
    simp [added, spawn, Ne.symm (notResume _)] at addedWake
    cases addedWake.1
    exact ⟨rfl, by simp [prior _ _ rfl]⟩
  | endWake => simp [added, spawn] at addedWake

private theorem readers_keep (u : Applied s t (index input j) slot known e)
    (event : Event input slot known j e) {b : Nat} (old : s.store.bits.val[b]? = some true) :
    t.store.bits.val[b]? = some true ∧ readers t b = readers s b := by
  by_cases same : index input j = b
  · subst b
    have hit := Option.some.inj (u.knownAt.symm.trans old)
    rw [u.bits, List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose,
        readers_write u, quiet event hit, hit]
    simp [readers, u.slotAt]
  obtain ⟨_, _, _, write⟩ := u.write
  simp [u.bits, readers, write, List.getElem?_set_ne same, old]

private theorem queue_kept (cost : Cost input s) (u : Applied s t (index input j) slot known e)
    (event : Event input slot known j e) {rest : List Job} (prior : pending s = j :: rest) :
    expense input t rest = expense input s rest := by
  unfold expense
  apply congrArg List.sum
  apply List.map_congr_left
  intro job mem
  cases job with
  | Wake k i =>
    have old := cost.wake k i (by simp [prior, mem])
    rw [weight, weight, (readers_keep u event old).2]
  | Need k c => cases c <;> rfl
  | _ => rfl

private theorem set_charge {α : Type} (f : α → Nat) {xs : List α} {i : Nat} {x : α}
    (hx : xs[i]? = some x) (y : α) :
    ((xs.set i y).map f).sum + f x = (xs.map f).sum + f y := by
  induction i generalizing xs with
  | zero =>
    cases xs <;> simp at hx
    subst_vars
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
    omega
  | succ i ih =>
    cases xs <;> simp at hx
    specialize ih hx
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    omega

private theorem listener_charge (cost : Cost input s) (u : Applied s t a slot known e) :
    (t.slots.val.map (fun slot => slot.listeners.val.length)).sum ≤ t.next.val := by
  obtain ⟨updated, _, pushed, write⟩ := u.write
  rw [write, u.count]
  have pay := set_charge (fun slot => slot.listeners.val.length) u.slotAt updated
  rw [pushed, List.length_append] at pay
  have step : e.listen.toList.length ≤ 1 := by cases e.listen <;> simp
  have prev := cost.sum
  omega

private theorem budget (u : Applied s t (index input j) slot known e)
    (event : Event input slot known j e) :
    1 + expense input t (added e) + reserves input t ≤ weight input s j + reserves input s := by
  obtain ⟨updated, asked, listen, write⟩ := u.write
  have old := zip_charge (bucket (width input)) u.slotAt u.knownAt updated (known || e.emit)
  rw [← write, ← u.bits] at old
  have change : bucket (width input) (updated, known || e.emit) =
      credit (width input) (slot.asked || e.ask) (known || e.emit)
        (slot.listeners.val ++ e.listen.toList) := by
    simp only [bucket, asked, listen]
  rw [change] at old
  have pay := event_price u event
  unfold fees at pay
  unfold reserves
  omega

private theorem work_cost (cost : Cost input s) (read : s.jobs.val[s.next.val]? = some j)
    (u : Applied s t (index input j) slot known e) (event : Event input slot known j e) :
    Cost input t := by
  let rest := s.jobs.val.drop (s.next.val + 1)
  obtain ⟨lt, head⟩ := List.getElem?_eq_some_iff.mp read
  have prior : pending s = j :: rest := by
    rw [pending, List.drop_eq_getElem_cons lt, head]
  have later : pending t = rest ++ added e := by
    rw [pending, u.jobs, u.count, List.drop_append_of_le_length lt]
  have wake : ∀ b n, j = .Wake b n → known = true := by
    intro b n eq
    cases eq
    exact Option.some.inj (u.knownAt.symm.trans (cost.wake b n (by simp [prior])))
  have bits : t.store.bits.val.length = s.store.bits.val.length := by rw [u.bits, List.length_set]
  refine ⟨bits.trans_le cost.size, ?_, ?_, u.closed, listener_charge cost u, ?_, ?_⟩
  · obtain ⟨_, _, _, write⟩ := u.write
    rw [write, List.length_set, cost.slots, bits]
  · rw [u.count, u.jobs, List.length_append]
    omega
  · intro k i mem
    rw [later, List.mem_append] at mem
    rcases mem with mem | mem
    · exact (readers_keep u event (cost.wake k i (by simp [prior, mem]))).1
    obtain ⟨eq, yes⟩ := new_wake event wake mem
    rw [u.bits, eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp u.knownAt).choose, yes]
  · rw [bits]
    refine le_trans ?_ cost.fuel
    have price := budget u event
    have append : expense input t (rest ++ added e) =
        expense input t rest + expense input t (added e) := by
      rw [expense, List.map_append, List.sum_append]; rfl
    have cons : expense input s (j :: rest) = weight input s j + expense input s rest := rfl
    rw [potential, potential, u.count, prior, later, append, cons, queue_kept cost u event prior]
    omega

private theorem grow_cost (cost : Cost input s) (active : s.closed = false)
    (small : s.store.bits.val.length < capacity input)
    (bits : t.store.bits.val = s.store.bits.val ++ [false])
    (slots : t.slots.val = s.slots.val ++ [blank]) (jobs : t.jobs = s.jobs)
    (pos : t.next = s.next) (openNext : t.closed = false) : Cost input t := by
  have same : pending t = pending s := by rw [pending, pending, jobs, pos]
  have price : expense input t (pending t) = expense input s (pending s) := by
    rw [same]
    apply congrArg List.sum
    apply List.map_congr_left
    intro job mem
    cases job with
    | Wake k i =>
      have hit := (List.getElem?_eq_some_iff.mp (cost.wake k i mem)).choose
      rw [← cost.slots] at hit
      simp [weight, readers, slots, List.getElem?_append_left hit]
    | Need k c => cases c <;> rfl
    | _ => rfl
  have empty : blank.listeners.val = [] := rfl
  have reserve : reserves input t = reserves input s + (16 * width input + 1) := by
    unfold reserves
    rw [slots, bits, List.zip_append cost.slots, List.map_append, List.sum_append]
    rfl
  constructor
  · rw [bits, List.length_append]; exact small
  · rw [slots, bits, List.length_append, List.length_append, cost.slots]; rfl
  · rw [jobs, pos]; exact cost.cursor
  · rw [jobs, pos, openNext, ← cost.closed, active]
  · simpa [slots, pos, empty] using cost.sum
  · intro k i mem
    rw [same] at mem
    have old := cost.wake k i mem
    rw [bits, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose, old]
  · rw [potential, price, reserve, pos, bits, List.length_append, Nat.add_mul]
    have paid := cost.fuel
    unfold potential at paid
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul]
    omega

theorem tick_cost (cost : Cost input s) (tick : Tick input s t) : Cost input t := by
  cases tick with
  | idle => exact cost
  | grow active small bits slots jobs pos openNext =>
    exact grow_cost cost active small bits slots jobs pos openNext
  | work _ _ read _ _ update action => exact work_cost cost read update action

def requests (s : Tables) := (s.slots.val.map (fun slot => slot.asked)).count true

private theorem unused (w : Nat) (slots : List Slot) (bits : List Bool)
    (same : slots.length = bits.length) :
    bits.length * (16 * w + 1) ≤
      16 * w * (slots.map (fun slot => slot.asked)).count true + bits.count true +
      ((slots.zip bits).map (bucket w)).sum := by
  induction slots generalizing bits with
  | nil => cases bits <;> simp_all
  | cons s slots ih =>
    cases bits with
    | nil => simp at same
    | cons b bits =>
      specialize ih bits (Nat.succ.inj same)
      rw [List.length_cons, Nat.succ_mul]
      rw [Nat.mul_add, Nat.mul_one] at ih
      cases asked : s.asked <;> cases b <;>
        simp [bucket, credit, asked, Nat.mul_add] <;> omega

/-- Instance-specific work bound charging expansion only to the reached cells
and wake-chain creation only to published cells. -/
theorem Cost.reached (cost : Cost input s) :
    s.next.val ≤ 2 * (width input * width input) + 16 * width input * requests s +
      s.store.bits.val.count true := by
  have bound := unused (width input) _ _ cost.slots
  have paid := cost.fuel
  unfold potential reserves at paid
  unfold requests
  omega
end RwLogVerified.Closure
