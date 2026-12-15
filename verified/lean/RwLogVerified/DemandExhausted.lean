import RwLogVerified.DemandLog

/-! Exhausted jobs cover the root grid and discharge every enabled rule.
Only the final job log and the listener lists are needed. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure
open rwlog_driver.demand (Job)

variable {input : machine.Input} {s : Tables}

/-- A wake chain reaches every occupied listener position. -/
theorem wake_resume {k : Key} {i : Nat} {r : Resume}
    (done : ∀ j, posted s j → Outcome input s j)
    (first : posted s (.Wake k 0#usize)) (stored : waiting input s k i r) :
    posted s (resume r) := by
  obtain ⟨slot, read, listener⟩ := stored
  have reach (n : Nat) (bound : n ≤ i) : ∃ t : Usize, t.val = n ∧ posted s (.Wake k t) := by
    induction n with
    | zero => exact ⟨_, rfl, first⟩
    | succ n ih =>
      obtain ⟨t, ht, prior⟩ := ih (Nat.le_of_succ_le bound)
      have earlier : t.val < slot.listeners.val.length := by
        rw [ht]
        exact lt_trans bound (List.getElem?_eq_some_iff.mp listener).choose
      obtain ⟨next, succ, job⟩ :=
        ((done _ prior).2 _ ⟨slot, read, List.getElem?_eq_getElem earlier⟩).2
      exact ⟨next, by rw [succ, ht], job⟩
  obtain ⟨t, ht, job⟩ := reach i le_rfl
  exact ((done _ job).2 r ⟨slot, read, by rw [ht]; exact listener⟩).1

theorem Exhausted.resume {k : Key} {r : Resume} (ex : Exhausted input s)
    (ask : posted s (.Need k (some r))) (yes : known input s k) :
    posted s (Closure.resume r) := by
  rcases (ex.done _ ask).2 r rfl with ready | ⟨_, stored⟩
  · exact ready
  · exact wake_resume ex.done (ex.wake k yes (ex.valid _ ask)) stored

private theorem roots_through (ex : Exhausted input s) (n : Nat)
    (lt : n < width input * width input) :
    ∃ x y : Usize, x.val < width input ∧ y.val < width input ∧
      x.val * width input + y.val = n ∧ posted s (.Roots x y) := by
  induction n with
  | zero =>
    exact ⟨0#usize, 0#usize, Nat.succ_pos _, Nat.succ_pos _, by simp, ex.root⟩
  | succ n ih =>
    obtain ⟨x, y, _, _, h, prior⟩ := ih (Nat.lt_of_succ_lt lt)
    rw [← h] at lt ⊢
    exact (ex.done _ prior).2 lt

theorem Exhausted.all (ex : Exhausted input s) (x y : Usize)
    (left : x.val < width input) (right : y.val < width input) : requested s input.root x y := by
  have inside : x.val * width input + y.val < width input * width input := by
    apply lt_of_lt_of_le (Nat.add_lt_add_left right _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ left
  obtain ⟨a,b,_,bound,eq,job⟩ := roots_through ex _ inside
  have digit := congrArg (· % width input) eq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt right] at digit
  obtain rfl := UScalar.eq_of_val_eq digit
  obtain rfl := UScalar.eq_of_val_eq
    (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt left) (Nat.add_right_cancel eq))
  exact (ex.done _ (ex.done _ job).1).1

/-- Only composition introduces a middle variable. Its expansion advances
one digit at a time until all representable witnesses have been tried. -/
private theorem compositions {k : Key} {r : RelationalSource.Record}
    (ex : Exhausted input s) (start : posted s (.Expand k 0#usize))
    (read : recordAt input k.1 = some r) (seq : r.1 = 4#u8) (m : Usize)
    (inside : m.val < width input) : posted s (.Expand k m) := by
  have reach (n : Nat) (lt : n < width input) : ∃ t : Usize, t.val = n ∧ posted s (.Expand k t) := by
    induction n with
    | zero => exact ⟨_, rfl, start⟩
    | succ n ih =>
      obtain ⟨t, ht, prior⟩ := ih (Nat.lt_of_succ_lt lt)
      obtain ⟨_, more, hit, same, digit, _, jobs⟩ := ex.done _ prior
      cases Option.some.inj (read.symm.trans same)
      cases more with
      | none =>
        change t.val + 1 = width input at digit
        omega
      | some v =>
        refine ⟨v, digit.1.trans (by rw [ht]), jobs _ ?_⟩
        obtain ⟨op,a,b,f,l⟩ := r
        change op = 4#u8 at seq
        subst op
        obtain ⟨i,x,y⟩ := k
        simp [added, expansion, spawn]
  obtain ⟨n, eq, job⟩ := reach m.val inside
  obtain rfl := UScalar.eq_of_val_eq eq
  exact job

private theorem unary {head k : Key} (ex : Exhausted input s)
    (need : posted s (demandRule head k none)) :
    posted s (.Expand k 0#usize) ∧ (known input s k → known input s head) := by
  exact ⟨(ex.done _ need).1, fun yes => ex.done (.Emit head) (ex.resume need yes)⟩

/-- Testing the right operand first changes which intermediate requests
are issued. The rule still produces the same head when both facts hold. -/
private theorem binary {head k l : Key} (ex : Exhausted input s) (rightFirst : Bool)
    (need : posted s (if rightFirst then demandRule head l (some k) else demandRule head k (some l))) :
    (if rightFirst then posted s (.Expand l 0#usize) ∧ (known input s l → posted s (.Expand k 0#usize))
     else posted s (.Expand k 0#usize) ∧ (known input s k → posted s (.Expand l 0#usize))) ∧
      (known input s k → known input s l → known input s head) := by
  cases rightFirst with
  | false =>
    change posted s (demandRule head k (some l)) at need
    have right (yes : known input s k) := unary (head := head) (k := l) ex (ex.resume need yes)
    exact ⟨⟨(ex.done _ need).1, fun yes => (right yes).1⟩, fun yes => (right yes).2⟩
  | true =>
    change posted s (demandRule head l (some k)) at need
    have left (yes : known input s l) := unary (head := head) (k := k) ex (ex.resume need yes)
    exact ⟨⟨(ex.done _ need).1, fun yes => (left yes).1⟩, fun a b => (left b).2 a⟩

/-- Every requested node has scheduled all the premises demanded by its
operator, and every rule whose premises hold has emitted its conclusion. -/
theorem Exhausted.closed (ex : Exhausted input s) :
    DemandClosed input (requested s) (present (width input) s.store) := by
  rintro i x y ⟨op,a,b,f,l⟩ ask read m inside
  let head : Key := (i,x,y)
  obtain ⟨n, seq, job⟩ : ∃ n, (op = 4#u8 → n = m) ∧ posted s (.Expand head n) := by
    by_cases comp : op = 4#u8
    · exact ⟨m, fun _ => rfl, compositions (k := head) ex ask read comp m inside⟩
    · exact ⟨0#usize, fun h => (comp h).elim, ask⟩
  obtain ⟨_, more, hit, same, _, leafAt, jobs⟩ := ex.done _ job
  cases Option.some.inj (read.symm.trans same)
  by_cases point : op = 1#u8
  · subst op
    simp [needs, trigger]
    intro accepted
    have yes : hit = true := Result.ok_injective ((leafAt rfl).symm.trans accepted)
    exact ex.done (.Emit head) (jobs _ (by simp [head, expansion, added, spawn, yes]))
  by_cases union : op = 2#u8
  · subst op
    simp [needs, trigger, fires]
    have left := unary (head := head) (k := (a,x,y)) ex
      (jobs _ (by simp [head, expansion, added, spawn]))
    have right := unary (head := head) (k := (b,x,y)) ex
      (jobs _ (by simp [head, expansion, added, spawn]))
    exact ⟨left.1, right.1, fun enabled => Or.elim enabled left.2 right.2⟩
  by_cases meet : op = 3#u8
  · subst op
    simp [needs, trigger, fires]
    exact binary (head := head) (k := (a,x,y)) (l := (b,x,y)) ex (rightFirst input b)
      (jobs _ (by simp [head, expansion, added, spawn]))
  by_cases comp : op = 4#u8
  · obtain rfl := seq comp
    subst op
    simp [needs, trigger, fires]
    exact binary (head := head) (k := (a,x,n)) (l := (b,n,y)) ex (rightFirst input b)
      (jobs _ (by simp [head, expansion, added, spawn]))
  by_cases conv : op = 5#u8
  · subst op
    simp [needs, trigger, fires]
    exact unary (head := head) (k := (a,y,x)) ex
      (jobs _ (by simp [head, expansion, added, spawn]))
  by_cases call : op = 6#u8
  · subst op
    simp [needs, trigger, fires]
    exact unary (head := head) (k := (a,x,y)) ex
      (jobs _ (by simp [head, expansion, added, spawn]))
  simp [needs, trigger, fires, point, union, meet, comp, conv, call]

end RwLogVerified.Closure
