import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic

/-!
# Protected service for independently resumable policies

Time slots are numbered from zero. Two policies can alternate. An
unbounded family can use trailing ones in the binary slot number, so
policy `i` gets the slots `2^i * (2*k + 1) - 1`. The executable selector
does not construct the whole portfolio. The proof counts its actual
parity checks and tracks each policy's private sequence of transitions.
-/

namespace RwLog.Optimized.Portfolio

def alternate (slot : Nat) : Nat := slot % 2

theorem alternate_left (visit : Nat) : alternate (2 * visit) = 0 := by
  simp [alternate]

theorem alternate_right (visit : Nat) : alternate (2 * visit + 1) = 1 := by
  simp [alternate]

/-- Policy index and parity checks spent finding it. -/
def select (slot : Nat) : Nat × Nat :=
  if h : slot % 2 = 0 then
    (0, 1)
  else
    let next := select (slot / 2)
    (next.1 + 1, next.2 + 1)
termination_by slot
decreasing_by omega

theorem select_even (n : Nat) : select (2 * n) = (0, 1) := by
  rw [select]
  simp

theorem select_odd (n : Nat) : select (2 * n + 1) = ((select n).1 + 1, (select n).2 + 1) := by
  rw [select]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

def reserved (policy visit : Nat) : Nat := 2 ^ policy * (2 * visit + 1) - 1

theorem reserved_zero (visit : Nat) : reserved 0 visit = 2 * visit := by
  simp [reserved]

theorem reserved_succ (policy visit : Nat) : reserved (policy + 1) visit = 2 * reserved policy visit + 1 := by
  have hp : 0 < 2 ^ policy * (2 * visit + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  unfold reserved
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ policy) 2, Nat.mul_assoc]
  omega

theorem select_reserved (policy visit : Nat) : select (reserved policy visit) = (policy, policy + 1) := by
  induction policy with
  | zero => simp [reserved_zero, select_even]
  | succ i ih => rw [reserved_succ, select_odd, ih]

theorem reserved_add_one (policy visit : Nat) :
    reserved policy visit + 1 = 2 ^ policy * (2 * visit + 1) := by
  have hpos : 0 < 2 ^ policy * (2 * visit + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  unfold reserved
  omega

theorem reserved_lt (policy : Nat) {first last : Nat} (hlt : first < last) :
    reserved policy first < reserved policy last := by
  have hp : 0 < 2 ^ policy := Nat.pow_pos (by decide)
  have h : 2 * first + 1 < 2 * last + 1 := by omega
  have hh := Nat.mul_lt_mul_of_pos_left h hp
  rw [← reserved_add_one, ← reserved_add_one] at hh
  omega

theorem select_owner_iff (slot policy : Nat) : (select slot).1 = policy ↔ ∃ visit, slot = reserved policy visit := by
  constructor
  · induction slot using Nat.strong_induction_on generalizing policy with
    | h slot ih =>
      by_cases he : slot % 2 = 0
      · have hs : slot = 2 * (slot / 2) := by omega
        rw [hs, select_even]
        intro hp
        change 0 = policy at hp
        subst policy
        exact ⟨slot / 2, (reserved_zero _).symm⟩
      · have hs : slot = 2 * (slot / 2) + 1 := by omega
        rw [hs, select_odd]
        intro hpolicy
        have hd : slot / 2 < slot := by omega
        obtain ⟨visit, hv⟩ := ih (slot / 2) hd (select (slot / 2)).1 rfl
        refine ⟨visit, ?_⟩
        rw [← hpolicy, reserved_succ, ← hv]
  · rintro ⟨visit, rfl⟩
    rw [select_reserved]

/-- By slot `n`, only policies whose first reserved slot has arrived can
have been initialized. The bound does not require enumerating later policies. -/
theorem activated_le {slot policy : Nat} (h : (select slot).1 = policy) : 2 ^ policy ≤ slot + 1 := by
  obtain ⟨visit, rfl⟩ := (select_owner_iff slot policy).mp h
  rw [reserved_add_one]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- The exact selector cost for the first `limit` slots. -/
def selectionWork : Nat → Nat
  | 0 => 0
  | n + 1 => selectionWork n + (select n).2

theorem selectionWork_double (n : Nat) : selectionWork (2 * n) = 2 * n + selectionWork n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, selectionWork, selectionWork,
      select_even, select_odd, ih, selectionWork]
    dsimp only
    omega

theorem selectionWork_double_add_one (n : Nat) :
    selectionWork (2 * n + 1) = 2 * n + 1 + selectionWork n := by
  rw [selectionWork, select_even, selectionWork_double]
  dsimp only
  omega

/-- Amortized at most two parity checks per slot, including the first
selection of each policy. This counts the selector, independently of
state access and the work done by a serviced policy. -/
theorem selectionWork_le (n : Nat) : selectionWork n ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      have hhalf : (n + 1) / 2 < n + 1 := by omega
      have hwork := ih ((n + 1) / 2) hhalf
      by_cases he : (n + 1) % 2 = 0
      · have h : n + 1 = 2 * ((n + 1) / 2) := by omega
        have hw := (congrArg selectionWork h).trans (selectionWork_double ((n + 1) / 2))
        omega
      · have h : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
        have hw := (congrArg selectionWork h).trans (selectionWork_double_add_one ((n + 1) / 2))
        omega

section PrivateStates

variable {State : Type}

/-- The number of services reserved for `policy` before `time`. -/
def visits (owner : Nat → Nat) (policy : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => visits owner policy t + if owner t = policy then 1 else 0

/-- Logical private states. A concrete driver can store the initialized
states using an indexed table and materialize an initial state at its first
visit. Guidance cannot change the reserved owner or rewrite these states. -/
def runPrivate (owner : Nat → Nat) (init : Nat → State) (step : Nat → State → State) :
    Nat → Nat → State
  | 0 => init
  | t + 1 =>
    let states := runPrivate owner init step t
    Function.update states (owner t) (step (owner t) (states (owner t)))

theorem runPrivate_eq_steps (owner : Nat → Nat) (init : Nat → State) (step : Nat → State → State)
    (time policy : Nat) :
    runPrivate owner init step time policy = (step policy)^[visits owner policy time] (init policy) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    by_cases h : owner time = policy
    · simp [runPrivate, visits, h, ih, Function.iterate_succ_apply']
    · simp [runPrivate, visits, h, Ne.symm h, ih]

end PrivateStates

end RwLog.Optimized.Portfolio
