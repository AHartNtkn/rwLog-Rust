import RwLog.Trusted.Syntax
import Mathlib.Data.Nat.Log

/-!
# Uniform unary contexts

The context with constructor `f` and depth `n` represents `fⁿ(·)`. Its
hole can hold any term, including a variable in a caller's existing scope.
A zero-depth context always denotes the hole. The operations below use only
the constructor and the depth, leaving expansion to `denote`.
-/

namespace RwLog.Optimized.UnaryContext

structure Context where
  constructor : Sym
  depth : Nat
  deriving Repr

variable {V W : Type}

def wrap (f : Sym) (n : Nat) (t : Term V) : Term V :=
  match n with
  | 0 => t
  | k + 1 => .app (.sym f) (wrap f k t)

def denote (c : Context) (tail : Term V) : Term V :=
  wrap c.constructor c.depth tail

theorem wrap_add (f : Sym) (m n : Nat) (t : Term V) :
    wrap f (m + n) t = wrap f m (wrap f n t) := by
  induction m with
  | zero => simp [wrap]
  | succ m ih => simp [Nat.succ_add, wrap, ih]

@[simp] theorem wrap_size (f : Sym) (n : Nat) (t : Term V) :
    (wrap f n t).size = t.size + 2 * n := by
  induction n with
  | zero => simp [wrap]
  | succ n ih =>
    simp [wrap, Term.size, ih]
    omega

/-- Only the hole changes when substituting for scoped variables. -/
theorem denote_bind (c : Context) (tail : Term V) (σ : V → Term W) :
    (denote c tail).bind σ = denote c (tail.bind σ) := by
  rcases c with ⟨f, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [denote, wrap, show (wrap f n tail).bind σ = wrap f n (tail.bind σ) from ih]

def same (left right : Context) : Bool :=
  decide (left.depth = right.depth ∧
    (left.depth = 0 ∨ left.constructor = right.constructor))

/-- Comparing compact descriptors decides equality at a common tail. -/
theorem same_iff (left right : Context) (t : Term V) :
    same left right = true ↔ denote left t = denote right t := by
  simp only [same, decide_eq_true_eq, denote]
  constructor
  · rintro ⟨hd, hc⟩
    rcases hc with hzero | hsym
    · simp [hzero, ← hd, wrap]
    · rw [hd, hsym]
  · intro h
    have hsize := congrArg Term.size h
    simp only [wrap_size] at hsize
    have hd : left.depth = right.depth := by omega
    refine ⟨hd, ?_⟩
    rcases hn : left.depth with _ | n
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [← hd, hn] at h
      exact Term.sym.inj (Term.app.inj h).1

def root (c : Context) : Option Sym :=
  if c.depth = 0 then none else some c.constructor

def child (c : Context) : Option Context :=
  if c.depth = 0 then none else some { c with depth := c.depth - 1 }

/-- Navigation exposes a constructor and another compact context. -/
theorem root_child (c : Context) (t : Term V) (h : c.depth ≠ 0) :
    ∃ rest, root c = some c.constructor ∧ child c = some rest ∧
      denote c t = .app (.sym c.constructor) (denote rest t) := by
  rcases c with ⟨f, _ | n⟩
  · exact False.elim (h rfl)
  · exact ⟨⟨f, n⟩, rfl, rfl, rfl⟩

def compose (outer inner : Context) : Option Context :=
  if outer.depth = 0 then some inner
  else if inner.depth = 0 then some outer
  else if outer.constructor = inner.constructor then
    some { outer with depth := outer.depth + inner.depth }
  else none

/-- A successful composition stays uniform and plugs the inner context
into the hole of the outer context. -/
theorem compose_correct {outer inner result : Context} (t : Term V)
    (h : compose outer inner = some result) :
    denote result t = denote outer (denote inner t) := by
  unfold compose at h
  split at h
  · cases h
    simp_all [denote, wrap]
  · split at h
    · cases h
      simp_all [denote, wrap]
    · split at h
      · cases h
        simp_all [denote, wrap_add]
      · contradiction

def prefixResidual (pattern target : Context) : Option Context :=
  if (pattern.depth = 0 ∨ pattern.constructor = target.constructor) ∧
      pattern.depth ≤ target.depth then
    some { target with depth := target.depth - pattern.depth }
  else none

private theorem wrap_eq_atomic (f g atom : Sym) (m n : Nat) (t : Term V)
    (h : wrap f m t = wrap g n (.sym atom)) :
    (m = 0 ∨ f = g) ∧ m ≤ n ∧ t = wrap g (n - m) (.sym atom) := by
  induction m generalizing n with
  | zero => exact ⟨Or.inl rfl, Nat.zero_le n, h⟩
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [wrap, Term.app.injEq, Term.sym.injEq] at h
      obtain ⟨_, hle, ht⟩ := ih n h.2
      exact ⟨Or.inr h.1, Nat.succ_le_succ hle, by simpa using ht⟩

/-- Matching a unary prefix against a compressed term with an atomic tail
solves exactly one hole. The tail may use any constructor name. -/
theorem prefixResidual_iff (pattern target : Context) (atom : Sym) (t : Term V) :
    denote pattern t = denote target (.sym atom) ↔
      ∃ rest, prefixResidual pattern target = some rest ∧
        t = denote rest (.sym atom) := by
  constructor
  · intro h
    obtain ⟨hconstructor, hdepth, ht⟩ := wrap_eq_atomic _ _ _ _ _ _ h
    exact ⟨{ target with depth := target.depth - pattern.depth },
      by simp [prefixResidual, hconstructor, hdepth], ht⟩
  · rintro ⟨rest, hr, rfl⟩
    unfold prefixResidual at hr
    split at hr
    · rename_i h
      cases hr
      rcases h.1 with hzero | hconstructor
      · simp [denote, hzero, wrap]
      · have hd : pattern.depth + (target.depth - pattern.depth) = target.depth := by omega
        simp [denote, hconstructor, ← wrap_add, hd]
    · contradiction

/-- A uniform repeated-squaring grammar. Rule zero applies one wrapper.
Each subsequent rule applies the immediately preceding rule twice. -/
structure RepeatedGrammar where
  constructor : Sym
  doublings : Nat

def RepeatedGrammar.ruleCount (g : RepeatedGrammar) : Nat :=
  g.doublings + 1

/-- The denotation of one rule through the rules it references. -/
def denoteRule (f : Sym) (i : Nat) (t : Term V) : Term V :=
  match i with
  | 0 => .app (.sym f) t
  | j + 1 => denoteRule f j (denoteRule f j t)

def RepeatedGrammar.denote (g : RepeatedGrammar) (t : Term V) : Term V :=
  denoteRule g.constructor g.doublings t

/-- Compile a repeated-squaring grammar to its binary depth. -/
def power (f : Sym) (k : Nat) : Context :=
  ⟨f, 2 ^ k⟩

def RepeatedGrammar.compile (g : RepeatedGrammar) : Context :=
  power g.constructor g.doublings

theorem denoteRule_eq (f : Sym) (i : Nat) (t : Term V) :
    denoteRule f i t = wrap f (2 ^ i) t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => simp [denoteRule, ih, ← wrap_add, Nat.pow_succ, Nat.mul_two]

theorem compile_correct (g : RepeatedGrammar) (t : Term V) :
    denote g.compile t = g.denote t := by
  exact (denoteRule_eq _ _ _).symm

theorem compose_power (f : Sym) (k : Nat) :
    compose (power f k) (power f k) = some (power f (k + 1)) := by
  simp [compose, power, Nat.pow_succ, Nat.mul_two]

theorem power_depth_bits (f : Sym) (k : Nat) :
    (power f k).depth.log2 + 1 = k + 1 := by
  simp [power, Nat.log2_two_pow]

/-- Full expansion creates two source-tree nodes per wrapper. -/
theorem power_expanded_size (f : Sym) (k : Nat) (t : Term V) :
    (denote (power f k) t).size = t.size + 2 * 2 ^ k := by
  simp [denote, power]

end RwLog.Optimized.UnaryContext
