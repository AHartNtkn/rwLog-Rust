import RwLog.Trusted.Semantics

/-! The denotation of a right-linear unary recurrence, independently of
the Rust recognizer and the final program's fixed sort interpretation. -/

namespace RwLog.Optimized.Recurrence

structure Signature where
  zero : Sym
  successor : Sym
  deriving DecidableEq, Repr

/-- Apply exactly `depth` unary constructors to the tail. -/
def tower {V : Type} (successor : Sym) : Nat → Term V → Term V
  | 0, tail => tail
  | n + 1, tail => .app (.sym successor) (tower successor n tail)

def encode (sig : Signature) (n : Nat) : GTerm :=
  tower sig.successor n (.sym sig.zero)

private theorem tower_add {V : Type} (successor : Sym) (a b : Nat) (t : Term V) :
    tower successor (a + b) t = tower successor a (tower successor b t) := by
  induction a with
  | zero => simp [tower]
  | succ a ih => simp [Nat.succ_add, tower, ih]

private theorem tower_bind (successor : Sym) (k : Nat) (t : Pat) (σ : Nat → GTerm) :
    (tower successor k t).bind σ = tower successor k (t.bind σ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tower, Term.bind, ih]

def seed (sig : Signature) : Rel :=
  .span ⟨.sym sig.zero, .sym sig.zero, []⟩

def increment (sig : Signature) (x stride : Nat) : Rel :=
  .span ⟨.var x, tower sig.successor stride (.var x), []⟩

def recurrenceBody (sig : Signature) (name : Name) (x stride : Nat) : Rel :=
  .or (seed sig) (.seq (.call name) (increment sig x stride))

structure Summary where
  stride : Nat
  deriving DecidableEq, Repr

/-- The summary contains the entire arithmetic progression of destinations,
all belonging to the same ground source. -/
def Summary.pairs (s : Summary) (sig : Signature) : PRel :=
  {p | p.1 = encode sig 0 ∧ ∃ k, p.2 = encode sig (s.stride * k)}

private def incrementPairs (sig : Signature) (stride : Nat) : PRel :=
  {p | p.2 = tower sig.successor stride p.1}

private theorem denote_seed (sig : Signature) (M : Interp) (ρ : Name → PRel) :
    denoteAt M ρ (seed sig) = {p | p = (encode sig 0, encode sig 0)} := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = (.sym sig.zero : Pat).bind σ ∧
    p.2 = (.sym sig.zero : Pat).bind σ ∧ ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔
    p = (encode sig 0, encode sig 0)
  simp only [encode, tower, Term.bind, List.not_mem_nil, false_implies,
    implies_true, and_true, Prod.ext_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => .sym sig.zero, h⟩⟩

private theorem denote_increment (sig : Signature) (M : Interp) (ρ : Name → PRel) (x stride : Nat) :
    denoteAt M ρ (increment sig x stride) = incrementPairs sig stride := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = σ x ∧
    p.2 = (tower sig.successor stride (.var x)).bind σ ∧
    ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ p.2 = tower sig.successor stride p.1
  simp only [tower_bind, Term.bind, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨σ, h, hs⟩
    rw [h, hs]
  · intro h
    exact ⟨fun _ => p.1, rfl, h⟩

private theorem encode_mul_succ (sig : Signature) (stride k : Nat) :
    tower sig.successor stride (encode sig (stride * k)) = encode sig (stride * (k + 1)) := by
  simp only [encode, ← tower_add, Nat.mul_succ, Nat.add_comm]

/-- Both inclusions hold at any fixed interpretation. The same proof also
establishes independence from definitions outside the recognized self-call. -/
theorem semAt_recurrence (P : Program) (M : Interp) (sig : Signature) (name : Name) (x stride : Nat)
    (hbody : P.body name = recurrenceBody sig name x stride) :
    P.semAt M (.call name) = (Summary.mk stride).pairs sig := by
  let reached := (Summary.mk stride).pairs sig
  have heq (ρ : Name → PRel) :
      denoteAt M ρ (P.body name) =
        {p | p = (encode sig 0, encode sig 0)} ∪ (ρ name).comp (incrementPairs sig stride) := by
    rw [hbody]
    change denoteAt M ρ (seed sig) ∪ (ρ name).comp (denoteAt M ρ (increment sig x stride)) = _
    rw [denote_seed, denote_increment]
  change P.meaningAt M name = reached
  apply le_antisymm
  · let candidate : Name → PRel := fun n => if n = name then reached else Set.univ
    have hn : candidate name = reached := ite_eq_left rfl
    have hprefixed : P.stepAt M candidate ≤ candidate := by
      intro n p hp
      by_cases h : n = name
      · subst n
        change p ∈ denoteAt M candidate (P.body name) at hp
        rw [heq, hn] at hp
        rw [hn]
        rcases hp with rfl | ⟨mid, ⟨hleft, k, hk⟩, hright⟩
        · exact ⟨rfl, 0, by simp⟩
        · change mid = encode sig (stride * k) at hk
          change p.2 = tower sig.successor stride mid at hright
          exact ⟨hleft, k + 1, hright.trans (by rw [hk, encode_mul_succ])⟩
      · have hu : candidate n = Set.univ := ite_eq_right h
        rw [hu]
        exact Set.mem_univ p
    rw [← hn]
    exact OrderHom.lfp_le _ hprefixed name
  · rintro p ⟨hl, k, hr⟩
    have unfoldName : P.meaningAt M name =
        {p | p = (encode sig 0, encode sig 0)} ∪
          (P.meaningAt M name).comp (incrementPairs sig stride) :=
      (P.meaningAt_eq M name).trans (heq _)
    have generate (k : Nat) : (encode sig 0, encode sig (stride * k)) ∈ P.meaningAt M name := by
      induction k with
      | zero =>
        rw [unfoldName]
        exact Or.inl (by simp)
      | succ k ih =>
        rw [unfoldName]
        exact Or.inr ⟨encode sig (stride * k), ih, (encode_mul_succ sig stride k).symm⟩
    rw [show p = (encode sig 0, encode sig (stride * k)) from Prod.ext hl hr]
    exact generate k

/-- The stride-one case represents every finite unary numeral in the
chosen symbol encoding. -/
theorem pairs_one (sig : Signature) :
    (Summary.mk 1).pairs sig = {p | p.1 = encode sig 0 ∧ ∃ k, p.2 = encode sig k} := by
  ext p
  simp [Summary.pairs]

end RwLog.Optimized.Recurrence
