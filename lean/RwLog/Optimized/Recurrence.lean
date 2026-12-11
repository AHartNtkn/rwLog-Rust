import RwLog.Trusted.Semantics

/-!
# Exact constant-increment recurrences

A recognized unary natural-number generator has one ground seed and one
right-linear self-call whose edge increases the result by a fixed amount.
Its summary stores that increment. Membership of numeric boundaries uses a
divisibility check, and a syntax reader handles arbitrary ground boundaries.
-/

namespace RwLog.Optimized.Recurrence

structure Signature where
  zero : Sym
  successor : Sym
  deriving DecidableEq, Repr

/-- Apply exactly `depth` unary constructors to the tail. -/
def tower {V : Type} (successor : Sym) : Nat → Term V → Term V
  | 0, tail => tail
  | n + 1, tail => .app (.sym successor) (tower successor n tail)

private def leaf {V : Type} : V ⊕ Sym → Term V
  | .inl x => .var x
  | .inr f => .sym f

private def readTower {V : Type} [DecidableEq V] (successor : Sym) (base : V ⊕ Sym) :
    Term V → Option Nat
  | .var x => if base = .inl x then some 0 else none
  | .sym f => if base = .inr f then some 0 else none
  | .app (.sym f) tail =>
    if f = successor then (readTower successor base tail).map Nat.succ else none
  | .app _ _ => none

private theorem readTower_iff {V : Type} [DecidableEq V] (successor : Sym)
    (base : V ⊕ Sym) (t : Term V) (k : Nat) :
    readTower successor base t = some k ↔ t = tower successor k (leaf base) := by
  induction t generalizing k with
  | var x =>
    cases base <;> cases k <;> simp [readTower, tower, leaf, eq_comm]
  | sym f =>
    cases base <;> cases k <;> simp [readTower, tower, leaf, eq_comm]
  | app f t _ ih =>
    cases f <;> cases k <;> cases base <;>
      simp [readTower, tower, leaf, Option.map_eq_some_iff, ih]

def encode (sig : Signature) (n : Nat) : GTerm :=
  tower sig.successor n (.sym sig.zero)

def decode (sig : Signature) (t : GTerm) : Option Nat :=
  readTower sig.successor (.inr sig.zero) t

theorem decode_iff (sig : Signature) (t : GTerm) (n : Nat) :
    decode sig t = some n ↔ t = encode sig n :=
  readTower_iff sig.successor (.inr sig.zero) t n

@[simp] theorem decode_encode (sig : Signature) (n : Nat) :
    decode sig (encode sig n) = some n :=
  (decode_iff sig _ _).mpr rfl

theorem encode_injective (sig : Signature) : Function.Injective (encode sig) := by
  intro n k h
  have h' := congrArg (decode sig) h
  simpa only [decode_encode, Option.some.injEq] using h'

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

/-- Unconstrained seed and increment, with one occurrence of the same
named definition in the checked right-linear position. -/
def recognizeBody (sig : Signature) (name : Name) : Rel → Option Summary
  | .or start (.seq (.call recur) (.span ⟨.var x, target, []⟩)) =>
    if start = seed sig ∧ recur = name then
      (readTower sig.successor (.inl x) target).map Summary.mk
    else none
  | _ => none

/-- The caller supplies the source program and its named query. -/
def recognize (sig : Signature) (P : Program) : Rel → Option Summary
  | .call n => recognizeBody sig n (P.body n)
  | _ => none

private theorem recognizeBody_complete (sig : Signature) (name : Name) (x k : Nat) :
    recognizeBody sig name (recurrenceBody sig name x k) = some ⟨k⟩ := by
  have h := (readTower_iff sig.successor (.inl x) (tower sig.successor k (.var x)) k).mpr rfl
  simp [recognizeBody, recurrenceBody, increment, h]

private theorem recognizeBody_sound {sig : Signature} {name : Name} {body : Rel} {s : Summary}
    (h : recognizeBody sig name body = some s) :
    ∃ x, body = recurrenceBody sig name x s.stride := by
  unfold recognizeBody at h
  split at h
  · rename_i start recur x target
    split at h
    · rename_i hshape
      rcases hshape with ⟨rfl, rfl⟩
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      have ht := (readTower_iff sig.successor (.inl x) target k).mp hk
      exact ⟨x, by simp [recurrenceBody, increment, ht, leaf]⟩
    · contradiction
  · contradiction

theorem recognize_iff {sig : Signature} {P : Program} {q : Rel} {s : Summary} :
    recognize sig P q = some s ↔
      ∃ name x, q = .call name ∧ P.body name = recurrenceBody sig name x s.stride := by
  constructor
  · intro h
    cases q <;> try simp [recognize] at h
    case call name =>
      obtain ⟨x, hx⟩ := recognizeBody_sound h
      exact ⟨name, x, rfl, hx⟩
  · rintro ⟨name, x, rfl, hb⟩
    rw [recognize, hb, recognizeBody_complete]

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

theorem recognize_semAt {sig : Signature} {P : Program} {q : Rel} {s : Summary}
    (h : recognize sig P q = some s) (M : Interp) :
    P.semAt M q = s.pairs sig := by
  obtain ⟨name, x, rfl, hb⟩ := recognize_iff.mp h
  exact semAt_recurrence P M sig name x s.stride hb

theorem recognize_pairs {sig : Signature} {P : Program} {q : Rel} {s : Summary}
    (h : recognize sig P q = some s) :
    P.pairs q = s.pairs sig :=
  recognize_semAt h P.sorts.interp

theorem recognize_congr {sig : Signature} {P P' : Program} {q q' : Rel} {s : Summary}
    (h : recognize sig P q = some s) (h' : recognize sig P' q' = some s) (M M' : Interp) :
    P.semAt M q = P'.semAt M' q' :=
  (recognize_semAt h M).trans (recognize_semAt h' M').symm

/-- Numeric boundaries need only comparison and, at positive stride,
one remainder. A zero stride denotes the seed alone. -/
def Summary.accepts (s : Summary) (left right : Nat) : Bool :=
  decide (left = 0) && if s.stride = 0 then decide (right = 0) else decide (right % s.stride = 0)

theorem Summary.mem_encoded (s : Summary) (sig : Signature) (left right : Nat) :
    (encode sig left, encode sig right) ∈ s.pairs sig ↔ left = 0 ∧ s.stride ∣ right := by
  change (encode sig left = encode sig 0 ∧
    ∃ k, encode sig right = encode sig (s.stride * k)) ↔
      left = 0 ∧ ∃ k, right = s.stride * k
  simp only [(encode_injective sig).eq_iff]

theorem Summary.accepts_iff (s : Summary) (sig : Signature) (left right : Nat) :
    s.accepts left right = true ↔ (encode sig left, encode sig right) ∈ s.pairs sig := by
  rw [s.mem_encoded]
  by_cases h : s.stride = 0
  · simp [Summary.accepts, h]
  · simp [Summary.accepts, h, Nat.dvd_iff_mod_eq_zero]

/-- Check general ground boundaries by reading each numeral once and
then using the same compact numeric test. -/
def Summary.acceptsGround (s : Summary) (sig : Signature) (p : GTerm × GTerm) : Bool :=
  match decode sig p.1, decode sig p.2 with
  | some left, some right => s.accepts left right
  | _, _ => false

theorem Summary.acceptsGround_iff (s : Summary) (sig : Signature) (p : GTerm × GTerm) :
    s.acceptsGround sig p = true ↔ p ∈ s.pairs sig := by
  constructor
  · intro h
    unfold Summary.acceptsGround at h
    split at h
    · rename_i left right hl hr
      have e : p = (encode sig left, encode sig right) :=
        Prod.ext ((decode_iff sig _ _).mp hl) ((decode_iff sig _ _).mp hr)
      rw [e]
      exact (s.accepts_iff sig left right).mp h
    · contradiction
  · rintro ⟨hl, k, hr⟩
    have e : p = (encode sig 0, encode sig (s.stride * k)) := Prod.ext hl hr
    rw [e]
    simp only [Summary.acceptsGround, decode_encode]
    exact (s.accepts_iff sig _ _).mpr ⟨rfl, k, rfl⟩

/-- Check one ground demand at the source entry point. Unsupported
queries return no decision. -/
def tryMembership (sig : Signature) (P : Program) (q : Rel) (p : GTerm × GTerm) : Option Bool :=
  (recognize sig P q).map fun s => s.acceptsGround sig p

theorem tryMembership_exact {sig : Signature} {P : Program} {q : Rel} {p : GTerm × GTerm}
    {answer : Bool} (h : tryMembership sig P q p = some answer) (M : Interp) :
    answer = true ↔ p ∈ P.semAt M q := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [recognize_semAt hs M]
  exact s.acceptsGround_iff sig p

/-- Feeding the exact arithmetic family to a neighboring join preserves
its unary divisibility restriction at the shared boundary. -/
theorem compose_right {sig : Signature} {P : Program} {q : Rel} {s : Summary}
    (h : recognize sig P q = some s) (M : Interp) (neighbor : PRel) :
    (P.semAt M q).comp neighbor =
      {p | p.1 = encode sig 0 ∧ ∃ n, s.stride ∣ n ∧ (encode sig n, p.2) ∈ neighbor} := by
  rw [recognize_semAt h M]
  ext p
  constructor
  · rintro ⟨mid, ⟨hl, k, hk⟩, hmid⟩
    exact ⟨hl, s.stride * k, Nat.dvd_mul_right _ _, hk ▸ hmid⟩
  · rintro ⟨hl, n, ⟨k, rfl⟩, hmid⟩
    exact ⟨encode sig (s.stride * k), ⟨hl, k, rfl⟩, hmid⟩

/-- Membership can introduce the decoded destination as an arithmetic
boundary without materializing its derivation. -/
theorem Summary.mem_iff (s : Summary) (sig : Signature) (p : GTerm × GTerm) :
    p ∈ s.pairs sig ↔ p.1 = encode sig 0 ∧ ∃ n, s.stride ∣ n ∧ p.2 = encode sig n := by
  constructor
  · rintro ⟨hl, k, hk⟩
    exact ⟨hl, s.stride * k, Nat.dvd_mul_right _ _, hk⟩
  · rintro ⟨hl, n, ⟨k, rfl⟩, hk⟩
    exact ⟨hl, k, hk⟩

/-- Conjunction keeps exactly the common multiples. Both source
boundaries must still be zero. -/
def Summary.meet (s t : Summary) : Summary := ⟨Nat.lcm s.stride t.stride⟩

theorem Summary.meet_pairs (s t : Summary) (sig : Signature) :
    (s.meet t).pairs sig = s.pairs sig ∩ t.pairs sig := by
  ext p
  simp only [Summary.mem_iff, Set.mem_inter_iff, Summary.meet, Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨hl, n, ⟨hs, ht⟩, hn⟩
    exact ⟨⟨hl, n, hs, hn⟩, ⟨hl, n, ht, hn⟩⟩
  · rintro ⟨⟨hl, n, hs, hn⟩, ⟨_, m, ht, hm⟩⟩
    have hnm := encode_injective sig (hn.symm.trans hm)
    subst m
    exact ⟨hl, n, ⟨hs, ht⟩, hn⟩

/-- An implication between summaries is valid exactly when the target
stride divides the source stride. -/
def Summary.implies (s t : Summary) : Bool := decide (t.stride ∣ s.stride)

theorem Summary.implies_iff (s t : Summary) (sig : Signature) :
    s.implies t = true ↔ s.pairs sig ⊆ t.pairs sig := by
  simp only [Summary.implies, decide_eq_true_eq]
  constructor
  · intro h p hp
    obtain ⟨hl, n, hd, hn⟩ := (s.mem_iff sig p).mp hp
    exact (t.mem_iff sig p).mpr ⟨hl, n, Nat.dvd_trans h hd, hn⟩
  · intro h
    have hself : (encode sig 0, encode sig s.stride) ∈ s.pairs sig :=
      (s.mem_encoded sig 0 s.stride).mpr ⟨rfl, Nat.dvd_refl _⟩
    exact ((t.mem_encoded sig 0 s.stride).mp (h hself)).2

theorem Summary.left_projection (s : Summary) (sig : Signature) :
    {x : GTerm | ∃ y, (x, y) ∈ s.pairs sig} = {encode sig 0} := by
  ext x
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    exact ⟨encode sig 0, hx, 0, by simp⟩

theorem Summary.right_projection (s : Summary) (sig : Signature) :
    {y : GTerm | ∃ x, (x, y) ∈ s.pairs sig} =
      {y | ∃ n, s.stride ∣ n ∧ y = encode sig n} := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ((s.mem_iff sig (x, y)).mp hx).2
  · intro hy
    exact ⟨encode sig 0, (s.mem_iff sig (encode sig 0, y)).mpr ⟨rfl, hy⟩⟩

/-- A bound fixes an endpoint to a known numeral. An absent bound allows
any numeral. -/
def Allows (bound : Option Nat) (n : Nat) : Prop :=
  match bound with
  | none => True
  | some b => n = b

/-- Satisfiability under optional numeric restrictions. Zero is a
witness for either free endpoint, since every stride divides zero. -/
def Summary.satisfies (s : Summary) (left right : Option Nat) : Bool :=
  s.accepts (left.getD 0) (right.getD 0)

theorem Summary.satisfies_iff (s : Summary) (sig : Signature) (left right : Option Nat) :
    s.satisfies left right = true ↔
      ∃ a b, Allows left a ∧ Allows right b ∧ (encode sig a, encode sig b) ∈ s.pairs sig := by
  simp only [Summary.satisfies, s.accepts_iff sig, s.mem_encoded]
  constructor
  · intro h
    exact ⟨left.getD 0, right.getD 0, by cases left <;> simp [Allows],
      by cases right <;> simp [Allows], h⟩
  · rintro ⟨a, b, ha, hb, hzero, hd⟩
    constructor
    · cases left <;> simp_all [Allows]
    · cases right <;> simp_all [Allows]

theorem Summary.zero_pairs (sig : Signature) :
    (Summary.mk 0).pairs sig = {(encode sig 0, encode sig 0)} := by
  ext p
  simp [Summary.pairs, Prod.ext_iff]

private def testSignature : Signature := ⟨"z", "s"⟩
private def testProgram (stride : Nat) : Program :=
  ⟨[("count", recurrenceBody testSignature "count" 7 stride)], []⟩

#guard recognize testSignature (testProgram 4) (.call "count") == some ⟨4⟩
#guard recognize testSignature (testProgram 0) (.call "count") == some ⟨0⟩
#guard recognize testSignature (testProgram 4) (.call "missing") == none
#guard
  recognizeBody testSignature "count"
    (.or (seed testSignature) (.seq (.call "other") (increment testSignature 0 1))) == none
#guard
  recognizeBody testSignature "count"
    (.or (seed testSignature) (.seq (.call "count") (.span ⟨.var 0, .var 1, []⟩))) == none
#guard
  recognizeBody testSignature "count"
    (.or (seed testSignature)
      (.seq (.call "count") (.span ⟨.var 0, .app (.sym "other") (.var 0), []⟩))) == none
#guard
  recognizeBody testSignature "count"
    (.or (seed testSignature) (.seq (.call "count") (.span ⟨.var 0, .var 0, [.sym "check"]⟩))) == none
#guard (Summary.mk 4).accepts 0 (10 ^ 100)
#guard !(Summary.mk 4).accepts 0 (10 ^ 100 + 2)
#guard !(Summary.mk 4).satisfies (some 1) none
#guard (Summary.mk 0).satisfies none (some 0)
#guard !(Summary.mk 0).satisfies none (some 1)
#guard ((Summary.mk 4).meet ⟨6⟩).accepts 0 24
#guard !((Summary.mk 4).meet ⟨6⟩).accepts 0 8
#guard ((Summary.mk 4).implies ⟨2⟩)
#guard !(Summary.mk 2).implies ⟨4⟩
#guard !(Summary.mk 1).acceptsGround testSignature (.sym "z", .sym "foreign")
#guard
  tryMembership testSignature (testProgram 4) (.call "count")
    (encode testSignature 0, encode testSignature 8) == some true
#guard
  tryMembership testSignature (testProgram 4) (.call "count")
    (encode testSignature 0, encode testSignature 7) == some false
#guard
  tryMembership testSignature (testProgram 4) (.call "missing")
    (encode testSignature 0, encode testSignature 0) == none

end RwLog.Optimized.Recurrence
