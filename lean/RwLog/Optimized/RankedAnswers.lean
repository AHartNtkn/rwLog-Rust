import RwLog.Optimized.WordAnswer
import Mathlib.Data.List.Nodup

/-!
# Exact ranked enumeration of finite levels

A level certificate identifies every candidate with its declared rank.
The executable filter inspects only the current level and preserves its
tie order. Binary word reports supply a concrete finite-level certificate.
-/

namespace RwLog.Optimized.RankedAnswers

structure Levels (Value : Type) where
  rank : Value → Nat
  level : Nat → List Value
  level_exact : ∀ n value, value ∈ level n ↔ rank value = n
  nodup : ∀ n, (level n).Nodup

variable {Value : Type}

def block (levels : Levels Value) (accept : Value → Bool) (rank : Nat) : List Value :=
  (levels.level rank).filter accept

theorem mem_block (levels : Levels Value) (accept : Value → Bool) (n : Nat) (value : Value) :
    value ∈ block levels accept n ↔ levels.rank value = n ∧ accept value = true := by
  simp [block, levels.level_exact]

def takeRanks (levels : Levels Value) (accept : Value → Bool) : Nat → List Value
  | 0 => []
  | n + 1 => takeRanks levels accept n ++ block levels accept n

theorem mem_prefix (levels : Levels Value) (accept : Value → Bool) (n : Nat) (value : Value) :
    value ∈ takeRanks levels accept n ↔ levels.rank value < n ∧ accept value = true := by
  induction n with
  | zero => simp [takeRanks]
  | succ n ih =>
    rw [takeRanks, List.mem_append, ih, mem_block]
    constructor
    · rintro (⟨h, a⟩ | ⟨h, a⟩) <;> exact ⟨by omega, a⟩
    · rintro ⟨h, a⟩
      by_cases hr : levels.rank value = n
      · exact Or.inr ⟨hr, a⟩
      · exact Or.inl ⟨by omega, a⟩

theorem prefix_nodup (levels : Levels Value) (accept : Value → Bool) (n : Nat) :
    (takeRanks levels accept n).Nodup := by
  induction n with
  | zero => simp [takeRanks]
  | succ n ih =>
    refine List.nodup_append'.mpr ⟨ih, (levels.nodup n).filter _, ?_⟩
    intro value previous same
    have hlt := ((mem_prefix levels accept n value).mp previous).1
    have he := ((mem_block levels accept n value).mp same).1
    omega

theorem prefix_order (levels : Levels Value) (accept : Value → Bool) (n : Nat) :
    (takeRanks levels accept n).Pairwise (fun a b => levels.rank a ≤ levels.rank b) := by
  induction n with
  | zero => simp [takeRanks]
  | succ n ih =>
    refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj _
      have ha := ((mem_block levels accept n _).mp (List.getElem_mem hi)).1
      have hb := ((mem_block levels accept n _).mp (List.getElem_mem hj)).1
      omega
    · intro a ha b hb
      have hlt := ((mem_prefix levels accept n a).mp ha).1
      have he := ((mem_block levels accept n b).mp hb).1
      omega

structure Batch (Value : Type) where
  answers : List Value
  nextRank : Nat
  membershipChecks : Nat

/-- One block of execution retains the next unprocessed rank and charges
one membership check per candidate. -/
def advance (levels : Levels Value) (accept : Value → Bool) (next : Nat) : Batch Value :=
  ⟨block levels accept next, next + 1, (levels.level next).length⟩

theorem advance_exact (levels : Levels Value) (accept : Value → Bool) (next : Nat) (value : Value) :
    value ∈ (advance levels accept next).answers ↔
      levels.rank value = next ∧ accept value = true :=
  mem_block levels accept next value

def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let smaller := binaryWords n
    smaller.map (false :: ·) ++ smaller.map (true :: ·)

theorem mem_binaryWords (word : List Bool) (n : Nat) :
    word ∈ binaryWords n ↔ word.length = n := by
  induction n generalizing word with
  | zero => cases word <;> simp [binaryWords]
  | succ n ih =>
    cases word with
    | nil => simp [binaryWords]
    | cons bit rest => cases bit <;> simp [binaryWords, ih]

theorem binaryWords_nodup (n : Nat) : (binaryWords n).Nodup := by
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    refine List.nodup_append'.mpr ⟨ih.map ?_, ih.map ?_, ?_⟩
    · intro x y h
      exact (List.cons.inj h).2
    · intro x y h
      exact (List.cons.inj h).2
    · intro word hfalse htrue
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hfalse
      obtain ⟨b, _, hb⟩ := List.mem_map.mp htrue
      exact Bool.noConfusion ((List.cons.inj (ha.trans hb.symm)).1)

theorem binaryWords_length (n : Nat) : (binaryWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binaryWords, ih, pow_succ]
    omega

def wordLevels : Levels (List Bool) :=
  ⟨List.length, binaryWords, fun n word => mem_binaryWords word n, binaryWords_nodup⟩

theorem block_tie_order (levels : Levels Value) (accept : Value → Bool) (n : Nat) :
    (block levels accept n).Sublist (levels.level n) :=
  List.filter_sublist

open WordAnswer (Report)

def accepted {states : Nat} (report : Report states) (word : List Bool) : Bool :=
  report.family.left.accepts word && report.family.right.accepts word

def reportPrefix {states : Nat} (report : Report states) (n : Nat) : List (GTerm × GTerm) :=
  (takeRanks wordLevels (accepted report) n).map (fun word => report.shape.embed (WordAutomata.encode word))

theorem reportPrefix_exact {states : Nat} (report : Report states) (n : Nat) (pair : GTerm × GTerm) :
    pair ∈ reportPrefix report n ↔
      ∃ word, word.length < n ∧ accepted report word = true ∧
        report.shape.embed (WordAutomata.encode word) = pair := by
  simp only [reportPrefix, List.mem_map, mem_prefix, wordLevels, and_assoc]

theorem reportPrefix_nodup {states : Nat} (report : Report states) (n : Nat) :
    (reportPrefix report n).Nodup :=
  (prefix_nodup wordLevels (accepted report) n).map
    (report.shape.embed_injective.comp WordAutomata.encode_injective)

theorem reportPrefix_denotation {states : Nat} (report : Report states) :
    {pair | ∃ n, pair ∈ reportPrefix report n} = report.den := by
  ext pair
  constructor
  · rintro ⟨n, hp⟩
    obtain ⟨word, _, haccept, hpair⟩ := (reportPrefix_exact report n pair).mp hp
    have hword := Bool.and_eq_true_iff.mp haccept
    exact ⟨WordAutomata.encode word, ⟨word, rfl, hword.1, hword.2⟩, hpair⟩
  · rintro ⟨term, ⟨word, hterm, hleft, hright⟩, he⟩
    subst term
    refine ⟨word.length + 1, (reportPrefix_exact report _ pair).mpr ?_⟩
    exact ⟨word, Nat.lt_succ_self _, Bool.and_eq_true_iff.mpr ⟨hleft, hright⟩, he⟩

theorem word_membershipChecks (accept : List Bool → Bool) (n : Nat) :
    (advance wordLevels accept n).membershipChecks = 2 ^ n :=
  binaryWords_length n

#guard takeRanks wordLevels (WordAutomata.parity true).accepts 3 ==
  [[true], [false, true], [true, false]]
#guard (advance wordLevels (WordAutomata.parity true).accepts 6).membershipChecks == 64

end RwLog.Optimized.RankedAnswers
