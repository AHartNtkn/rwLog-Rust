import RwLog.Optimized.WordAnswer

/-!
# Equality-linked and independent binary-word pairs

Each endpoint has a checked finite-state word language. A linked report
also requires the endpoints to refer to the same word. Two independent
endpoints may use the same automaton while retaining independent choices.
The source compiler covers two composed word generators and the canonical
identity guard. General constructor graphs and disequality guards use the
surrounding source evaluator.
-/

namespace RwLog.Optimized.WordPair

open WordAutomata (DFA encode decode classify)

/-- A pair of distinct existential references or a shared reference. -/
inductive Mode where
  | independent
  | linked
  deriving DecidableEq

namespace Mode

def accepts : Mode → GTerm × GTerm → Bool
  | .independent, _ => true
  | .linked, p => decide (p.1 = p.2)

def meets : Mode → Mode → Mode
  | .independent, mode => mode
  | .linked, _ => .linked

@[simp] theorem meets_accepts (a b : Mode) (p : GTerm × GTerm) :
    (a.meets b).accepts p = (a.accepts p && b.accepts p) := by
  cases a <;> cases b <;> simp [accepts, meets]

@[simp] theorem accepts_swap (mode : Mode) (p : GTerm × GTerm) :
    mode.accepts p.swap = mode.accepts p := by
  cases mode <;> simp [accepts, eq_comm]

end Mode

/-- The language contains only ground encodings over the registered word alphabet. -/
def language {S : Type} (a : DFA S) : Set GTerm :=
  {term | ∃ word, encode word = term ∧ a.accepts word = true}

private def containsWord {S : Type} (a : DFA S) (term : GTerm) : Bool :=
  (classify a term).getD false

@[simp] private theorem containsWord_exact {S : Type} (a : DFA S) (term : GTerm) :
    containsWord a term = true ↔ term ∈ language a := by
  change _ ↔ ∃ word, _
  simp [containsWord, Option.getD_eq_iff, WordAutomata.classify_eq_some_iff]

private theorem language_intersection {L R : Type} (a : DFA L) (b : DFA R) :
    language (a.intersection b) = language a ∩ language b := by
  ext term
  change (∃ word, encode word = term ∧ (a.intersection b).accepts word = true) ↔
    (∃ left, encode left = term ∧ a.accepts left = true) ∧
      ∃ right, encode right = term ∧ b.accepts right = true
  simp only [DFA.intersection_accepts, Bool.and_eq_true]
  constructor
  · rintro ⟨w, h, hl, hr⟩
    exact ⟨⟨w, h, hl⟩, ⟨w, h, hr⟩⟩
  · rintro ⟨⟨l, hl, ha⟩, ⟨r, hr, hb⟩⟩
    obtain rfl := WordAutomata.encode_injective (hl.trans hr.symm)
    exact ⟨l, hl, ha, hb⟩

private theorem empty_language {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) :
    a.isEmpty = true ↔ language a = ∅ := by
  rw [DFA.isEmpty_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h term ⟨w, _, hw⟩
    simp [h w] at hw
  · intro h word
    cases hw : a.accepts word with
    | false => rfl
    | true => exact (h _ ⟨word, rfl, hw⟩).elim

structure Report (L R : Type) where
  mode : Mode
  left : DFA L
  right : DFA R

namespace Report

variable {L R T U : Type}

def den (report : Report L R) : PRel :=
  {p | report.mode.accepts p = true ∧ p.1 ∈ language report.left ∧ p.2 ∈ language report.right}

def contains (report : Report L R) (p : GTerm × GTerm) : Bool :=
  report.mode.accepts p && (containsWord report.left p.1 && containsWord report.right p.2)

@[simp] theorem contains_exact (report : Report L R) (p : GTerm × GTerm) :
    report.contains p = true ↔ p ∈ report.den := by
  simp [contains, den, Bool.and_eq_true]

@[simp] theorem contains_encode (report : Report L R) (l r : List Bool) :
    report.contains (encode l, encode r) =
      (report.mode.accepts (encode l, encode r) && (report.left.accepts l && report.right.accepts r)) := by
  simp [contains, containsWord]

@[simp] theorem mem_independent (a : DFA L) (b : DFA R) (p : GTerm × GTerm) :
    p ∈ (Report.mk .independent a b).den ↔ p.1 ∈ language a ∧ p.2 ∈ language b := by
  simp [den, Mode.accepts]

@[simp] theorem mem_linked (a : DFA L) (b : DFA R) (p : GTerm × GTerm) :
    p ∈ (Report.mk .linked a b).den ↔ p.1 = p.2 ∧ p.1 ∈ language (a.intersection b) := by
  simp only [den, Set.mem_ofPred_eq, Mode.accepts, decide_eq_true_eq, language_intersection, Set.mem_inter_iff]
  constructor
  · rintro ⟨h, hl, hr⟩
    exact ⟨h, hl, h ▸ hr⟩
  · rintro ⟨h, hl, hr⟩
    exact ⟨h, hl, h ▸ hr⟩

def swap (report : Report L R) : Report R L := ⟨report.mode, report.right, report.left⟩

@[simp] theorem mem_swap (report : Report L R) (p : GTerm × GTerm) :
    p ∈ report.swap.den ↔ p.swap ∈ report.den := by
  rw [← Prod.swap_swap p]
  simp [swap, den, and_comm, and_assoc]

instance {S : Type} : Answer (Report S S) where
  den _ := den
  swap := swap
  den_swap _ report := by
    ext p
    exact mem_swap report p

def restrictLeft (report : Report L R) (test : DFA T) : Report (L × T) R :=
  ⟨report.mode, report.left.intersection test, report.right⟩

def restrictRight (report : Report L R) (test : DFA T) : Report L (R × T) :=
  ⟨report.mode, report.left, report.right.intersection test⟩

@[simp] theorem mem_restrictLeft (report : Report L R) (test : DFA T) (p : GTerm × GTerm) :
    p ∈ (report.restrictLeft test).den ↔ p ∈ report.den ∧ p.1 ∈ language test := by
  simp [restrictLeft, den, language_intersection, and_left_comm, and_comm, and_assoc]

@[simp] theorem mem_restrictRight (report : Report L R) (test : DFA T) (p : GTerm × GTerm) :
    p ∈ (report.restrictRight test).den ↔ p ∈ report.den ∧ p.2 ∈ language test := by
  simp [restrictRight, den, language_intersection, and_left_comm, and_comm, and_assoc]

def meet (a : Report L R) (b : Report T U) : Report (L × T) (R × U) :=
  ⟨a.mode.meets b.mode, a.left.intersection b.left, a.right.intersection b.right⟩

@[simp] theorem mem_meet (a : Report L R) (b : Report T U) (p : GTerm × GTerm) :
    p ∈ (a.meet b).den ↔ p ∈ a.den ∧ p ∈ b.den := by
  simp [meet, den, language_intersection, Bool.and_eq_true, and_left_comm, and_comm, and_assoc]

end Report

structure Emptiness where
  empty : Bool
  visited : Nat
  transitions : Nat
  deriving DecidableEq, Repr

/-- Saturate once, then use the reached states as the checked certificate. -/
def scan {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) : Emptiness :=
  let reached := a.reachable
  ⟨a.checkEmptyCertificate reached, reached.card, 2 * reached.card⟩

@[simp] theorem scan_empty {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) :
    (scan a).empty = true ↔ language a = ∅ := empty_language a

theorem scan_transitions {S : Type} [DecidableEq S] [Fintype S] (a : DFA S) :
    (scan a).transitions = a.transitionAttempts (Fintype.card S)
      (Table.initial (SemiNaive.unary a.next) {a.start}) :=
  a.saturation_transitionAttempts.symm

namespace Report

variable {L R : Type} [DecidableEq L] [Fintype L] [DecidableEq R] [Fintype R]

/-- Linked endpoints need one synchronized state product. Independent
endpoints use separate reachability scans. -/
def check (report : Report L R) : Emptiness :=
  match report.mode with
  | .linked => scan (report.left.intersection report.right)
  | .independent =>
    let l := scan report.left
    let r := scan report.right
    ⟨l.empty || r.empty, l.visited + r.visited, l.transitions + r.transitions⟩

@[simp] theorem check_empty (report : Report L R) : report.check.empty = true ↔ report.den = ∅ := by
  obtain ⟨mode, a, b⟩ := report
  cases mode with
  | linked =>
    change (scan (a.intersection b)).empty = true ↔ (Report.mk .linked a b).den = ∅
    rw [scan_empty, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h p hp
      exact h p.1 ((mem_linked _ _ _).mp hp).2
    · rintro h term ht
      exact h (term, term) ((mem_linked _ _ _).mpr ⟨rfl, ht⟩)
  | independent =>
    change ((scan a).empty || (scan b).empty) = true ↔ (Report.mk .independent a b).den = ∅
    rw [Bool.or_eq_true, scan_empty, scan_empty]
    simp only [Set.eq_empty_iff_forall_notMem, mem_independent]
    constructor
    · rintro (hl | hr) p ⟨h₁, h₂⟩
      · exact hl p.1 h₁
      · exact hr p.2 h₂
    · intro hempty
      by_cases hl : ∀ l, l ∉ language a
      · exact .inl hl
      · push Not at hl
        obtain ⟨l, hl⟩ := hl
        exact .inr (fun r hr => hempty (l, r) ⟨hl, hr⟩)

def visitCapacity (report : Report L R) : Nat :=
  match report.mode with
  | .linked => Fintype.card L * Fintype.card R
  | .independent => Fintype.card L + Fintype.card R

theorem check_cost (report : Report L R) :
    report.check.visited ≤ report.visitCapacity ∧ report.check.transitions = 2 * report.check.visited := by
  obtain ⟨mode, a, b⟩ := report
  cases mode with
  | linked =>
    exact ⟨a.product_reachable_card_le b, rfl⟩
  | independent =>
    refine ⟨Nat.add_le_add a.reachable_card_le b.reachable_card_le, ?_⟩
    simp [check, scan, Nat.mul_add]

end Report

/-- Existential projection keeps both input automata. For independent
references only the remote language's nonemptiness matters. -/
structure Projection (Here There : Type) where
  mode : Mode
  here : DFA Here
  there : DFA There

namespace Projection

variable {H T : Type}

def den (p : Projection H T) : Set GTerm :=
  match p.mode with
  | .linked => language (p.here.intersection p.there)
  | .independent => {t | t ∈ language p.here ∧ (language p.there).Nonempty}

def contains [DecidableEq T] [Fintype T] (p : Projection H T) (term : GTerm) : Bool :=
  match p.mode with
  | .linked => containsWord (p.here.intersection p.there) term
  | .independent => containsWord p.here term && !(scan p.there).empty

@[simp] theorem contains_exact [DecidableEq T] [Fintype T] (p : Projection H T) (term : GTerm) :
    p.contains term = true ↔ term ∈ p.den := by
  obtain ⟨mode, h, t⟩ := p
  cases mode
  · simp [contains, den, ← Bool.not_eq_true, Set.nonempty_iff_ne_empty]
  · simp [contains, den]

end Projection

namespace Report

variable {L R : Type}

def projectLeft (report : Report L R) : Projection L R :=
  ⟨report.mode, report.left, report.right⟩

def projectRight (report : Report L R) : Projection R L := report.swap.projectLeft

theorem projectLeft_exact (report : Report L R) : report.projectLeft.den = Prod.fst '' report.den := by
  obtain ⟨mode, a, b⟩ := report
  ext term
  cases mode with
  | independent =>
    change (term ∈ language a ∧ (language b).Nonempty) ↔
      ∃ p, p ∈ (Report.mk .independent a b).den ∧ p.1 = term
    simp only [mem_independent]
    constructor
    · rintro ⟨ht, r, hr⟩
      exact ⟨(term, r), ⟨ht, hr⟩, rfl⟩
    · rintro ⟨⟨l, r⟩, ⟨hl, hr⟩, rfl⟩
      exact ⟨hl, r, hr⟩
  | linked =>
    change term ∈ language (a.intersection b) ↔ ∃ p, p ∈ (Report.mk .linked a b).den ∧ p.1 = term
    simp only [mem_linked]
    constructor
    · exact fun ht => ⟨(term, term), ⟨rfl, ht⟩, rfl⟩
    · rintro ⟨⟨l, r⟩, ⟨_, ht⟩, rfl⟩
      exact ht

theorem projectRight_exact (report : Report L R) : report.projectRight.den = Prod.snd '' report.den := by
  unfold projectRight
  rw [projectLeft_exact]
  ext term
  change (∃ p, p ∈ report.swap.den ∧ p.1 = term) ↔ ∃ p, p ∈ report.den ∧ p.2 = term
  simp only [mem_swap]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p.swap, hp, he⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p.swap, by simpa only [Prod.swap_swap] using hp, he⟩

end Report

namespace Projection

variable {H T : Type} [DecidableEq H] [Fintype H] [DecidableEq T] [Fintype T]

def check (p : Projection H T) : Emptiness :=
  (Report.mk p.mode p.here p.there).check

@[simp] theorem check_empty (p : Projection H T) : p.check.empty = true ↔ p.den = ∅ := by
  let report : Report H T := ⟨p.mode, p.here, p.there⟩
  change report.check.empty = true ↔ report.projectLeft.den = ∅
  rw [Report.check_empty, Report.projectLeft_exact, Set.image_eq_empty]

end Projection

/-- Several compact branches can share the same two finite state indices. -/
abbrev Choice (L R : Type) := List (Report L R)

namespace Choice

variable {L R T U : Type}

def den (choice : Choice L R) : PRel := {p | ∃ report ∈ choice, p ∈ report.den}

def contains (choice : Choice L R) (p : GTerm × GTerm) : Bool :=
  choice.any (fun report => report.contains p)

@[simp] theorem contains_exact (choice : Choice L R) (p : GTerm × GTerm) :
    choice.contains p = true ↔ p ∈ choice.den := by simp [contains, den]

def union (a b : Choice L R) : Choice L R := a ++ b

@[simp] theorem mem_union (a b : Choice L R) (p : GTerm × GTerm) :
    p ∈ (a.union b).den ↔ p ∈ a.den ∨ p ∈ b.den := by
  change (∃ r ∈ a ++ b, p ∈ r.den) ↔ (∃ r ∈ a, p ∈ r.den) ∨ (∃ r ∈ b, p ∈ r.den)
  constructor
  · rintro ⟨r, hr, hp⟩
    exact (List.mem_append.mp hr).elim (fun h => Or.inl ⟨r, h, hp⟩) (fun h => Or.inr ⟨r, h, hp⟩)
  · rintro (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)
    · exact ⟨r, List.mem_append_left _ hr, hp⟩
    · exact ⟨r, List.mem_append_right _ hr, hp⟩

def meet (a : Choice L R) (b : Choice T U) : Choice (L × T) (R × U) :=
  a.flatMap fun l => b.map l.meet

@[simp] theorem mem_meet (a : Choice L R) (b : Choice T U) (p : GTerm × GTerm) :
    p ∈ (a.meet b).den ↔ p ∈ a.den ∧ p ∈ b.den := by
  change (∃ r ∈ a.flatMap (fun l => b.map l.meet), p ∈ r.den) ↔ _
  simp only [List.mem_flatMap, List.mem_map, den, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, r, hr, rfl⟩, hp⟩
    exact ⟨⟨l, hl, (Report.mem_meet _ _ _).mp hp |>.1⟩, ⟨r, hr, (Report.mem_meet _ _ _).mp hp |>.2⟩⟩
  · rintro ⟨⟨l, hl, hpl⟩, ⟨r, hr, hpr⟩⟩
    exact ⟨l.meet r, ⟨l, hl, r, hr, rfl⟩, (Report.mem_meet _ _ _).mpr ⟨hpl, hpr⟩⟩

end Choice

structure Sources where
  leftFirst : Name
  leftSecond : Name
  rightFirst : Name
  rightSecond : Name
  deriving DecidableEq

private def identitySpan : Span := ⟨.var 0, .var 0, []⟩

def Sources.independent (s : Sources) : Rel :=
  .seq (.conv (WordAnswer.generatorQuery s.leftFirst s.leftSecond))
    (WordAnswer.generatorQuery s.rightFirst s.rightSecond)

def Sources.query (s : Sources) : Mode → Rel
  | .independent => s.independent
  | .linked => .and s.independent (.span identitySpan)

private def readSources : Rel → Option Sources
  | .seq (.conv (.and (.call l₀) (.call l₁))) (.and (.call r₀) (.call r₁)) => some ⟨l₀, l₁, r₀, r₁⟩
  | _ => none

private theorem readSources_exact {q : Rel} {sources : Sources} (h : readSources q = some sources) :
    q = sources.independent := by
  fun_cases readSources q
  · simp only [readSources, Option.some.injEq] at h
    subst sources
    rfl
  · simp_all [readSources]

/-- Recognizes two canonical generators and a canonical shared-variable
span when the references are linked. -/
def recognize (q : Rel) : Option (Sources × Mode) :=
  match q with
  | .and inner (.span s) =>
    if s = identitySpan then (readSources inner).map (·, .linked) else none
  | _ => (readSources q).map (·, .independent)

@[simp] theorem recognize_query (sources : Sources) (mode : Mode) :
    recognize (sources.query mode) = some (sources, mode) := by
  cases mode <;> cases sources <;> rfl

theorem recognize_exact {q : Rel} {sources : Sources} {mode : Mode}
    (h : recognize q = some (sources, mode)) : q = sources.query mode := by
  unfold recognize at h
  split at h
  · split at h
    · rename_i hspan
      obtain ⟨parsed, hparse, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      simp [Sources.query, hspan, readSources_exact hparse]
    · contradiction
  · obtain ⟨parsed, hparse, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    exact readSources_exact hparse

private def ofGrammar {names : List Name} (grammar : WordGrammar.Grammar names)
    (first second : Name) : Option (WordAnswer.Family names.length) := do
  let left ← names.finIdxOf? first
  let right ← names.finIdxOf? second
  some ⟨grammar.automaton left, grammar.automaton right⟩

private theorem wordAnswer_ofGrammar {P : Program} {names : List Name} {capacity : Nat}
    {grammar : WordGrammar.Grammar names} {family : WordAnswer.Family names.length} {first second : Name}
    (hg : WordGrammar.compile P names capacity = .compiled grammar)
    (hf : ofGrammar grammar first second = some family) :
    WordAnswer.compile P names first second capacity = .exact family := by
  unfold WordAnswer.compile
  rw [hg]
  cases el : names.finIdxOf? first <;> cases er : names.finIdxOf? second <;>
    simp_all [ofGrammar]

private def paired {n : Nat} (mode : Mode) (left right : WordAnswer.Family n) :
    Report (Fin n × Fin n) (Fin n × Fin n) :=
  ⟨mode, left.left.intersection left.right, right.left.intersection right.right⟩

private theorem paired_language {n : Nat} (family : WordAnswer.Family n) :
    language (family.left.intersection family.right) = family.words := by
  ext term
  simp [language, WordAnswer.Family.words, Bool.and_eq_true]

private theorem identity_span_exact (M : Interp) (p : GTerm × GTerm) :
    p ∈ identitySpan.denAt M ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨σ, hleft, hright, _⟩
    exact hleft.trans hright.symm
  · intro h
    exact ⟨fun _ => p.1, rfl, h.symm, by simp [identitySpan]⟩

private theorem paired_exact {P : Program} {names : List Name} {capacity : Nat}
    {left right : WordAnswer.Family names.length} (sources : Sources) (mode : Mode)
    (hl : WordAnswer.compile P names sources.leftFirst sources.leftSecond capacity = .exact left)
    (hr : WordAnswer.compile P names sources.rightFirst sources.rightSecond capacity = .exact right) :
    P.pairs (sources.query mode) = (paired mode left right).den := by
  have hip : P.pairs sources.independent =
      {p | p.1 ∈ left.words ∧ p.2 ∈ right.words} := by
    change (P.pairs (WordAnswer.generatorQuery sources.leftFirst sources.leftSecond)).inv.comp
      (P.pairs (WordAnswer.generatorQuery sources.rightFirst sources.rightSecond)) = _
    rw [WordAnswer.compile_generator_exact hl, WordAnswer.compile_generator_exact hr]
    ext p
    change (∃ middle, (middle, p.1) ∈ (WordAnswer.Report.fromNil left).den ∧
      (middle, p.2) ∈ (WordAnswer.Report.fromNil right).den) ↔ _
    simp only [WordAnswer.Report.mem_fromNil, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨_, pl⟩, _, pr⟩
      exact ⟨pl, pr⟩
    · rintro ⟨pl, pr⟩
      exact ⟨.sym "nil", ⟨rfl, pl⟩, ⟨rfl, pr⟩⟩
  ext p
  cases mode with
  | independent =>
    simp [Sources.query, hip, paired, paired_language]
  | linked =>
    change (p ∈ P.pairs sources.independent ∧ p ∈ identitySpan.denAt P.sorts.interp) ↔
      p ∈ (paired .linked left right).den
    simp only [hip, Set.mem_ofPred_eq, identity_span_exact, paired, Report.den, Mode.accepts,
      decide_eq_true_eq, paired_language]
    tauto

inductive Compilation (states : Nat) where
  | exact (report : Report (Fin states × Fin states) (Fin states × Fin states))
  | unsupported
  | stateLimit

/-- The grammar row check runs once. The four starts borrow the checked
transition table, and both endpoint intersections are symbolic. -/
def compile (P : Program) (names : List Name) (q : Rel) (capacity : Nat) : Compilation names.length :=
  match recognize q with
  | none => .unsupported
  | some (sources, mode) =>
    match WordGrammar.compile P names capacity with
    | .unsupported => .unsupported
    | .stateLimit => .stateLimit
    | .compiled grammar =>
      match ofGrammar grammar sources.leftFirst sources.leftSecond,
          ofGrammar grammar sources.rightFirst sources.rightSecond with
      | some left, some right => .exact (paired mode left right)
      | _, _ => .unsupported

theorem compile_exact {P : Program} {names : List Name} {q : Rel} {capacity : Nat}
    {report : Report (Fin names.length × Fin names.length) (Fin names.length × Fin names.length)}
    (h : compile P names q capacity = .exact report) : P.pairs q = report.den := by
  unfold compile at h
  split at h
  · contradiction
  · rename_i sources mode hsource
    split at h
    · contradiction
    · contradiction
    · rename_i grammar hgrammar
      split at h
      · rename_i left right hleft hright
        cases h
        rw [recognize_exact hsource]
        exact paired_exact sources mode (wordAnswer_ofGrammar hgrammar hleft) (wordAnswer_ofGrammar hgrammar hright)
      · contradiction

/-- The finite length sublevel is used only for answer enumeration. -/
def wordsOfLength : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap (fun w => [false :: w, true :: w])

@[simp] theorem mem_wordsOfLength (n : Nat) (w : List Bool) :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons bit tail => cases bit <;> simp [wordsOfLength, ih]

private def pairsOfRank (rank : Nat) : List (GTerm × GTerm) :=
  (List.range (rank + 1)).flatMap fun leftSize =>
    (wordsOfLength leftSize).flatMap fun l =>
      (wordsOfLength (rank - leftSize)).map fun r => (encode l, encode r)

private theorem mem_pairsOfRank (rank : Nat) (p : GTerm × GTerm) :
    p ∈ pairsOfRank rank ↔ ∃ l r : List Bool, (encode l, encode r) = p ∧ l.length + r.length = rank := by
  simp only [pairsOfRank, List.mem_flatMap, List.mem_range, mem_wordsOfLength, List.mem_map]
  constructor
  · rintro ⟨leftSize, hlt, l, hl, r, hr, he⟩
    exact ⟨l, r, he, by omega⟩
  · rintro ⟨l, r, he, hlen⟩
    exact ⟨l.length, by omega, l, rfl, r, by omega, he⟩

private def diagonalsOfRank (rank : Nat) : List (GTerm × GTerm) :=
  if rank % 2 = 0 then (wordsOfLength (rank / 2)).map (fun w => (encode w, encode w)) else []

private theorem mem_diagonalsOfRank (rank : Nat) (p : GTerm × GTerm) :
    p ∈ diagonalsOfRank rank ↔ ∃ w : List Bool, (encode w, encode w) = p ∧ w.length + w.length = rank := by
  unfold diagonalsOfRank
  split
  · rename_i heven
    simp only [List.mem_map, mem_wordsOfLength]
    constructor
    · rintro ⟨w, hlen, h⟩
      exact ⟨w, h, by omega⟩
    · rintro ⟨w, h, hlen⟩
      exact ⟨w, by omega, h⟩
  · rename_i hodd
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨w, _, hw⟩
    omega

namespace Report

variable {L R : Type}

/-- Rank is the sum of the endpoint lengths. A linked rank emits only
candidate diagonals. Reachability decisions use only automaton states. -/
def atRank (report : Report L R) (rank : Nat) : List (GTerm × GTerm) :=
  let candidates := match report.mode with
    | .independent => pairsOfRank rank
    | .linked => diagonalsOfRank rank
  candidates.filter report.contains

theorem atRank_exact (report : Report L R) (rank : Nat) (p : GTerm × GTerm) :
    p ∈ report.atRank rank ↔ p ∈ report.den ∧
      ∃ l r : List Bool, (encode l, encode r) = p ∧ l.length + r.length = rank := by
  obtain ⟨mode, a, b⟩ := report
  cases mode with
  | independent => simp [atRank, mem_pairsOfRank, and_comm]
  | linked =>
    simp only [atRank, List.mem_filter, contains_exact, mem_diagonalsOfRank]
    constructor
    · rintro ⟨⟨w, he, hr⟩, hp⟩
      exact ⟨hp, w, w, he, hr⟩
    · rintro ⟨hp, l, r, rfl, hr⟩
      have he := ((mem_linked _ _ _).mp hp).1
      obtain rfl := WordAutomata.encode_injective he
      exact ⟨⟨l, rfl, hr⟩, hp⟩

theorem atRank_fair (report : Report L R) (p : GTerm × GTerm) :
    (∃ rank, p ∈ report.atRank rank) ↔ p ∈ report.den := by
  constructor
  · rintro ⟨k, h⟩
    exact (report.atRank_exact k p).mp h |>.1
  · intro hp
    have hw := hp
    obtain ⟨_, ⟨l, hl, _⟩, ⟨r, hr, _⟩⟩ := hw
    exact ⟨l.length + r.length, (report.atRank_exact _ _).mpr ⟨hp, l, r, Prod.ext hl hr, rfl⟩⟩

end Report

section Examples

private abbrev names : List Name := ["any", "even", "odd"]

private def exampleGrammar : WordGrammar.Grammar names :=
  ⟨[⟨true, 0, 0⟩, ⟨true, 1, 2⟩, ⟨false, 2, 1⟩], rfl, by decide⟩

private def evenParity : WordAnswer.Family names.length :=
  ⟨exampleGrammar.automaton 0, exampleGrammar.automaton 1⟩

private def examples : Sources := ⟨"any", "even", "any", "even"⟩

private theorem example_compiles (mode : Mode) :
    compile WordAnswer.exampleProgram names (examples.query mode) 3 = .exact (paired mode evenParity evenParity) := by
  cases mode <;> rfl

private theorem loop_word {S : Type} (a : DFA S) (n : Nat) (h : a.step a.start false = a.start) :
    a.runFrom a.start (List.replicate n false) = a.start := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, DFA.runFrom_cons, h, ih]

private theorem example_word (n : Nat) : encode (List.replicate n false) ∈ evenParity.words := by
  refine ⟨List.replicate n false, rfl, ?_, ?_⟩
  · rw [DFA.accepts, loop_word _ _ rfl]
    rfl
  · rw [DFA.accepts, loop_word _ _ rfl]
    rfl

/-- The actual source distinguishes arbitrarily long endpoint pairs in the
independent and linked queries. -/
theorem example_distinguishes (n : Nat) :
    let l := encode (List.replicate n false)
    let r := encode (List.replicate (n + 1) false)
    (l, r) ∈ WordAnswer.exampleProgram.pairs (examples.query .independent) ∧
    (l, r) ∉ WordAnswer.exampleProgram.pairs (examples.query .linked) ∧
    (l, l) ∈ WordAnswer.exampleProgram.pairs (examples.query .linked) := by
  dsimp only
  rw [compile_exact (example_compiles .independent), compile_exact (example_compiles .linked)]
  have hlinked : language ((evenParity.left.intersection evenParity.right).intersection
      (evenParity.left.intersection evenParity.right)) = evenParity.words ∩ evenParity.words := by
    rw [language_intersection, paired_language]
  simp only [paired, Report.mem_independent, Report.mem_linked, hlinked, Set.mem_inter_iff, paired_language]
  have hu : encode (List.replicate n false) ≠ encode (List.replicate (n + 1) false) := by
    intro he
    have h := congrArg List.length (WordAutomata.encode_injective he)
    simp at h
  exact ⟨⟨example_word n, example_word (n + 1)⟩, fun he => hu he.1, trivial, example_word n, example_word n⟩

private def onlyNil : DFA Bool := ⟨true, fun _ _ => false, id⟩

private def exercise (mode : Mode) : Option (Bool × Bool × Bool × Emptiness) :=
  match compile WordAnswer.exampleProgram names (examples.query mode) 3 with
  | .exact source =>
    let restricted := (source.restrictLeft onlyNil).restrictRight onlyNil.complement
    let l := encode []
    let r := encode (List.replicate 65 false)
    some (restricted.contains (l, r), restricted.projectLeft.contains l,
      restricted.projectRight.contains r, restricted.check)
  | _ => none

#guard exercise .linked == some (false, false, false, ⟨true, 3, 6⟩)
#guard exercise .independent == some (true, true, true, ⟨false, 6, 12⟩)
#guard match compile WordAnswer.exampleProgram names (examples.query .linked) 2 with
  | .stateLimit => true
  | _ => false
#guard match compile WordAnswer.exampleProgram names (.or (examples.query .linked) .zero) 3 with
  | .unsupported => true
  | _ => false
#guard !(paired .independent evenParity evenParity).contains (encode [], .sym "foreign")
#guard ((paired .independent evenParity evenParity).atRank 1).length == 2
#guard ((paired .linked evenParity evenParity).atRank 1).isEmpty

end Examples

end RwLog.Optimized.WordPair
