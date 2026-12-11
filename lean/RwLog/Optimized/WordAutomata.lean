import RwLog.Optimized.Table
import RwLog.Trusted.Semantics
import Mathlib.Data.Fintype.Prod

/-!
# Deterministic automata over binary words

A finite state space supplies the carrier for an exact reachability table.
The source encoding is the declared ranked alphabet `nil/0`, `0/1`, and
`1/1`. Ground terms outside this alphabet have a separate classification.
-/

namespace RwLog.Optimized.WordAutomata

structure DFA (State : Type) where
  start : State
  step : State → Bool → State
  accepting : State → Bool

namespace DFA

variable {State Other : Type}

def runFrom (a : DFA State) (state : State) (word : List Bool) : State :=
  word.foldl a.step state

@[simp] theorem runFrom_nil (a : DFA State) (state : State) : a.runFrom state [] = state := rfl

@[simp] theorem runFrom_cons (a : DFA State) (state : State) (bit : Bool) (tail : List Bool) :
    a.runFrom state (bit :: tail) = a.runFrom (a.step state bit) tail := rfl

@[simp] theorem runFrom_append (a : DFA State) (state : State) (left right : List Bool) :
    a.runFrom state (left ++ right) = a.runFrom (a.runFrom state left) right :=
  List.foldl_append

def accepts (a : DFA State) (word : List Bool) : Bool :=
  a.accepting (a.runFrom a.start word)

/-- Apply the operation to the accepting bits of synchronized runs. -/
def productWith (accept : Bool → Bool → Bool) (a : DFA State) (b : DFA Other) :
    DFA (State × Other) where
  start := (a.start, b.start)
  step state bit := (a.step state.1 bit, b.step state.2 bit)
  accepting state := accept (a.accepting state.1) (b.accepting state.2)

@[simp] theorem productWith_runFrom (op : Bool → Bool → Bool) (a : DFA State)
    (b : DFA Other) (state : State × Other) (word : List Bool) :
    (productWith op a b).runFrom state word =
      (a.runFrom state.1 word, b.runFrom state.2 word) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit tail ih => exact ih _

@[simp] theorem productWith_accepts (op : Bool → Bool → Bool) (a : DFA State)
    (b : DFA Other) (word : List Bool) :
    (productWith op a b).accepts word = op (a.accepts word) (b.accepts word) := by
  simp only [accepts, productWith_runFrom]
  rfl

def intersection (a : DFA State) (b : DFA Other) : DFA (State × Other) :=
  productWith Bool.and a b

@[simp] theorem intersection_accepts (a : DFA State) (b : DFA Other) (word : List Bool) :
    (a.intersection b).accepts word = (a.accepts word && b.accepts word) :=
  productWith_accepts _ _ _ _

def union (a : DFA State) (b : DFA Other) : DFA (State × Other) :=
  productWith Bool.or a b

@[simp] theorem union_accepts (a : DFA State) (b : DFA Other) (word : List Bool) :
    (a.union b).accepts word = (a.accepts word || b.accepts word) :=
  productWith_accepts _ _ _ _

/-- Complement relative to all binary words. -/
def complement (a : DFA State) : DFA State := { a with accepting := (!a.accepting ·) }

@[simp] theorem complement_accepts (a : DFA State) (word : List Bool) :
    a.complement.accepts word = !a.accepts word := rfl

def withStart (a : DFA State) (state : State) : DFA State := { a with start := state }

@[simp] theorem withStart_accepts (a : DFA State) (state : State) (word : List Bool) :
    (a.withStart state).accepts word = a.accepting (a.runFrom state word) := rfl

/-- Inverse restriction through prefix construction changes only the start state. -/
def afterPrefix (a : DFA State) (leading : List Bool) : DFA State :=
  { a with start := a.runFrom a.start leading }

@[simp] theorem afterPrefix_accepts (a : DFA State) (leading tail : List Bool) :
    (a.afterPrefix leading).accepts tail = a.accepts (leading ++ tail) := by
  simp only [accepts, runFrom_append]
  rfl

section Reachability
variable [DecidableEq State] (a : DFA State)

/-- A state has at most two direct successors. -/
def next (state : State) : Finset State := {a.step state false, a.step state true}

@[simp] theorem mem_next {state successor : State} : successor ∈ a.next state ↔
    ∃ bit, a.step state bit = successor := by
  simp only [next, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  · rintro ⟨bit, rfl⟩
    cases bit <;> simp

theorem next_card_le (state : State) : (a.next state).card ≤ 2 := by
  unfold next
  exact (Finset.card_insert_le _ _).trans (by simp)

private theorem reach_iff_run (state : State) :
    SemiNaive.Reach a.next {a.start} state ↔ ∃ word, a.runFrom a.start word = state := by
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨[], (Finset.mem_singleton.mp h).symm⟩
    | step _ h ih =>
      obtain ⟨word, rfl⟩ := ih
      obtain ⟨bit, rfl⟩ := (a.mem_next).mp h
      exact ⟨word ++ [bit], by simp [runFrom]⟩
  · rintro ⟨word, rfl⟩
    induction word using List.reverseRecOn with
    | nil => exact .seed (Finset.mem_singleton_self _)
    | append_singleton rest bit ih =>
      rw [runFrom_append]
      exact .step ih ((a.mem_next).mpr ⟨bit, rfl⟩)

/-- A candidate proves emptiness when it contains the start state, is
closed under both transitions, and has only rejecting states. -/
def RejectingClosed (candidate : Finset State) : Prop :=
  a.start ∈ candidate ∧ ∀ state ∈ candidate,
    a.accepting state = false ∧ a.step state false ∈ candidate ∧ a.step state true ∈ candidate

/-- Finite checker for a supplied invariant, independent of its producer. -/
def checkEmptyCertificate (candidate : Finset State) : Bool :=
  decide (a.start ∈ candidate ∧ ∀ state ∈ candidate,
    a.accepting state = false ∧ a.step state false ∈ candidate ∧ a.step state true ∈ candidate)

@[simp] theorem checkEmptyCertificate_iff (candidate : Finset State) :
    a.checkEmptyCertificate candidate = true ↔ a.RejectingClosed candidate := by
  simp [checkEmptyCertificate, RejectingClosed]

theorem empty_of_checkEmptyCertificate {candidate : Finset State}
    (h : a.checkEmptyCertificate candidate = true) (word : List Bool) :
    a.accepts word = false := by
  obtain ⟨hstart, hclosed⟩ := (a.checkEmptyCertificate_iff _).mp h
  have hr (state : State) (hs : state ∈ candidate) : a.runFrom state word ∈ candidate := by
    induction word generalizing state with
    | nil => exact hs
    | cons bit tail ih =>
      have ⟨_, hfalse, htrue⟩ := hclosed state hs
      cases bit
      · exact ih _ hfalse
      · exact ih _ htrue
  exact (hclosed _ (hr _ hstart)).1

variable [Fintype State]

private theorem carrier_closed :
    Table.Closed (SemiNaive.unary a.next) {a.start} Finset.univ := by
  exact ⟨Finset.subset_univ _, Finset.subset_univ _⟩

/-- Only each new generation supplies outgoing transitions. Saturation has
at most one round per state, including for arbitrarily long words. -/
def reachable : Finset State :=
  (Table.saturate (SemiNaive.unary a.next) {a.start} Finset.univ).known

@[simp] theorem mem_reachable (state : State) : state ∈ a.reachable ↔
    ∃ word, a.runFrom a.start word = state := by
  rw [reachable, SemiNaive.unary_saturate_iff_reach a.carrier_closed, a.reach_iff_run]

theorem reachable_card_le : a.reachable.card ≤ Fintype.card State :=
  Finset.card_le_univ _

/-- Count transition attempts made by new generations of `Table.run`.
Finite-set operations have their own implementation costs. -/
def transitionAttempts : Nat → Table State → Nat
  | 0, _ => 0
  | n + 1, t =>
    if t.pending = ∅ then 0
    else 2 * t.pending.card + transitionAttempts n (t.advance (SemiNaive.unary a.next))

omit [Fintype State] in
private theorem transitionAttempts_eq_processed (fuel : Nat) (table : Table State)
    (h : Table.Invariant (SemiNaive.unary a.next) {a.start} table) :
    a.transitionAttempts fuel table + 2 * table.processed.card =
      2 * (table.run (SemiNaive.unary a.next) fuel).processed.card := by
  induction fuel generalizing table with
  | zero => simp [transitionAttempts, Table.run]
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [transitionAttempts, Table.run, done]
    · simp only [transitionAttempts, Table.run, done, ite_false]
      have hcard : (table.advance (SemiNaive.unary a.next)).processed.card =
          table.processed.card + table.pending.card :=
        Finset.card_union_of_disjoint h.disjoint
      have hind := ih _ h.advance
      omega

/-- Saturation reads both outgoing arrows of each reached state once.
The resulting count depends on the automaton states and alphabet only. -/
theorem saturation_transitionAttempts :
    a.transitionAttempts (Fintype.card State) (Table.initial (SemiNaive.unary a.next) {a.start}) =
      2 * a.reachable.card := by
  have hd := Table.saturate_done a.carrier_closed
  have ha := a.transitionAttempts_eq_processed (Fintype.card State)
    (Table.initial (SemiNaive.unary a.next) {a.start}) (Table.initial_invariant _ _)
  have heq : a.reachable =
      (Table.saturate (SemiNaive.unary a.next) {a.start} Finset.univ).processed := by
    simp [reachable, Table.known, hd]
  rw [heq]
  simpa [Table.saturate, Table.initial] using ha

theorem saturation_transitionAttempts_le :
    a.transitionAttempts (Fintype.card State) (Table.initial (SemiNaive.unary a.next) {a.start}) ≤
      2 * Fintype.card State := by
  rw [a.saturation_transitionAttempts]
  exact Nat.mul_le_mul_left _ a.reachable_card_le

theorem product_reachable_card_le [Fintype Other] [DecidableEq Other] (b : DFA Other) :
    (a.intersection b).reachable.card ≤ Fintype.card State * Fintype.card Other := by
  simpa only [Fintype.card_prod] using (a.intersection b).reachable_card_le

/-- Compute the finite set of all reachable states and check it as a
rejecting invariant. The reachable set is the certificate when empty. -/
def isEmpty : Bool := a.checkEmptyCertificate a.reachable

theorem isEmpty_iff : a.isEmpty = true ↔ ∀ word, a.accepts word = false := by
  constructor
  · exact a.empty_of_checkEmptyCertificate
  · intro h
    rw [isEmpty, checkEmptyCertificate_iff]
    refine ⟨(a.mem_reachable _).mpr ⟨[], rfl⟩, ?_⟩
    intro state hs
    obtain ⟨word, rfl⟩ := (a.mem_reachable _).mp hs
    refine ⟨h word, (a.mem_reachable _).mpr ⟨word ++ [false], by simp [runFrom]⟩,
      (a.mem_reachable _).mpr ⟨word ++ [true], by simp [runFrom]⟩⟩

theorem exists_accepted_of_nonempty (hf : a.isEmpty = false) :
    ∃ word, a.accepts word = true := by
  by_contra h
  push Not at h
  exact Bool.noConfusion (hf.symm.trans (a.isEmpty_iff.mpr (by simpa using h)))

/-- Inclusion is emptiness of the synchronized difference. -/
def includedIn [DecidableEq Other] [Fintype Other] (b : DFA Other) : Bool :=
  (a.intersection b.complement).isEmpty

theorem includedIn_iff [DecidableEq Other] [Fintype Other] (b : DFA Other) :
    a.includedIn b = true ↔ ∀ word, a.accepts word = true → b.accepts word = true := by
  rw [includedIn, isEmpty_iff]
  simp only [intersection_accepts, complement_accepts]
  constructor
  · intro h word hw
    simpa [hw] using h word
  · intro h word
    cases hw : a.accepts word
    · rfl
    · simp [h word hw]

end Reachability
end DFA

def bitSymbol (bit : Bool) : Sym := if bit then "1" else "0"

/-- Binary words are encoded with unary bit constructors and a single nil. -/
def encode : List Bool → GTerm
  | [] => .sym "nil"
  | bit :: rest => .app (.sym (bitSymbol bit)) (encode rest)

/-- The finite ranked domain is checked against the open source signature. -/
def decode : GTerm → Option (List Bool)
  | .sym symbol => if symbol = "nil" then some [] else none
  | .app (.sym symbol) tail =>
    if symbol = "0" then (decode tail).map (false :: ·)
    else if symbol = "1" then (decode tail).map (true :: ·)
    else none
  | _ => none

@[simp] theorem decode_encode (word : List Bool) : decode (encode word) = some word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp [encode, bitSymbol, decode, ih]

theorem encode_of_decode {term : GTerm} {word : List Bool} (h : decode term = some word) :
    encode word = term := by
  induction term generalizing word with
  | var impossible => exact impossible.elim
  | sym symbol =>
    by_cases hs : symbol = "nil"
    · subst symbol
      simp [decode] at h
      subst word
      rfl
    · simp [decode, hs] at h
  | app head tail _ ih =>
    cases head with
    | var impossible => exact impossible.elim
    | app t u => simp [decode] at h
    | sym symbol =>
      by_cases hzero : symbol = "0"
      · subst symbol
        simp [decode, Option.map_eq_some_iff] at h
        obtain ⟨rest, hdecode, rfl⟩ := h
        exact congrArg (Term.app (.sym "0")) (ih hdecode)
      · by_cases hone : symbol = "1"
        · subst symbol
          simp [decode, Option.map_eq_some_iff] at h
          obtain ⟨rest, hdecode, rfl⟩ := h
          exact congrArg (Term.app (.sym "1")) (ih hdecode)
        · simp [decode, hzero, hone] at h

theorem decode_eq_some_iff {term : GTerm} {word : List Bool} :
    decode term = some word ↔ encode word = term :=
  ⟨encode_of_decode, fun h => h ▸ decode_encode word⟩

theorem decode_eq_none_iff (term : GTerm) :
    decode term = none ↔ ∀ word, encode word ≠ term := by
  constructor
  · intro h word hw
    have hword := decode_eq_some_iff.mpr hw
    rw [h] at hword
    contradiction
  · intro h
    cases hd : decode term with
    | none => rfl
    | some word => exact (h word (encode_of_decode hd)).elim

theorem encode_injective : Function.Injective encode := by
  intro a b h
  simpa only [decode_encode, Option.some.injEq] using congrArg decode h

/-- `none` flags a term outside the backend's finite ranked domain. -/
def classify {State : Type} (a : DFA State) (term : GTerm) : Option Bool :=
  (decode term).map a.accepts

theorem classify_eq_some_iff {State : Type} (a : DFA State) (t : GTerm) (accepted : Bool) :
    classify a t = some accepted ↔ ∃ word, encode word = t ∧ a.accepts word = accepted := by
  simp only [classify, Option.map_eq_some_iff, decode_eq_some_iff]

@[simp] theorem classify_encode {State : Type} (a : DFA State) (word : List Bool) :
    classify a (encode word) = some (a.accepts word) := by simp [classify]

theorem classify_eq_none_iff {State : Type} (a : DFA State) (term : GTerm) :
    classify a term = none ↔ ∀ word, encode word ≠ term := by
  simp [classify, decode_eq_none_iff]

section Source

variable {State : Type}

/-- A right-linear source definition for an automaton state has an optional
`nil → nil` seed and one recursive prefix clause per bit. -/
def seedClause (accepted : Bool) : Rel :=
  if accepted then .span ⟨.sym "nil", .sym "nil", []⟩ else .zero

def prefixClause (bit : Bool) (successor : Name) : Rel :=
  .seq (.call successor) (.span ⟨.var 0, .app (.sym (bitSymbol bit)) (.var 0), []⟩)

def stateBody (a : DFA State) (names : State → Name) (state : State) : Rel :=
  .or (seedClause (a.accepting state))
    (.or (prefixClause false (names (a.step state false)))
      (prefixClause true (names (a.step state true))))

private theorem mem_seedClause {M : Interp} {ρ : Name → PRel} {accepted : Bool}
    {x y : GTerm} : (x, y) ∈ denoteAt M ρ (seedClause accepted) ↔
      accepted = true ∧ x = .sym "nil" ∧ y = .sym "nil" := by
  cases accepted
  · simp [seedClause, denoteAt]
  · change (∃ σ : Nat → GTerm, x = Term.sym "nil" ∧ y = Term.sym "nil" ∧
        ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
    simp only [List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => .sym "nil", h⟩⟩

private theorem mem_prefixClause {M : Interp} {ρ : Name → PRel} {bit : Bool}
    {successor : Name} {x y : GTerm} : (x, y) ∈ denoteAt M ρ (prefixClause bit successor) ↔
      ∃ t, (x, t) ∈ ρ successor ∧ y = .app (.sym (bitSymbol bit)) t := by
  change (∃ t, (x, t) ∈ ρ successor ∧ ∃ σ : Nat → GTerm,
    t = σ 0 ∧ y = .app (.sym (bitSymbol bit)) (σ 0) ∧ ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
  simp only [List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨_, ht, σ, rfl, hy⟩
    exact ⟨σ 0, ht, hy⟩
  · rintro ⟨t, ht, hy⟩
    exact ⟨t, ht, fun _ => t, rfl, hy⟩

/-- The state language as a source relation from `nil` to its words. -/
def language (a : DFA State) (state : State) : PRel :=
  {p | ∃ word, p.1 = .sym "nil" ∧ p.2 = encode word ∧
    a.accepting (a.runFrom state word) = true}

/-- A checked right-linear source family has exactly the automaton semantics.
Unrelated definitions may appear in the same program. -/
theorem pairs_stateBody (P : Program) (a : DFA State) (names : State → Name)
    (hnames : Function.Injective names) (hbodies : ∀ s, P.body (names s) = stateBody a names s)
    (state : State) : P.pairs (.call (names state)) = language a state := by
  let M := P.sorts.interp
  let ρ : Name → PRel := fun name => {p | ∀ s, names s = name → p ∈ language a s}
  have hρ (s : State) : ρ (names s) = language a s := by
    ext p
    change (∀ s', names s' = names s → p ∈ language a s') ↔ p ∈ language a s
    exact ⟨fun h => h s rfl, fun hp _ he => hnames he ▸ hp⟩
  change P.meaningAt M (names state) = language a state
  apply le_antisymm
  · have hfixed : P.stepAt M ρ ≤ ρ := by
      intro name p hp
      obtain ⟨x, y⟩ := p
      change ∀ s, names s = name → (x, y) ∈ language a s
      intro s he
      subst name
      change (x, y) ∈ denoteAt M ρ (P.body (names s)) at hp
      rw [hbodies s] at hp
      change (x, y) ∈ denoteAt M ρ (seedClause (a.accepting s)) ∨
        (x, y) ∈ denoteAt M ρ (prefixClause false (names (a.step s false))) ∨
        (x, y) ∈ denoteAt M ρ (prefixClause true (names (a.step s true))) at hp
      have hprefix (bit : Bool)
          (h : (x, y) ∈ denoteAt M ρ (prefixClause bit (names (a.step s bit)))) :
          (x, y) ∈ language a s := by
        obtain ⟨t, ht, hy⟩ := mem_prefixClause.mp h
        rw [hρ] at ht
        obtain ⟨word, hx, ht, hword⟩ := ht
        exact ⟨bit :: word, hx, hy.trans (congrArg (Term.app (.sym (bitSymbol bit))) ht), hword⟩
      rcases hp with hseed | hfalse | htrue
      · obtain ⟨haccept, hx, hy⟩ := mem_seedClause.mp hseed
        exact ⟨[], hx, hy, haccept⟩
      · exact hprefix false hfalse
      · exact hprefix true htrue
    rw [← hρ state]
    exact OrderHom.lfp_le _ hfixed (names state)
  · rintro ⟨x, y⟩ ⟨word, hx, hy, hword⟩
    change x = .sym "nil" at hx
    change y = encode word at hy
    subst x
    subst y
    induction word generalizing state with
    | nil =>
      rw [P.meaningAt_eq, hbodies state]
      exact Or.inl (mem_seedClause.mpr ⟨hword, rfl, rfl⟩)
    | cons bit tail ih =>
      rw [P.meaningAt_eq, hbodies state]
      have hprefix : (.sym "nil", encode (bit :: tail)) ∈
          denoteAt M (P.meaningAt M) (prefixClause bit (names (a.step state bit))) :=
        mem_prefixClause.mpr ⟨encode tail, ih (a.step state bit) hword, rfl⟩
      cases bit
      · exact Or.inr (Or.inl hprefix)
      · exact Or.inr (Or.inr hprefix)

/-- One explicit row in a two-state source grammar. -/
structure Row where
  accepting : Bool
  zero : Bool
  one : Bool
  deriving DecidableEq

def binaryNames (first second : Name) (state : Bool) : Name :=
  if state then second else first

def rowBody (names : Bool → Name) (row : Row) : Rel :=
  .or (seedClause row.accepting)
    (.or (prefixClause false (names row.zero)) (prefixClause true (names row.one)))

private def rows : List Row :=
  [⟨false, false, false⟩, ⟨false, false, true⟩, ⟨false, true, false⟩, ⟨false, true, true⟩,
   ⟨true, false, false⟩, ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, true, true⟩]

/-- Recognize an exact two-successor row by comparing the finitely many
possible table entries against the source syntax. -/
def readRow (names : Bool → Name) (body : Rel) : Option Row :=
  rows.find? fun row => decide (body = rowBody names row)

theorem readRow_sound {names : Bool → Name} {body : Rel} {row : Row}
    (h : readRow names body = some row) : body = rowBody names row :=
  of_decide_eq_true (List.find?_some (p := fun candidate => decide (body = rowBody names candidate)) h)

private def automatonOfRows (first second : Row) : DFA Bool where
  start := false
  step state bit :=
    let row := if state then second else first
    if bit then row.one else row.zero
  accepting state := (if state then second else first).accepting

/-- Compile two distinct right-linear source definitions. The resulting
state order is the given name order and both state languages are exact. -/
def compileBinary (P : Program) (first second : Name) : Option (DFA Bool) := do
  if first = second then none else
    let names := binaryNames first second
    let left ← readRow names (P.body first)
    let right ← readRow names (P.body second)
    some (automatonOfRows left right)

theorem compileBinary_sound {P : Program} {first second : Name} {a : DFA Bool}
    (h : compileBinary P first second = some a) (state : Bool) :
    P.pairs (.call (binaryNames first second state)) = language a state := by
  by_cases hsame : first = second
  · simp [compileBinary, hsame] at h
  · cases hl : readRow (binaryNames first second) (P.body first) with
    | none => simp [compileBinary, hsame, hl] at h
    | some left =>
      cases hr : readRow (binaryNames first second) (P.body second) with
      | none => simp [compileBinary, hsame, hl, hr] at h
      | some right =>
        simp only [compileBinary, hsame, ite_false, hl, hr] at h
        change some (automatonOfRows left right) = some a at h
        cases h
        apply pairs_stateBody
        · intro a b hab
          cases a <;> cases b <;> simp_all [binaryNames, eq_comm]
        · intro state
          cases state
          · exact readRow_sound hl
          · exact readRow_sound hr

/-- A checked path from two recognized definitions to their product test.
`none` leaves unmatched source syntax to the general evaluator. -/
def compileBinaryIntersectionEmpty (P : Program) (first second : Name) : Option Bool :=
  (compileBinary P first second).map fun a =>
    ((a.withStart false).intersection (a.withStart true)).isEmpty

theorem compileBinaryIntersectionEmpty_spec {P : Program} {first second : Name} {empty : Bool}
    (h : compileBinaryIntersectionEmpty P first second = some empty) :
    empty = true ↔ P.pairs (.and (.call first) (.call second)) = ∅ := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hleft := compileBinary_sound ha false
  have hright := compileBinary_sound ha true
  change P.pairs (.call first) = _ at hleft
  change P.pairs (.call second) = _ at hright
  change _ ↔ P.pairs (.call first) ∩ P.pairs (.call second) = ∅
  rw [hleft, hright, DFA.isEmpty_iff]
  simp only [DFA.intersection_accepts, DFA.withStart_accepts]
  constructor
  · intro hreject
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨left, _, hl, hacceptLeft⟩, ⟨right, _, hr, hacceptRight⟩⟩
    have hwords := encode_injective (hl.symm.trans hr)
    subst right
    specialize hreject left
    simp [hacceptLeft, hacceptRight] at hreject
  · intro hrel word
    cases hl : a.accepting (a.runFrom false word)
    · rfl
    · cases hr : a.accepting (a.runFrom true word)
      · rfl
      · have hp : (Term.sym "nil", encode word) ∈ language a false ∩ language a true :=
          ⟨⟨word, rfl, rfl, hl⟩, ⟨word, rfl, rfl, hr⟩⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hrel _ hp).elim

end Source

/-- The two states record the parity of the number of one bits. -/
def parity (odd : Bool) : DFA Bool where
  start := false
  step := Bool.xor
  accepting state := state == odd

def oddOnes : List Bool → Bool
  | [] => false
  | bit :: word => bit ^^ oddOnes word

theorem parity_runFrom (odd state : Bool) (word : List Bool) :
    (parity odd).runFrom state word = (state ^^ oddOnes word) := by
  induction word generalizing state with
  | nil => cases state <;> rfl
  | cons bit tail ih =>
    rw [DFA.runFrom_cons, ih, oddOnes]
    cases state <;> cases bit <;> cases oddOnes tail <;> rfl

@[simp] theorem parity_accepts (odd : Bool) (word : List Bool) :
    (parity odd).accepts word = (oddOnes word == odd) := by
  rw [DFA.accepts, parity_runFrom]
  cases oddOnes word <;> rfl

def parityProduct : DFA (Bool × Bool) := (parity false).intersection (parity true)

/-- Two reachable product states suffice to refute the intersection for
all words. The certificate is independent of word length. -/
def parityCertificate : Finset (Bool × Bool) := {(false, false), (true, true)}

theorem parityCertificate_valid : parityProduct.checkEmptyCertificate parityCertificate = true := by
  decide

theorem parityProduct_isEmpty : parityProduct.isEmpty = true := by decide

theorem parityProduct_empty (word : List Bool) : parityProduct.accepts word = false :=
  parityProduct.empty_of_checkEmptyCertificate parityCertificate_valid word

theorem parityProduct_reachable : parityProduct.reachable = parityCertificate := by decide

theorem parityProduct_state_count : Fintype.card (Bool × Bool) = 4 := by decide

/-- The source family recurses through one bit at a time. Only the even
state has a nil seed. -/
def parityProgram : Program :=
  let names := binaryNames "even" "odd"
  ⟨[("even", rowBody names ⟨true, false, true⟩),
    ("odd", rowBody names ⟨false, true, false⟩)], []⟩

theorem parityProgram_recognized : compileBinary parityProgram "even" "odd" = some (parity false) := by
  change some (automatonOfRows ⟨true, false, true⟩ ⟨false, true, false⟩) = some (parity false)
  congr 1
  simp only [automatonOfRows, parity, DFA.mk.injEq, true_and]
  constructor
  · funext s b
    cases s <;> cases b <;> rfl
  · funext s
    cases s <;> rfl

theorem parityProgram_pairs (odd : Bool) :
    parityProgram.pairs (.call (binaryNames "even" "odd" odd)) =
      {p | ∃ word, p.1 = .sym "nil" ∧ p.2 = encode word ∧ (parity odd).accepts word = true} := by
  rw [compileBinary_sound parityProgram_recognized]
  ext p
  simp only [language, Set.mem_ofPred_eq, parity_runFrom, parity_accepts]
  have heq (word : List Bool) :
      (parity false).accepting (odd ^^ oddOnes word) = (oddOnes word == odd) := by
    cases odd <;> cases oddOnes word <;> rfl
  simp only [heq]

theorem parityProgram_product_reachable :
    let a := parity false
    ((a.withStart false).intersection (a.withStart true)).reachable =
      {(false, true), (true, false)} := by decide

theorem parityProgram_product_attempts :
    let a := parity false
    let product := (a.withStart false).intersection (a.withStart true)
    product.transitionAttempts (Fintype.card (Bool × Bool))
      (Table.initial (SemiNaive.unary product.next) {product.start}) = 4 := by decide

theorem parityProgram_intersection_computed :
    compileBinaryIntersectionEmpty parityProgram "even" "odd" = some true := by decide

theorem parityProgram_intersection_empty :
    parityProgram.pairs (.and (.call "even") (.call "odd")) = ∅ :=
  (compileBinaryIntersectionEmpty_spec parityProgram_intersection_computed).mp rfl

private theorem oddOnes_replicate_false (n : Nat) : oddOnes (List.replicate n false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, oddOnes, ih]

theorem parityProgram_infinite (odd : Bool) :
    (parityProgram.pairs (.call (binaryNames "even" "odd" odd))).Infinite := by
  rw [parityProgram_pairs]
  let word (n : Nat) := odd :: List.replicate n false
  apply Set.infinite_of_injective_forall_mem (f := fun n => (Term.sym "nil", encode (word n)))
  · intro n m heq
    have hword := encode_injective (congrArg Prod.snd heq)
    simpa [word] using congrArg List.length hword
  · intro n
    refine ⟨word n, rfl, rfl, ?_⟩
    simp [word, oddOnes, oddOnes_replicate_false]

#guard (parity false).accepts [true, false, true]
#guard (parity true).accepts [true, false, false]
#guard parityProduct.isEmpty
#guard compileBinaryIntersectionEmpty parityProgram "even" "odd" == some true
#guard compileBinaryIntersectionEmpty parityProgram "even" "missing" == none
#guard classify (parity false) (.sym "other") == none
#guard classify (parity true) (Term.mk "1" [.sym "nil", .sym "nil"]) == none

end RwLog.Optimized.WordAutomata
