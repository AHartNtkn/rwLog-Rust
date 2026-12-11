import RwLog.Optimized.Table
import RwLog.Trusted.Semantics
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Deterministic bottom-up tree automata

An automaton reads the source's symbols and binary applications. Each
tracked symbol has a transition and all other symbols share one transition.
Applications use both child states. Finite reachability starts with
realizable symbol classes and processes newly enabled ordered child pairs.
-/

namespace RwLog.Optimized.TreeAutomata

/-- Choose a concrete representative of the untracked class. -/
def freshSymbol (tracked : Finset Sym) : Sym :=
  String.ofList (List.replicate (tracked.sup String.length + 1) 'x')

@[simp] theorem freshSymbol_not_mem (tracked : Finset Sym) :
    freshSymbol tracked ∉ tracked := by
  intro h
  have hlen : (freshSymbol tracked).length ≤ tracked.sup String.length := Finset.le_sup h
  simp only [freshSymbol, String.length_ofList, List.length_replicate] at hlen
  omega

structure Automaton (State : Type) where
  tracked : Finset Sym
  atom : Option {name // name ∈ tracked} → State
  apply : State → State → State
  accepting : State → Bool

namespace Automaton

variable {State Other : Type} (a : Automaton State)

/-- Membership in the finite key set determines the exact symbol class. -/
def symbolClass (name : Sym) : Option {name // name ∈ a.tracked} :=
  if h : name ∈ a.tracked then some ⟨name, h⟩ else none

def symbol (name : Sym) : State :=
  a.atom (a.symbolClass name)

theorem symbol_tracked {name : Sym} (h : name ∈ a.tracked) :
    a.symbol name = a.atom (some ⟨name, h⟩) := by simp [symbol, symbolClass, h]

theorem symbol_untracked {name : Sym} (h : name ∉ a.tracked) :
    a.symbol name = a.atom none := by simp [symbol, symbolClass, h]

def run (a : Automaton State) : GTerm → State
  | .var impossible => nomatch impossible
  | .sym name => a.symbol name
  | .app left right => a.apply (run a left) (run a right)

def accepts (term : GTerm) : Bool :=
  a.accepting (a.run term)

def language : Set GTerm :=
  {term | a.accepts term = true}

/-- The default class remains part of the alphabet after complementation. -/
def complement : Automaton State :=
  { a with accepting := fun state => !(a.accepting state) }

@[simp] theorem complement_run (term : GTerm) : a.complement.run term = a.run term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => rfl
  | app left right hl hr =>
    change a.apply (a.complement.run left) (a.complement.run right) =
      a.apply (a.run left) (a.run right)
    rw [hl, hr]

@[simp] theorem complement_accepts (term : GTerm) :
    a.complement.accepts term = !(a.accepts term) := by
  change a.complement.accepting (a.complement.run term) = !a.accepting (a.run term)
  rw [a.complement_run]
  rfl

/-- The product refines the symbol partition by taking the union of both
tracked sets. Its default transition remains the pair of defaults. -/
def productWith (op : Bool → Bool → Bool) (b : Automaton Other) : Automaton (State × Other) where
  tracked := a.tracked ∪ b.tracked
  atom
    | none => (a.atom none, b.atom none)
    | some name => (a.symbol name.val, b.symbol name.val)
  apply left right := (a.apply left.1 right.1, b.apply left.2 right.2)
  accepting state := op (a.accepting state.1) (b.accepting state.2)

theorem productWith_symbol (op : Bool → Bool → Bool) (b : Automaton Other) (name : Sym) :
    (a.productWith op b).symbol name = (a.symbol name, b.symbol name) := by
  by_cases h : name ∈ a.tracked ∪ b.tracked
  · exact (a.productWith op b).symbol_tracked h
  · have hn := Finset.notMem_union.mp h
    rw [(a.productWith op b).symbol_untracked h, a.symbol_untracked hn.1, b.symbol_untracked hn.2]
    rfl

@[simp] theorem productWith_run (op : Bool → Bool → Bool) (b : Automaton Other) (term : GTerm) :
    (a.productWith op b).run term = (a.run term, b.run term) := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => exact a.productWith_symbol op b name
  | app left right hl hr =>
    change (a.productWith op b).apply ((a.productWith op b).run left) ((a.productWith op b).run right) =
      (a.apply (a.run left) (a.run right), b.apply (b.run left) (b.run right))
    rw [hl, hr]
    rfl

@[simp] theorem productWith_accepts (op : Bool → Bool → Bool) (b : Automaton Other) (term : GTerm) :
    (a.productWith op b).accepts term = op (a.accepts term) (b.accepts term) := by
  change (a.productWith op b).accepting ((a.productWith op b).run term) =
    op (a.accepting (a.run term)) (b.accepting (b.run term))
  rw [a.productWith_run]
  rfl

def intersection (b : Automaton Other) : Automaton (State × Other) :=
  a.productWith Bool.and b

def union (b : Automaton Other) : Automaton (State × Other) :=
  a.productWith Bool.or b

@[simp] theorem intersection_accepts (b : Automaton Other) (term : GTerm) :
    (a.intersection b).accepts term = (a.accepts term && b.accepts term) :=
  a.productWith_accepts _ b term

@[simp] theorem union_accepts (b : Automaton Other) (term : GTerm) :
    (a.union b).accepts term = (a.accepts term || b.accepts term) :=
  a.productWith_accepts _ b term

section Finite

variable [DecidableEq State]

def seeds : Finset State :=
  insert (a.atom none) (a.tracked.attach.image fun name => a.atom (some name))

theorem mem_seeds (state : State) : state ∈ a.seeds ↔ ∃ name, a.symbol name = state := by
  unfold seeds
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | ht
    · exact ⟨freshSymbol a.tracked, a.symbol_untracked (freshSymbol_not_mem _)⟩
    · obtain ⟨name, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨name.val, a.symbol_tracked name.property⟩
  · rintro ⟨name, rfl⟩
    by_cases h : name ∈ a.tracked
    · rw [a.symbol_tracked h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨name, h⟩, by simp, rfl⟩)
    · rw [a.symbol_untracked h]
      exact Finset.mem_insert_self _ _

/-- A pair is new when its first child is new or when only its second child
is new. Processed and pending generations give disjoint cases. -/
def deltaPairs (old fresh : Finset State) : Finset (State × State) :=
  (fresh ×ˢ (old ∪ fresh)) ∪ (old ×ˢ fresh)

theorem allPairs_eq (old fresh : Finset State) :
    (old ∪ fresh) ×ˢ (old ∪ fresh) = (old ×ˢ old) ∪ deltaPairs old fresh := by
  ext pair
  simp only [deltaPairs, Finset.mem_product, Finset.mem_union]
  tauto

theorem deltaPairs_disjoint {old fresh : Finset State} (h : Disjoint old fresh) :
    Disjoint (fresh ×ˢ (old ∪ fresh)) (old ×ˢ fresh) := by
  refine Finset.disjoint_left.mpr ?_
  intro pair hf ho
  exact (Finset.disjoint_left.mp h) (Finset.mem_product.mp ho).1 (Finset.mem_product.mp hf).1

/-- Compute consequences of the new ordered child-state pairs. -/
def transfer : SemiNaive State where
  full known := (known ×ˢ known).image fun pair => a.apply pair.1 pair.2
  delta old fresh := (deltaPairs old fresh).image fun pair => a.apply pair.1 pair.2
  mono := by
    intro old fresh h
    apply Finset.image_mono
    intro pair hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨h hl, h hr⟩
  exact_delta old fresh := by rw [allPairs_eq, Finset.image_union]

theorem mem_transfer (states : Finset State) (state : State) :
    state ∈ a.transfer.full states ↔ ∃ left ∈ states, ∃ right ∈ states, a.apply left right = state := by
  constructor
  · intro h
    obtain ⟨⟨left, right⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact ⟨left, hl, right, hr, he⟩
  · rintro ⟨left, hl, right, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨(left, right), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩

private theorem oldPairs_disjoint_deltaPairs {old fresh : Finset State}
    (h : Disjoint old fresh) : Disjoint (old ×ˢ old) (deltaPairs old fresh) := by
  refine Finset.disjoint_left.mpr ?_
  intro pair hp hd
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
  rcases Finset.mem_union.mp hd with hf | hf
  · exact (Finset.disjoint_left.mp h) hl (Finset.mem_product.mp hf).1
  · exact (Finset.disjoint_left.mp h) hr (Finset.mem_product.mp hf).2

/-- Count application transitions attempted by each nonempty generation.
Set union, image deduplication and symbol lookup have separate costs. -/
def applicationAttempts (a : Automaton State) : Nat → Table State → Nat
  | 0, _ => 0
  | n + 1, table =>
    if table.pending = ∅ then 0
    else (deltaPairs table.processed table.pending).card +
      applicationAttempts a n (table.advance a.transfer)

private theorem applicationAttempts_telescope (fuel : Nat) (table : Table State)
    (hi : Table.Invariant a.transfer a.seeds table) :
    a.applicationAttempts fuel table + table.processed.card ^ 2 =
      (table.run a.transfer fuel).processed.card ^ 2 := by
  induction fuel generalizing table with
  | zero => simp [applicationAttempts, Table.run]
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [applicationAttempts, Table.run, done]
    · simp only [applicationAttempts, Table.run, done, ite_false]
      have hcard := congrArg Finset.card (allPairs_eq table.processed table.pending)
      rw [Finset.card_product, Finset.card_union_of_disjoint (oldPairs_disjoint_deltaPairs hi.disjoint),
        Finset.card_product] at hcard
      have hstep : (deltaPairs table.processed table.pending).card + table.processed.card ^ 2 =
          (table.advance a.transfer).processed.card ^ 2 := by
        simpa only [Table.advance, Table.known, pow_two, Nat.add_comm] using hcard.symm
      have hrest := ih _ hi.advance
      omega

variable [Fintype State]

private theorem carrier_closed : Table.Closed a.transfer a.seeds Finset.univ :=
  ⟨Finset.subset_univ _, Finset.subset_univ _⟩

def reachable : Finset State :=
  (Table.saturate a.transfer a.seeds Finset.univ).known

theorem mem_reachable (state : State) :
    state ∈ a.reachable ↔ ∃ term, a.run term = state := by
  unfold reachable
  refine Table.mem_saturate_iff a.carrier_closed (fun q => ∃ t, a.run t = q) ?_ ?_ ?_ state
  · intro q h
    obtain ⟨name, he⟩ := (a.mem_seeds q).mp h
    exact ⟨.sym name, he⟩
  · intro states hs q hq
    obtain ⟨left, hl, right, hr, rfl⟩ := (a.mem_transfer states q).mp hq
    obtain ⟨l, rfl⟩ := hs left hl
    obtain ⟨r, rfl⟩ := hs right hr
    exact ⟨.app l r, rfl⟩
  · rintro closed h q ⟨term, rfl⟩
    induction term with
    | var impossible => nomatch impossible
    | sym name =>
      exact h.1 ((a.mem_seeds (a.symbol name)).mpr ⟨name, rfl⟩)
    | app left right hl hr =>
      exact h.2 ((a.mem_transfer closed _).mpr ⟨a.run left, hl, a.run right, hr, rfl⟩)

theorem reachable_card_le : a.reachable.card ≤ Fintype.card State :=
  Finset.card_le_univ _

/-- A completed run attempts each ordered pair of reachable states once. -/
theorem saturation_applicationAttempts :
    a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) =
      a.reachable.card ^ 2 := by
  have done := Table.saturate_done a.carrier_closed
  have ht := a.applicationAttempts_telescope (Fintype.card State) (Table.initial a.transfer a.seeds)
    (Table.initial_invariant _ _)
  change a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) +
    (Table.initial a.transfer a.seeds).processed.card ^ 2 =
      (Table.saturate a.transfer a.seeds Finset.univ).processed.card ^ 2 at ht
  have hreachable : a.reachable = (Table.saturate a.transfer a.seeds Finset.univ).processed := by
    simp [reachable, Table.known, done]
  simpa [hreachable, Table.initial] using ht

theorem saturation_applicationAttempts_le :
    a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) ≤
      (Fintype.card State) ^ 2 := by
  rw [a.saturation_applicationAttempts]
  exact Nat.pow_le_pow_left a.reachable_card_le 2

def isEmpty : Bool :=
  decide (∀ state ∈ a.reachable, a.accepting state = false)

theorem isEmpty_iff : a.isEmpty = true ↔ ∀ term, a.accepts term = false := by
  rw [isEmpty, decide_eq_true_eq]
  constructor
  · intro h term
    exact h (a.run term) ((a.mem_reachable _).mpr ⟨term, rfl⟩)
  · intro h state hs
    obtain ⟨term, rfl⟩ := (a.mem_reachable _).mp hs
    exact h term

theorem exists_accepted_of_nonempty (h : a.isEmpty = false) :
    ∃ term, a.accepts term = true := by
  by_contra hnone
  push Not at hnone
  exact Bool.noConfusion (h.symm.trans (a.isEmpty_iff.mpr (by simpa using hnone)))

def includedIn [DecidableEq Other] [Fintype Other] (b : Automaton Other) : Bool :=
  (a.intersection b.complement).isEmpty

theorem includedIn_iff [DecidableEq Other] [Fintype Other] (b : Automaton Other) :
    a.includedIn b = true ↔ a.language ⊆ b.language := by
  rw [includedIn, isEmpty_iff]
  simp only [intersection_accepts, complement_accepts]
  constructor
  · intro h term ha
    change a.accepts term = true at ha
    change b.accepts term = true
    simpa [ha] using h term
  · intro h term
    cases ha : a.accepts term
    · rfl
    · have hb : b.accepts term = true := h ha
      simp [hb]

end Finite

end Automaton

/-- The concrete table indexes child states and accepting states by the
same finite carrier. The symbol list can carry arbitrary source names. -/
structure DenseRows (states : Nat) where
  symbols : List (Sym × Fin states)
  distinct : (symbols.map Prod.fst).Nodup
  default : Fin states
  applications : Vector (Vector (Fin states) states) states
  accepting : Vector Bool states

namespace DenseRows

variable {states : Nat}

/-- Reject ambiguous symbol rows before constructing the automaton. -/
def check (symbols : List (Sym × Fin states)) (default : Fin states)
    (applications : Vector (Vector (Fin states) states) states) (accepting : Vector Bool states) :
    Option (DenseRows states) :=
  if h : (symbols.map Prod.fst).Nodup then
    some ⟨symbols, h, default, applications, accepting⟩
  else none

theorem check_accepts_iff (symbols : List (Sym × Fin states)) (default : Fin states)
    (applications : Vector (Vector (Fin states) states) states) (accepting : Vector Bool states) :
    (check symbols default applications accepting).isSome = true ↔ (symbols.map Prod.fst).Nodup := by
  by_cases h : (symbols.map Prod.fst).Nodup <;> simp [check, h]

def automaton (rows : DenseRows states) : Automaton (Fin states) where
  tracked := (rows.symbols.map Prod.fst).toFinset
  atom
    | none => rows.default
    | some name =>
      ((rows.symbols.find? fun entry => entry.1 == name.val).map Prod.snd).getD rows.default
  apply left right := (rows.applications.get left).get right
  accepting state := rows.accepting.get state

private theorem find_key {entries : List (Sym × Fin states)} {name : Sym} {state : Fin states}
    (distinct : (entries.map Prod.fst).Nodup) (h : (name, state) ∈ entries) :
    (entries.find? fun entry => entry.1 == name) = some (name, state) := by
  induction entries with
  | nil => simp at h
  | cons entry tail ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp h with he | hm
    · subst entry
      simp
    · have hne : entry.1 ≠ name := fun he =>
        hhead (he.symm ▸ List.mem_map.mpr ⟨(name, state), hm, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih htail hm]

theorem symbol_listed (rows : DenseRows states) {name : Sym} {state : Fin states}
    (h : (name, state) ∈ rows.symbols) : rows.automaton.symbol name = state := by
  have ht : name ∈ rows.automaton.tracked := by
    change name ∈ (rows.symbols.map Prod.fst).toFinset
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨(name, state), h, rfl⟩
  rw [rows.automaton.symbol_tracked ht]
  change ((rows.symbols.find? fun entry => entry.1 == name).map Prod.snd).getD rows.default = state
  rw [find_key rows.distinct h]
  rfl

theorem symbol_default (rows : DenseRows states) {name : Sym}
    (h : name ∉ rows.symbols.map Prod.fst) : rows.automaton.symbol name = rows.default := by
  apply rows.automaton.symbol_untracked
  simpa [automaton] using h

end DenseRows

/-- A root symbol restriction examines the leaf name and rejects every
application. Its default case rejects all untracked names. -/
def rootSymbol (name : Sym) : Automaton Bool where
  tracked := {name}
  atom := Option.isSome
  apply _ _ := false
  accepting := id

@[simp] theorem rootSymbol_accepts (name : Sym) (term : GTerm) :
    (rootSymbol name).accepts term = decide (term = .sym name) := by
  cases term with
  | var impossible => nomatch impossible
  | sym symbol => by_cases h : symbol = name <;>
      simp [Automaton.accepts, Automaton.run, Automaton.symbol, Automaton.symbolClass, rootSymbol, h]
  | app _ _ => rfl

def rootApplication : Automaton Bool where
  tracked := ∅
  atom _ := false
  apply _ _ := true
  accepting := id

@[simp] theorem rootApplication_accepts (term : GTerm) :
    rootApplication.accepts term = true ↔ ∃ left right, term = .app left right := by
  cases term with
  | var impossible => nomatch impossible
  | sym _ => simp [Automaton.accepts, Automaton.run, Automaton.symbol, rootApplication]
  | app left right => exact ⟨fun _ => ⟨left, right, rfl⟩, fun _ => rfl⟩

/-- A constructor map replaces selected symbols by finite trees and each
application by a context over its left and right transformed children. -/
structure ConstructorMap where
  tracked : Finset Sym
  replace : {name // name ∈ tracked} → GTerm
  application : Term Bool

namespace ConstructorMap

def symbol (map : ConstructorMap) (name : Sym) : GTerm :=
  if h : name ∈ map.tracked then map.replace ⟨name, h⟩ else .sym name

def run (map : ConstructorMap) : GTerm → GTerm
  | .var impossible => nomatch impossible
  | .sym name => map.symbol name
  | .app left right => map.application.bind fun side => if side then run map right else run map left

end ConstructorMap

namespace Automaton

variable {State : Type} (a : Automaton State)

def runContext (a : Automaton State) (children : Bool → State) : Term Bool → State
  | .var side => children side
  | .sym name => a.symbol name
  | .app left right => a.apply (runContext a children left) (runContext a children right)

theorem run_bind (context : Term Bool) (children : Bool → GTerm) :
    a.run (context.bind children) = a.runContext (a.run ∘ children) context := by
  induction context with
  | var side => rfl
  | sym name => rfl
  | app left right hl hr => simp only [Term.bind_app, Automaton.run, runContext, hl, hr]

/-- Pull back the automaton through a constructor map by evaluating each
replacement tree or application context in the original state table. -/
def inverse (map : ConstructorMap) : Automaton State where
  tracked := a.tracked ∪ map.tracked
  atom
    | none => a.atom none
    | some name => a.run (map.symbol name.val)
  apply left right := a.runContext (fun side => if side then right else left) map.application
  accepting := a.accepting

theorem inverse_symbol (map : ConstructorMap) (name : Sym) :
    (a.inverse map).symbol name = a.run (map.symbol name) := by
  by_cases h : name ∈ a.tracked ∪ map.tracked
  · exact (a.inverse map).symbol_tracked h
  · have hn := Finset.notMem_union.mp h
    rw [(a.inverse map).symbol_untracked h]
    change a.atom none = a.run (map.symbol name)
    unfold ConstructorMap.symbol
    rw [dite_eq_right hn.2]
    exact (a.symbol_untracked hn.1).symm

@[simp] theorem inverse_run (map : ConstructorMap) (term : GTerm) :
    (a.inverse map).run term = a.run (map.run term) := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => exact a.inverse_symbol map name
  | app left right hl hr =>
    change a.runContext (fun side =>
      if side then (a.inverse map).run right else (a.inverse map).run left) map.application =
      a.run (map.application.bind fun side => if side then map.run right else map.run left)
    rw [a.run_bind, hl, hr]
    congr 1
    funext side
    cases side <;> rfl

@[simp] theorem inverse_accepts (map : ConstructorMap) (term : GTerm) :
    (a.inverse map).accepts term = a.accepts (map.run term) := by
  change a.accepting ((a.inverse map).run term) = a.accepting (a.run (map.run term))
  rw [a.inverse_run]

end Automaton

namespace Examples

private def parity (odd : Bool) : Automaton Bool where
  tracked := {"mark"}
  atom := Option.isSome
  apply := Bool.xor
  accepting bit := bit == odd

private def evenChain : Nat → GTerm
  | 0 => .sym "outside"
  | n + 1 => .app (.sym "mark") (.app (.sym "mark") (evenChain n))

private theorem evenChain_size (n : Nat) : (evenChain n).size = 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evenChain, Term.size, ih]
    omega

private theorem evenChain_run (n : Nat) (odd : Bool) : (parity odd).run (evenChain n) = false := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    change Bool.xor ((parity odd).symbol "mark")
      (Bool.xor ((parity odd).symbol "mark") ((parity odd).run (evenChain n))) = false
    rw [ih]
    rfl

theorem parity_infinite (odd : Bool) : (parity odd).language.Infinite := by
  let chain : Nat → GTerm := fun n => if odd then .app (.sym "mark") (evenChain n) else evenChain n
  apply Set.infinite_of_injective_forall_mem (f := chain)
  · intro n m he
    have hsize := congrArg Term.size he
    cases odd <;> simp [chain, Term.size, evenChain_size] at hsize <;> omega
  · intro n
    change (parity odd).accepts (chain n) = true
    have even := evenChain_run n odd
    cases odd
    · change (parity false).accepting ((parity false).run (evenChain n)) = true
      rw [even]
      rfl
    · change (parity true).accepting
        (Bool.xor ((parity true).symbol "mark") ((parity true).run (evenChain n))) = true
      rw [even]
      decide

/-- The synchronized product refutes the infinite even/odd intersection
using finitely many reachable pairs of automaton states. -/
theorem parity_intersection_empty : ((parity false).intersection (parity true)).isEmpty = true := by
  decide

theorem parity_pair_attempts :
    let product := (parity false).intersection (parity true)
    product.applicationAttempts 4 (Table.initial product.transfer product.seeds) = 4 := by
  decide

private def replaceInputAndSelectRight : ConstructorMap where
  tracked := {"input"}
  replace _ := .sym "p"
  application := .var true

#guard (rootSymbol "p").complement.accepts (.sym "untracked")
#guard ((rootSymbol "p").union (rootSymbol "q")).accepts (.sym "q")
#guard ((rootSymbol "p").intersection (rootSymbol "q")).isEmpty
#guard !(rootSymbol "p").includedIn (rootSymbol "q")
#guard (rootSymbol "p").includedIn ((rootSymbol "p").union (rootSymbol "q"))
#guard ((rootSymbol "p").inverse replaceInputAndSelectRight).accepts (.sym "input")
#guard !((rootSymbol "p").inverse replaceInputAndSelectRight).accepts (.sym "untracked")
#guard ((rootSymbol "p").inverse replaceInputAndSelectRight).accepts
  (.app (.sym "untracked") (.sym "input"))
#guard !((rootSymbol "p").inverse replaceInputAndSelectRight).accepts
  (.app (.sym "input") (.sym "untracked"))

private def applications : Vector (Vector (Fin 2) 2) 2 := #v[#v[0, 1], #v[1, 0]]
private def accepting : Vector Bool 2 := #v[false, true]

#guard (DenseRows.check [("mark", 1)] 0 applications accepting).isSome
#guard !(DenseRows.check [("mark", 1), ("mark", 0)] 0 applications accepting).isSome
#guard ((DenseRows.check [("mark", 1)] 0 applications accepting).map
  (fun rows => rows.automaton.accepts (.app (.sym "outside") (.sym "mark")))) == some true

end Examples

end RwLog.Optimized.TreeAutomata
