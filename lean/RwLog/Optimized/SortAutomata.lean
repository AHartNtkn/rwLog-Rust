import RwLog.Optimized.TreeAutomata
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Bottom-up automata for explicit recursive sorts

The left application spine retains its root and arity. A state also records
which declared argument requirements hold so far. Case selection uses only
the root and arity, preserving the source's first-match semantics even
when the selected argument requirements fail.
-/

namespace RwLog.Optimized.SortAutomata

open TreeAutomata (Automaton)

abbrev Case := Sym × List (Option Name)

def catalogue (sorts : Sorts) : Finset Case :=
  (sorts.flatMap fun entry => entry.2.cases).toFinset

def roots (sorts : Sorts) : Finset Sym :=
  (catalogue sorts).image Prod.fst

def maxArity (sorts : Sorts) : Nat :=
  (catalogue sorts).sup fun row => row.2.length

theorem case_arity_le {sorts : Sorts} {row : Case} (h : row ∈ catalogue sorts) :
    row.2.length ≤ maxArity sorts :=
  Finset.le_sup (f := fun c : Case => c.2.length) h

abbrev Root (sorts : Sorts) := {f : Sym // f ∈ roots sorts}
abbrev Row (sorts : Sorts) := {row : Case // row ∈ catalogue sorts}
abbrev State (sorts : Sorts) :=
  Option (Root sorts) × (Fin (maxArity sorts + 2) × Finset (Row sorts))

private def subtypeDecEq {α : Type} [DecidableEq α] (p : α → Prop) : DecidableEq {a // p a} :=
  fun a b => if h : a.val = b.val then isTrue (Subtype.ext h)
    else isFalse (fun he => h (congrArg Subtype.val he))

instance (sorts : Sorts) : DecidableEq (State sorts) := by
  letI : DecidableEq (Root sorts) := subtypeDecEq _
  letI : DecidableEq (Row sorts) := subtypeDecEq _
  unfold State
  infer_instance

def stateCount (sorts : Sorts) : Nat :=
  ((roots sorts).card + 1) * (maxArity sorts + 2) * 2 ^ (catalogue sorts).card

theorem stateCount_eq (sorts : Sorts) : Fintype.card (State sorts) = stateCount sorts := by
  simp [State, Root, Row, stateCount, Fintype.card_prod, Fintype.card_option,
    Fintype.card_finset, Fintype.card_coe, Nat.mul_assoc]

def headClass (sorts : Sorts) (f : Sym) : Option (Root sorts) :=
  if h : f ∈ roots sorts then some ⟨f, h⟩ else none

def boundedArity (sorts : Sorts) (arity : Nat) : Fin (maxArity sorts + 2) :=
  ⟨min arity (maxArity sorts + 1), (Nat.min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

def initial (sorts : Sorts) (head : Option (Root sorts)) : State sorts :=
  (head, boundedArity sorts 0, Finset.univ)

def passed (sorts : Sorts) (state : State sorts) (row : Case) : Bool :=
  decide (∃ r ∈ state.2.2, r.val = row)

def selected (sorts : Sorts) (state : State sorts) (sort : Name) : Option Case := do
  let declaration ← sorts.lookup sort
  let head ← state.1
  let requirements ← declaration.caseOf head.val state.2.1.val
  some (head.val, requirements)

def readSort (sorts : Sorts) (state : State sorts) (sort : Name) : Bool :=
  ((selected sorts state sort).map (passed sorts state)).getD false

def readArgument (sorts : Sorts) (right : State sorts) (row : Case) (arity : Nat) : Bool :=
  match row.2[arity]? with
  | some (some sort) => readSort sorts right sort
  | none | some none => true

def apply (sorts : Sorts) (left right : State sorts) : State sorts :=
  (left.1, boundedArity sorts (left.2.1.val + 1),
    left.2.2.filter fun row => readArgument sorts right row.val left.2.1.val = true)

def automaton (sorts : Sorts) (sort : Name) : Automaton (State sorts) where
  tracked := roots sorts
  atom := initial sorts
  apply := apply sorts
  accepting := fun state => readSort sorts state sort

def explicit (sorts : Sorts) : Bool :=
  sorts.all fun entry => entry.2.rest.isNone

def Explicit (sorts : Sorts) : Prop :=
  ∀ sort declaration, sorts.lookup sort = some declaration → declaration.rest = none

private theorem lookup_mem {sorts : Sorts} {sort : Name} {declaration : SortDef}
    (h : sorts.lookup sort = some declaration) : (sort, declaration) ∈ sorts := by
  induction sorts with
  | nil => simp at h
  | cons entry tail ih =>
    obtain ⟨key, value⟩ := entry
    by_cases he : sort = key
    · subst key
      simp at h
      subst value
      exact List.mem_cons_self
    · have hb : (sort == key) = false := beq_eq_false_iff_ne.mpr he
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, hb] using h))

theorem explicit_sound {sorts : Sorts} (h : explicit sorts = true) : Explicit sorts := by
  intro sort declaration hd
  have he := List.all_eq_true.mp h (sort, declaration) (lookup_mem hd)
  simpa using he

private theorem caseOf_mem {sorts : Sorts} {sort : Name} {declaration : SortDef}
    {head : Sym} {arity : Nat} {requirements : List (Option Name)}
    (hd : sorts.lookup sort = some declaration)
    (hc : declaration.caseOf head arity = some requirements) :
    (head, requirements) ∈ catalogue sorts ∧ requirements.length = arity := by
  unfold SortDef.caseOf at hc
  cases hf : declaration.cases.find? (fun c => decide (c.1 = head ∧ c.2.length = arity)) with
  | none =>
    rw [hf] at hc
    cases hc
  | some row =>
    have htest : decide (row.1 = head ∧ row.2.length = arity) = true :=
      List.find?_some (p := fun c : Case => decide (c.1 = head ∧ c.2.length = arity)) hf
    have hshape := of_decide_eq_true htest
    have hrow := List.mem_of_find?_eq_some hf
    rw [hf] at hc
    change some row.2 = some requirements at hc
    have hreq := Option.some.inj hc
    have he : row = (head, requirements) := Prod.ext hshape.1 hreq
    subst row
    refine ⟨?_, hshape.2⟩
    rw [catalogue, List.mem_toFinset, List.mem_flatMap]
    exact ⟨(sort, declaration), lookup_mem hd, hrow⟩

private theorem caseOf_none_large {sorts : Sorts} {sort : Name} {declaration : SortDef}
    (hd : sorts.lookup sort = some declaration) (head : Sym) {arity : Nat}
    (h : maxArity sorts < arity) : declaration.caseOf head arity = none := by
  cases hc : declaration.caseOf head arity with
  | none => rfl
  | some requirements =>
    obtain ⟨hm, hlen⟩ := caseOf_mem hd hc
    have bound := case_arity_le hm
    rw [hlen] at bound
    exact (Nat.not_lt_of_ge bound h).elim

def PrefixOK (sorts : Sorts) (requirements : List (Option Name)) (args : List GTerm) : Prop :=
  ∀ (i : Nat) (sort : Name) (value : GTerm),
    requirements[i]? = some (some sort) → args[i]? = some value → sorts.Mem sort value

def ArgumentOK (sorts : Sorts) (requirements : List (Option Name)) (i : Nat) (value : GTerm) : Prop :=
  ∀ sort, requirements[i]? = some (some sort) → sorts.Mem sort value

private theorem prefix_empty (sorts : Sorts) (requirements : List (Option Name)) :
    PrefixOK sorts requirements [] := by simp [PrefixOK]

theorem prefix_append (sorts : Sorts) (requirements : List (Option Name)) (args : List GTerm)
    (value : GTerm) :
    PrefixOK sorts requirements (args ++ [value]) ↔
      PrefixOK sorts requirements args ∧ ArgumentOK sorts requirements args.length value := by
  constructor
  · intro whole
    refine ⟨?_, ?_⟩
    · intro i sort term hreq harg
      have hidx := (List.getElem?_eq_some_iff.mp harg).1
      exact whole i sort term hreq ((List.getElem?_append_left hidx).trans harg)
    · intro sort hreq
      apply whole args.length sort value hreq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
  · rintro ⟨prior, last⟩ i sort term hreq harg
    by_cases hi : i < args.length
    · exact prior i sort term hreq ((List.getElem?_append_left hi).symm.trans harg)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi), List.getElem?_singleton] at harg
      split at harg
      · rename_i he
        have hi : i = args.length := by omega
        subst i
        obtain rfl := Option.some.inj harg
        exact last sort hreq
      · cases harg

private theorem mem_explicit_iff {sorts : Sorts} (he : Explicit sorts) (sort : Name)
    (term : GTerm) (head : Sym) (args : List GTerm) (hs : term.spine = some (head, args)) :
    sorts.Mem sort term ↔ ∃ declaration requirements,
      sorts.lookup sort = some declaration ∧ declaration.caseOf head args.length = some requirements ∧
        PrefixOK sorts requirements args := by
  constructor
  · intro hm
    cases hm with
    | case hd hsp hcase hargs =>
      rw [hs] at hsp
      cases hsp
      exact ⟨_, _, hd, hcase, hargs⟩
    | rest hd _ _ hrest _ _ =>
      rw [he _ _ hd] at hrest
      cases hrest
  · rintro ⟨declaration, requirements, hd, hcase, hargs⟩
    exact .case hd hs hcase hargs

/-- The state semantics names the exact source spine and the constraints
already imposed by its present arguments. -/
structure StateAt (sorts : Sorts) (state : State sorts) (head : Sym) (args : List GTerm) : Prop where
  root : state.1 = headClass sorts head
  arity : state.2.1.val = min args.length (maxArity sorts + 1)
  arguments : ∀ row ∈ catalogue sorts, passed sorts state row = true ↔ PrefixOK sorts row.2 args

def sourceCase (sorts : Sorts) (sort : Name) (head : Sym) (arity : Nat) : Option Case := do
  let declaration ← sorts.lookup sort
  let requirements ← declaration.caseOf head arity
  some (head, requirements)

theorem selected_exact {sorts : Sorts} {state : State sorts} {head : Sym} {args : List GTerm}
    (h : StateAt sorts state head args) (sort : Name) :
    selected sorts state sort = sourceCase sorts sort head args.length := by
  cases hd : sorts.lookup sort with
  | none => simp [selected, sourceCase, hd]
  | some declaration =>
    by_cases hf : head ∈ roots sorts
    · have hroot : state.1 = some ⟨head, hf⟩ := by
        simpa [headClass, hf] using h.root
      by_cases ha : args.length ≤ maxArity sorts + 1
      · have hlen : state.2.1.val = args.length := h.arity.trans (Nat.min_eq_left ha)
        simp [selected, sourceCase, hd, hroot, hlen]
      · have hlen : state.2.1.val = maxArity sorts + 1 :=
          h.arity.trans (Nat.min_eq_right (by omega))
        have hstored := caseOf_none_large hd head (Nat.lt_succ_self _)
        have hactual := caseOf_none_large hd head (arity := args.length) (by omega)
        simp [selected, sourceCase, hd, hroot, hlen, hstored, hactual]
    · have hroot : state.1 = none := by simpa [headClass, hf] using h.root
      have hc : declaration.caseOf head args.length = none := by
        cases hc : declaration.caseOf head args.length with
        | none => rfl
        | some requirements =>
          have hm := (caseOf_mem hd hc).1
          exact (hf (Finset.mem_image.mpr ⟨(head, requirements), hm, rfl⟩)).elim
      simp [selected, sourceCase, hd, hroot, hc]

theorem readSort_exact {sorts : Sorts} (he : Explicit sorts) {state : State sorts}
    {head : Sym} {args : List GTerm} (h : StateAt sorts state head args)
    (sort : Name) (term : GTerm) (ht : term.spine = some (head, args)) :
    readSort sorts state sort = true ↔ sorts.Mem sort term := by
  rw [readSort, selected_exact h, mem_explicit_iff he sort term head args ht]
  cases hd : sorts.lookup sort with
  | none => simp [sourceCase, hd]
  | some declaration =>
    cases hc : declaration.caseOf head args.length with
    | none => simp [sourceCase, hd, hc]
    | some requirements =>
      have hm := (caseOf_mem hd hc).1
      have hpassed := h.arguments _ hm
      simpa [sourceCase, hd, hc] using hpassed

private theorem readArgument_exact {sorts : Sorts} (he : Explicit sorts) {right : State sorts}
    {head : Sym} {args : List GTerm} (h : StateAt sorts right head args)
    (term : GTerm) (ht : term.spine = some (head, args)) {row : Case}
    (hm : row ∈ catalogue sorts) (i : Nat) :
    readArgument sorts right row (min i (maxArity sorts + 1)) = true ↔
      ArgumentOK sorts row.2 i term := by
  have hs : row.2[min i (maxArity sorts + 1)]? = row.2[i]? := by
    by_cases hi : i ≤ maxArity sorts + 1
    · rw [Nat.min_eq_left hi]
    · have hm := case_arity_le hm
      rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
  unfold readArgument
  rw [hs]
  cases hh : row.2[i]? with
  | none => simp [ArgumentOK, hh]
  | some requirement =>
    cases requirement with
    | none => simp [ArgumentOK, hh]
    | some sort => simpa [ArgumentOK, hh] using readSort_exact he h sort term ht

private theorem passed_initial (sorts : Sorts) (head : Option (Root sorts)) {row : Case}
    (hm : row ∈ catalogue sorts) : passed sorts (initial sorts head) row = true := by
  exact decide_eq_true ⟨⟨row, hm⟩, Finset.mem_univ _, rfl⟩

private theorem passed_apply (sorts : Sorts) (left right : State sorts) (row : Case) :
    passed sorts (apply sorts left right) row = true ↔ passed sorts left row = true ∧
      readArgument sorts right row left.2.1.val = true := by
  simp only [passed, decide_eq_true_eq, apply, Finset.mem_filter]
  constructor
  · rintro ⟨entry, ⟨hleft, hright⟩, rfl⟩
    exact ⟨⟨entry, hleft, rfl⟩, hright⟩
  · rintro ⟨⟨entry, hleft, rfl⟩, hright⟩
    exact ⟨entry, ⟨hleft, hright⟩, rfl⟩

private theorem initial_at (sorts : Sorts) (head : Sym) :
    StateAt sorts (initial sorts (headClass sorts head)) head [] := by
  refine ⟨rfl, rfl, ?_⟩
  intro row hm
  exact ⟨fun _ => prefix_empty sorts row.2, fun _ => passed_initial sorts _ hm⟩

private theorem bump_min (i cap : Nat) : min (min i cap + 1) cap = min (i + 1) cap := by
  by_cases hi : i ≤ cap
  · rw [Nat.min_eq_left hi]
  · have h1 : cap ≤ i := by omega
    have h2 : cap ≤ i + 1 := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right (Nat.le_succ _), Nat.min_eq_right h2]

private theorem apply_at {sorts : Sorts} (he : Explicit sorts) {left right : State sorts}
    {head rightHead : Sym} {args rightArgs : List GTerm} (hl : StateAt sorts left head args)
    (hr : StateAt sorts right rightHead rightArgs) (term : GTerm)
    (ht : term.spine = some (rightHead, rightArgs)) :
    StateAt sorts (apply sorts left right) head (args ++ [term]) := by
  refine ⟨hl.root, ?_, ?_⟩
  · change min (left.2.1.val + 1) (maxArity sorts + 1) = min (args ++ [term]).length _
    rw [hl.arity, List.length_append, List.length_singleton, bump_min]
  · intro row hm
    rw [passed_apply, hl.arguments row hm, hl.arity,
      readArgument_exact he hr term ht hm, prefix_append]

/-- The ground spine follows the same left-associated application rule as
the trusted parser's partial spine operation. -/
def groundSpine : GTerm → Sym × List GTerm
  | .var impossible => nomatch impossible
  | .sym head => (head, [])
  | .app left right => ((groundSpine left).1, (groundSpine left).2 ++ [right])

theorem groundSpine_eq (term : GTerm) : term.spine = some (groundSpine term) := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => rfl
  | app left right ih _ => simp [Term.spine, groundSpine, ih]

theorem run_at {sorts : Sorts} (he : Explicit sorts) (sort : Name) (term : GTerm) :
    StateAt sorts ((automaton sorts sort).run term) (groundSpine term).1 (groundSpine term).2 := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => exact initial_at sorts head
  | app left right hl hr => exact apply_at he hl hr right (groundSpine_eq right)

theorem accepts_exact {sorts : Sorts} (he : Explicit sorts) (sort : Name) (term : GTerm) :
    (automaton sorts sort).accepts term = true ↔ sorts.Mem sort term :=
  readSort_exact he (run_at he sort term) sort term (groundSpine_eq term)

/-- Decline unsupported defaults or a finite carrier larger than the
supplied cap before constructing the automaton. -/
def tryCompile (sorts : Sorts) (sort : Name) (stateCap : Nat) : Option (Automaton (State sorts)) :=
  if explicit sorts && decide (stateCount sorts ≤ stateCap) then some (automaton sorts sort) else none

theorem tryCompile_spec {sorts : Sorts} {sort : Name} {stateCap : Nat}
    {machine : Automaton (State sorts)} (h : tryCompile sorts sort stateCap = some machine) :
    Fintype.card (State sorts) ≤ stateCap ∧ ∀ term, machine.accepts term = true ↔ sorts.Mem sort term := by
  unfold tryCompile at h
  split at h
  · rename_i hs
    obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp hs
    obtain rfl := Option.some.inj h.symm
    exact ⟨by rw [stateCount_eq]; exact of_decide_eq_true hc, accepts_exact (explicit_sound he) sort⟩
  · cases h

def tryEmpty (sorts : Sorts) (sort : Name) (stateCap : Nat) : Option Bool :=
  (tryCompile sorts sort stateCap).map fun machine => machine.isEmpty

theorem tryEmpty_spec {sorts : Sorts} {sort : Name} {stateCap : Nat} {empty : Bool}
    (h : tryEmpty sorts sort stateCap = some empty) :
    empty = true ↔ ∀ term, ¬ sorts.Mem sort term := by
  unfold tryEmpty at h
  cases hc : tryCompile sorts sort stateCap with
  | none => simp [hc] at h
  | some machine =>
    obtain ⟨_, exactness⟩ := tryCompile_spec hc
    simp only [hc, Option.map_some, Option.some.injEq] at h
    rw [← h, machine.isEmpty_iff]
    exact forall_congr' fun term => by
      rw [← exactness term]
      cases machine.accepts term <;> simp

theorem undeclared_empty {sorts : Sorts} {sort : Name} (h : sorts.lookup sort = none) :
    (automaton sorts sort).isEmpty = true := by
  rw [(automaton sorts sort).isEmpty_iff]
  intro term
  simp [Automaton.accepts, automaton, readSort, selected, h]

namespace Examples

private def fixture : Sorts :=
  [("tree", ⟨[("a", []), ("pair", [some "tree", some "tree"]),
    ("triple", [some "tree", some "tree", none])], none⟩),
   ("first", ⟨[("pair", [some "missing", none]), ("pair", [none, none])], none⟩),
   ("tree", ⟨[("outside", [])], none⟩)]

private def leaf : GTerm := .sym "a"
private def pair : GTerm := Term.mk "pair" [leaf, leaf]

#guard (automaton fixture "tree").accepts leaf
#guard (automaton fixture "tree").accepts pair
#guard (automaton fixture "tree").accepts (Term.mk "triple" [pair, leaf, .sym "outside"])
#guard !(automaton fixture "tree").accepts (.app (.sym "pair") (.app leaf leaf))
#guard !(automaton fixture "tree").accepts (Term.mk "triple" [leaf, leaf, leaf, leaf])
#guard !(automaton fixture "tree").accepts (.sym "outside")
#guard !(automaton fixture "first").accepts pair
#guard !(automaton fixture "missing").accepts leaf
#guard (tryCompile fixture "tree" (stateCount fixture)).isSome
#guard !(tryCompile fixture "tree" (stateCount fixture - 1)).isSome
#guard tryEmpty [] "missing" 2 == some true

private def cycle : Sorts := [("loop", ⟨[("s", [some "loop"])], none⟩)]

/-- A recursive declaration with no accepting leaf is empty. -/
theorem unseeded_cycle_empty : tryEmpty cycle "loop" (stateCount cycle) = some true := by decide

end Examples

end RwLog.Optimized.SortAutomata
