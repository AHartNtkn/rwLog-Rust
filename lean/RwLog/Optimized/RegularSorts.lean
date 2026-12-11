import RwLog.Optimized.SortWellFormed

/-!
# Bottom-up automata for source sorts with defaults

Explicit cases keep their order. The automaton tracks the roots and arities
needed by both explicit cases and default exclusions. A separate summary
records common child sorts holding throughout the argument spine.
-/

namespace RwLog.Optimized.RegularSorts

open TreeAutomata (Automaton)
open SortAutomata (Case PrefixOK ArgumentOK catalogue prefix_append groundSpine groundSpine_eq)

def exclusions (sorts : Sorts) : Finset (Sym × Nat) :=
  (sorts.flatMap fun declaration => (declaration.2.rest.map Prod.fst).getD []).toFinset

def childSorts (sorts : Sorts) : Finset Name :=
  (sorts.filterMap fun declaration => declaration.2.rest.bind Prod.snd).toFinset

def roots (sorts : Sorts) : Finset Sym :=
  SortAutomata.roots sorts ∪ (exclusions sorts).image Prod.fst

def maxArity (sorts : Sorts) : Nat :=
  max (SortAutomata.maxArity sorts) ((exclusions sorts).sup Prod.snd)

abbrev Root (sorts : Sorts) := {name : Sym // name ∈ roots sorts}
abbrev Row (sorts : Sorts) := {row : Case // row ∈ catalogue sorts}
abbrev ChildSort (sorts : Sorts) := {sort : Name // sort ∈ childSorts sorts}
abbrev State (sorts : Sorts) :=
  Option (Root sorts) × (Fin (maxArity sorts + 2) × (Finset (Row sorts) × Finset (ChildSort sorts)))

private def subtypeDecEq {α : Type} [DecidableEq α] (p : α → Prop) : DecidableEq {a // p a} :=
  fun a b => if h : a.val = b.val then isTrue (Subtype.ext h)
    else isFalse (fun he => h (congrArg Subtype.val he))

instance (sorts : Sorts) : DecidableEq (State sorts) := by
  letI : DecidableEq (Root sorts) := subtypeDecEq _
  letI : DecidableEq (Row sorts) := subtypeDecEq _
  letI : DecidableEq (ChildSort sorts) := subtypeDecEq _
  unfold State
  infer_instance

def stateCount (sorts : Sorts) : Nat :=
  ((roots sorts).card + 1) * (maxArity sorts + 2) *
    2 ^ (catalogue sorts).card * 2 ^ (childSorts sorts).card

theorem stateCount_eq (sorts : Sorts) : Fintype.card (State sorts) = stateCount sorts := by
  simp [State, Root, Row, ChildSort, stateCount, Fintype.card_prod, Fintype.card_option,
    Fintype.card_finset, Fintype.card_coe, Nat.mul_assoc]

def headClass (sorts : Sorts) (name : Sym) : Option (Root sorts) :=
  if h : name ∈ roots sorts then some ⟨name, h⟩ else none

def boundedArity (sorts : Sorts) (arity : Nat) : Fin (maxArity sorts + 2) :=
  ⟨min arity (maxArity sorts + 1), (Nat.min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

def initial (sorts : Sorts) (head : Option (Root sorts)) : State sorts :=
  (head, boundedArity sorts 0, Finset.univ, Finset.univ)

def passed (sorts : Sorts) (state : State sorts) (row : Case) : Bool :=
  decide (∃ r ∈ state.2.2.1, r.val = row)

def allChildren (sorts : Sorts) (state : State sorts) (name : Name) : Bool :=
  decide (∃ child ∈ state.2.2.2, child.val = name)

def selected (sorts : Sorts) (state : State sorts) (declaration : SortDef) : Option Case := do
  let head ← state.1
  let requirements ← declaration.caseOf head.val state.2.1.val
  some (head.val, requirements)

def allowed (sorts : Sorts) (state : State sorts) (excluded : List (Sym × Nat)) : Bool :=
  match state.1 with
  | none => true
  | some head => decide ((head.val, state.2.1.val) ∉ excluded)

def readSort (sorts : Sorts) (state : State sorts) (name : Name) : Bool :=
  match sorts.lookup name with
  | none => false
  | some declaration =>
    match selected sorts state declaration with
    | some row => passed sorts state row
    | none =>
      match declaration.rest with
      | none => false
      | some (excluded, common) =>
        allowed sorts state excluded && (common.map (allChildren sorts state)).getD true

def readArgument (sorts : Sorts) (right : State sorts) (row : Case) (arity : Nat) : Bool :=
  match row.2[arity]? with
  | some (some sort) => readSort sorts right sort
  | none | some none => true

def apply (sorts : Sorts) (left right : State sorts) : State sorts :=
  (left.1, boundedArity sorts (left.2.1.val + 1),
    left.2.2.1.filter fun row => readArgument sorts right row.val left.2.1.val = true,
    left.2.2.2.filter fun child => readSort sorts right child.val = true)

def automaton (sorts : Sorts) (name : Name) : Automaton (State sorts) where
  tracked := roots sorts
  atom := initial sorts
  apply := apply sorts
  accepting := fun state => readSort sorts state name

structure StateAt (sorts : Sorts) (state : State sorts) (head : Sym) (args : List GTerm) : Prop where
  root : state.1 = headClass sorts head
  arity : state.2.1.val = min args.length (maxArity sorts + 1)
  arguments : ∀ row ∈ catalogue sorts, passed sorts state row = true ↔ PrefixOK sorts row.2 args
  uniform : ∀ name ∈ childSorts sorts, allChildren sorts state name = true ↔
    ∀ term ∈ args, sorts.Mem name term

private theorem lookup_member {sorts : Sorts} {name : Name} {declaration : SortDef}
    (h : sorts.lookup name = some declaration) : (name, declaration) ∈ sorts := by
  obtain ⟨left, right, hl, _⟩ := List.lookup_eq_some_iff.mp h
  rw [hl]
  exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem case_mem {sorts : Sorts} {name : Name} {declaration : SortDef} {head : Sym}
    {arity : Nat} {req : List (Option Name)} (hd : sorts.lookup name = some declaration)
    (hc : declaration.caseOf head arity = some req) :
    (head, req) ∈ catalogue sorts ∧ req.length = arity := by
  unfold SortDef.caseOf at hc
  cases hf : declaration.cases.find? (fun c => decide (c.1 = head ∧ c.2.length = arity)) with
  | none => rw [hf] at hc; cases hc
  | some row =>
    have htest : decide (row.1 = head ∧ row.2.length = arity) = true :=
      List.find?_some (p := fun c : Case => decide (c.1 = head ∧ c.2.length = arity)) hf
    obtain ⟨hr, hlen⟩ := of_decide_eq_true htest
    have hm := List.mem_of_find?_eq_some hf
    rw [hf] at hc
    have hreq : row.2 = req := Option.some.inj hc
    have he : row = (head, req) := Prod.ext hr hreq
    subst row
    exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(name, declaration), lookup_member hd, hm⟩),
      hlen⟩

private theorem excluded_member {sorts : Sorts} {name : Name} {declaration : SortDef}
    {keys : List (Sym × Nat)} {common : Option Name} (hd : sorts.lookup name = some declaration)
    (hr : declaration.rest = some (keys, common)) {key : Sym × Nat} (hk : key ∈ keys) :
    key ∈ exclusions sorts := by
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨(name, declaration), lookup_member hd, by simpa [hr] using hk⟩

private theorem child_member {sorts : Sorts} {name : Name} {declaration : SortDef}
    {keys : List (Sym × Nat)} {child : Name} (hd : sorts.lookup name = some declaration)
    (hr : declaration.rest = some (keys, some child)) :
    child ∈ childSorts sorts := by
  apply List.mem_toFinset.mpr
  exact List.mem_filterMap.mpr ⟨(name, declaration), lookup_member hd, by simp [hr]⟩

private theorem case_none_large {sorts : Sorts} {name : Name} {declaration : SortDef} {arity : Nat}
    (hd : sorts.lookup name = some declaration) (head : Sym) (h : maxArity sorts < arity) :
    declaration.caseOf head arity = none := by
  cases hc : declaration.caseOf head arity with
  | none => rfl
  | some req =>
    obtain ⟨hm, he⟩ := case_mem hd hc
    have hb : req.length ≤ maxArity sorts :=
      (SortAutomata.case_arity_le hm).trans (le_max_left _ _)
    rw [he] at hb
    exact (Nat.not_lt_of_ge hb h).elim

theorem selection_exact {sorts : Sorts} {state : State sorts} {head : Sym} {args : List GTerm}
    (h : StateAt sorts state head args) {name : Name} {declaration : SortDef}
    (hd : sorts.lookup name = some declaration) :
    selected sorts state declaration = (declaration.caseOf head args.length).map
      (fun requirements => (head, requirements)) := by
  by_cases hf : head ∈ roots sorts
  · have hroot : state.1 = some ⟨head, hf⟩ := by simpa [headClass, hf] using h.root
    by_cases ha : args.length ≤ maxArity sorts + 1
    · have hlen := h.arity.trans (Nat.min_eq_left ha)
      cases hc : declaration.caseOf head args.length <;> simp [selected, hroot, hlen, hc]
    · have hlen := h.arity.trans (Nat.min_eq_right (by omega))
      have hstored := case_none_large hd head (Nat.lt_succ_self _)
      have hactual := case_none_large hd head (arity := args.length) (by omega)
      simp [selected, hroot, hlen, hstored, hactual]
  · have hroot : state.1 = none := by simpa [headClass, hf] using h.root
    have hc : declaration.caseOf head args.length = none := by
      cases hc : declaration.caseOf head args.length with
      | none => rfl
      | some req =>
        have hm := (case_mem hd hc).1
        exact (hf (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(head, req), hm, rfl⟩))).elim
    simp [selected, hroot, hc]

theorem allowed_exact {sorts : Sorts} {state : State sorts} {head : Sym} {args : List GTerm}
    (h : StateAt sorts state head args) {name : Name} {declaration : SortDef}
    {keys : List (Sym × Nat)} {common : Option Name} (hd : sorts.lookup name = some declaration)
    (hr : declaration.rest = some (keys, common)) :
    allowed sorts state keys = true ↔ (head, args.length) ∉ keys := by
  by_cases hf : head ∈ roots sorts
  · have hroot : state.1 = some ⟨head, hf⟩ := by simpa [headClass, hf] using h.root
    by_cases ha : args.length ≤ maxArity sorts + 1
    · have hlen := h.arity.trans (Nat.min_eq_left ha)
      simp [allowed, hroot, hlen]
    · have hlen := h.arity.trans (Nat.min_eq_right (by omega))
      have larger : ∀ arity, maxArity sorts < arity → (head, arity) ∉ keys := by
        intro arity hg hm
        have bound : arity ≤ maxArity sorts :=
          (Finset.le_sup (f := Prod.snd) (excluded_member hd hr hm)).trans (le_max_right _ _)
        omega
      simp [allowed, hroot, hlen, larger _ (Nat.lt_succ_self _), larger args.length (by omega)]
  · have hroot : state.1 = none := by simpa [headClass, hf] using h.root
    have he : (head, args.length) ∉ keys := by
      intro hm
      exact hf (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(head, args.length), excluded_member hd hr hm, rfl⟩))
    simp [allowed, hroot, he]

private def commonOK (sorts : Sorts) (args : List GTerm) (common : Option Name) : Prop :=
  ∀ name term, common = some name → term ∈ args → sorts.Mem name term

private def sourceAllowed (sorts : Sorts) (head : Sym) (args : List GTerm) (decl : SortDef) : Prop :=
  match decl.caseOf head args.length with
  | some req => PrefixOK sorts req args
  | none =>
    match decl.rest with
    | none => False
    | some (keys, common) => (head, args.length) ∉ keys ∧ commonOK sorts args common

private theorem sourceAllowed_iff {sorts : Sorts} {term : GTerm} {head : Sym} {args : List GTerm}
    (ht : term.spine = some (head, args)) (name : Name) :
    sorts.Mem name term ↔ (sorts.lookup name).elim False (sourceAllowed sorts head args) := by
  constructor
  · intro hm
    cases hm with
    | case hd hsp hc ha =>
      rw [ht] at hsp
      cases hsp
      simpa [hd, sourceAllowed, hc, PrefixOK] using ha
    | rest hd hsp hc hr hdne hargs =>
      rw [ht] at hsp
      cases hsp
      simpa [hd, sourceAllowed, hc, hr, commonOK] using And.intro hdne hargs
  · intro allowedAt
    cases hd : sorts.lookup name with
    | none => simp [hd] at allowedAt
    | some declaration =>
      cases hc : declaration.caseOf head args.length with
      | some req =>
        exact .case hd ht hc (by simpa [hd, sourceAllowed, hc, PrefixOK] using allowedAt)
      | none =>
        cases hr : declaration.rest with
        | none => simp [hd, sourceAllowed, hc, hr] at allowedAt
        | some rest =>
          obtain ⟨keys, common⟩ := rest
          obtain ⟨hdne, hargs⟩ : (head, args.length) ∉ keys ∧ commonOK sorts args common :=
            by simpa [hd, sourceAllowed, hc, hr] using allowedAt
          exact .rest hd ht hc hr hdne hargs

theorem readSort_exact {sorts : Sorts} {state : State sorts} {head : Sym} {args : List GTerm}
    (h : StateAt sorts state head args) (name : Name) (term : GTerm)
    (ht : term.spine = some (head, args)) :
    readSort sorts state name = true ↔ sorts.Mem name term := by
  rw [sourceAllowed_iff ht]
  cases hd : sorts.lookup name with
  | none => simp [readSort, hd]
  | some decl =>
    simp only [readSort, hd, Option.elim_some, selection_exact h hd, sourceAllowed]
    cases hc : decl.caseOf head args.length with
    | some req =>
      exact h.arguments _ (case_mem hd hc).1
    | none =>
      cases hr : decl.rest with
      | none => simp
      | some rest =>
        obtain ⟨keys, common⟩ := rest
        have ha := allowed_exact h hd hr
        cases common with
        | none =>
          change (allowed sorts state keys && true) = true ↔ _
          simp [ha, commonOK]
        | some child =>
          have hc := h.uniform child (child_member hd hr)
          change (allowed sorts state keys && allChildren sorts state child) = true ↔ _
          have he : (∀ term ∈ args, sorts.Mem child term) ↔ commonOK sorts args (some child) := by
            constructor
            · intro all name term he member
              exact (Option.some.inj he) ▸ all term member
            · intro all term member
              exact all child term rfl member
          rw [Bool.and_eq_true, ha, hc, he]

private theorem argument_exact {sorts : Sorts} {state : State sorts} {head : Sym} {args : List GTerm}
    (h : StateAt sorts state head args) {value : GTerm} (hv : value.spine = some (head, args))
    {row : Case} (hm : row ∈ catalogue sorts) (i : Nat) :
    readArgument sorts state row (min i (maxArity sorts + 1)) = true ↔
      ArgumentOK sorts row.2 i value := by
  have same : row.2[min i (maxArity sorts + 1)]? = row.2[i]? := by
    by_cases hi : i ≤ maxArity sorts + 1
    · rw [Nat.min_eq_left hi]
    · have hb : row.2.length ≤ maxArity sorts :=
        (SortAutomata.case_arity_le hm).trans (le_max_left _ _)
      rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
  unfold readArgument
  rw [same]
  cases hr : row.2[i]? with
  | none => simp [ArgumentOK, hr]
  | some optional =>
    cases optional with
    | none => simp [ArgumentOK, hr]
    | some child => simpa [ArgumentOK, hr] using readSort_exact h child value hv

private theorem filter_flag {Key : Type} {valid : Key → Prop} [DecidableEq {key // valid key}]
    (rows : Finset {key // valid key}) (test : Key → Bool) (key : Key) :
    (∃ row ∈ rows.filter (fun row => test row.val = true), row.val = key) ↔
      (∃ row ∈ rows, row.val = key) ∧ test key = true := by
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨row, ⟨hr, ht⟩, rfl⟩
    exact ⟨⟨row, hr, rfl⟩, ht⟩
  · rintro ⟨⟨row, hr, rfl⟩, ht⟩
    exact ⟨row, ⟨hr, ht⟩, rfl⟩

private theorem initial_at (sorts : Sorts) (head : Sym) :
    StateAt sorts (initial sorts (headClass sorts head)) head [] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro row hm
    have hpassed : passed sorts (initial sorts (headClass sorts head)) row = true :=
      decide_eq_true ⟨⟨row, hm⟩, Finset.mem_univ _, rfl⟩
    simp [hpassed, PrefixOK]
  · intro child hm
    have hall : allChildren sorts (initial sorts (headClass sorts head)) child = true :=
      decide_eq_true ⟨⟨child, hm⟩, Finset.mem_univ _, rfl⟩
    simp [hall]

private theorem bump_min (i cap : Nat) : min (min i cap + 1) cap = min (i + 1) cap := by
  by_cases hi : i ≤ cap
  · rw [Nat.min_eq_left hi]
  · have h1 : cap ≤ i := by omega
    have h2 : cap ≤ i + 1 := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right (Nat.le_succ _), Nat.min_eq_right h2]

private theorem append_at {sorts : Sorts} {left right : State sorts}
    {head rightHead : Sym} {args rightArgs : List GTerm}
    (hl : StateAt sorts left head args) (hr : StateAt sorts right rightHead rightArgs)
    (term : GTerm) (ht : term.spine = some (rightHead, rightArgs)) :
    StateAt sorts (apply sorts left right) head (args ++ [term]) := by
  refine ⟨hl.root, ?_, ?_, ?_⟩
  · change min (left.2.1.val + 1) (maxArity sorts + 1) = min (args ++ [term]).length _
    rw [hl.arity, List.length_append, List.length_singleton, bump_min]
  · intro row hm
    have he : passed sorts (apply sorts left right) row = true ↔
        passed sorts left row = true ∧ readArgument sorts right row left.2.1.val = true := by
      simp only [passed, decide_eq_true_eq]
      exact filter_flag _ (fun row => readArgument sorts right row left.2.1.val) row
    rw [he, hl.arguments row hm, hl.arity, argument_exact hr ht hm, prefix_append]
  · intro name hm
    have he : allChildren sorts (apply sorts left right) name = true ↔
        allChildren sorts left name = true ∧ readSort sorts right name = true := by
      simp only [allChildren, apply, decide_eq_true_eq, filter_flag]
    rw [he, hl.uniform name hm, readSort_exact hr name term ht]
    constructor
    · rintro ⟨prior, added⟩ other hother
      rcases List.mem_append.mp hother with member | member
      · exact prior other member
      · rwa [List.mem_singleton.mp member]
    · intro all
      exact ⟨fun other member => all other (List.mem_append_left _ member),
        all term (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem run_at (sorts : Sorts) (name : Name) (term : GTerm) :
    StateAt sorts ((automaton sorts name).run term) (groundSpine term).1 (groundSpine term).2 := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => exact initial_at sorts head
  | app left right hl hr => exact append_at hl hr right (groundSpine_eq right)

theorem accepts_exact (sorts : Sorts) (name : Name) (term : GTerm) :
    (automaton sorts name).accepts term = true ↔ sorts.Mem name term :=
  readSort_exact (run_at sorts name term) name term (groundSpine_eq term)

def tryCompile (sorts : Sorts) (name : Name) (stateCap : Nat) : Option (Automaton (State sorts)) :=
  if stateCount sorts ≤ stateCap then some (automaton sorts name) else none

theorem tryCompile_spec {sorts : Sorts} {name : Name} {stateCap : Nat}
    {machine : Automaton (State sorts)} (h : tryCompile sorts name stateCap = some machine) :
    Fintype.card (State sorts) ≤ stateCap ∧ ∀ term, machine.accepts term = true ↔ sorts.Mem name term := by
  unfold tryCompile at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h.symm
    exact ⟨stateCount_eq sorts ▸ hc, accepts_exact sorts name⟩
  · cases h


def intersection (sorts : Sorts) (names : Finset Name) : Automaton (State sorts) :=
  { automaton sorts "" with
    accepting := fun state => decide (∀ name ∈ names, readSort sorts state name = true) }

theorem intersection_run (sorts : Sorts) (names : Finset Name) (term : GTerm) :
    (intersection sorts names).run term = (automaton sorts "").run term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => rfl
  | app left right hl hr => simp only [Automaton.run, hl, hr]; rfl

theorem intersection_accepts (sorts : Sorts) (names : Finset Name) (term : GTerm) :
    (intersection sorts names).accepts term = true ↔ ∀ name ∈ names, sorts.Mem name term := by
  unfold Automaton.accepts
  rw [intersection_run]
  change decide (∀ name ∈ names, readSort sorts ((automaton sorts "").run term) name = true) = true ↔ _
  rw [decide_eq_true_eq]
  exact forall_congr' fun name => imp_congr_right fun _ =>
    readSort_exact (run_at sorts "" term) name term (groundSpine_eq term)

open TreeAutomata.Cardinality (admissible admissibleFrom admissible_iff)
open SortAutomata (ValidSet declared wellFormed_iff_declared_subsets)

theorem admissible_intersection (sorts : Sorts) (names : Finset Name) :
    admissible (intersection sorts names) = true ↔
      ValidSet {term | ∀ name ∈ names, sorts.Mem name term} := by
  have hlang : (intersection sorts names).language = {term | ∀ name ∈ names, sorts.Mem name term} :=
    Set.ext (intersection_accepts sorts names)
  simpa only [hlang, ValidSet] using admissible_iff (intersection sorts names)

/-- Check the specified condition for arbitrary ordered source declarations
within the supplied finite state and intersection allowances. -/
def tryWellFormed (sorts : Sorts) (stateCap subsetCap : Nat) : Option Bool :=
  if stateCount sorts ≤ stateCap ∧ 2 ^ (declared sorts).card ≤ subsetCap then
    let productive := (automaton sorts "").reachable
    some (decide (∀ keys ∈ (declared sorts).powerset,
      admissibleFrom (intersection sorts keys) productive = true))
  else none

theorem tryWellFormed_spec {sorts : Sorts} {stateCap subsetCap : Nat} {accepted : Bool}
    (h : tryWellFormed sorts stateCap subsetCap = some accepted) :
    Fintype.card (State sorts) ≤ stateCap ∧
      (declared sorts).powerset.card ≤ subsetCap ∧
      (accepted = true ↔ sorts.WellFormed) := by
  unfold tryWellFormed at h
  split at h
  · rename_i hc
    cases h
    rw [stateCount_eq, Finset.card_powerset, decide_eq_true_eq]
    refine ⟨hc.1, hc.2, ?_⟩
    change (∀ keys ∈ (declared sorts).powerset, admissible (intersection sorts keys) = true) ↔ _
    rw [wellFormed_iff_declared_subsets]
    simp only [admissible_intersection]
  · cases h

theorem tryWellFormed_accepts {sorts : Sorts} {stateCap subsetCap : Nat}
    (h : tryWellFormed sorts stateCap subsetCap = some true) : sorts.WellFormed :=
  (tryWellFormed_spec h).2.2.mp rfl

namespace Examples

private def fixture : Sorts :=
  [("tree", ⟨[("leaf", []), ("f", [some "missing"]), ("f", [none])],
    some ([("bad", 0), ("many", 3)], some "tree")⟩)]

private def leaf : GTerm := .sym "leaf"

#guard (automaton fixture "tree").accepts leaf
#guard (automaton fixture "tree").accepts (Term.mk "unknown" [leaf, leaf])
#guard !(automaton fixture "tree").accepts (.sym "bad")
#guard !(automaton fixture "tree").accepts (Term.mk "unknown" [.sym "bad"])
#guard !(automaton fixture "tree").accepts (Term.mk "f" [leaf])
#guard !(automaton fixture "tree").accepts (Term.mk "many" [leaf, leaf, leaf])
#guard (automaton fixture "tree").accepts (Term.mk "many" [leaf, leaf, leaf, leaf])
#guard !(automaton fixture "missing").accepts leaf

private def unrestricted : Sorts :=
  [("all", ⟨[], some ([], none)⟩)]

private def finiteChoice : Sorts :=
  [("choice", ⟨[("a", []), ("b", [])], none⟩)]

#guard tryWellFormed unrestricted (stateCount unrestricted) 2 == some true
#guard tryWellFormed finiteChoice (stateCount finiteChoice) 2 == some false
#guard tryWellFormed unrestricted (stateCount unrestricted) 1 == none

end Examples

end RwLog.Optimized.RegularSorts
