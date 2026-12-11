import RwLog.Optimized.SortDecision
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Inclusion outside finitely many ground exceptions

A source constructor root is a product of independent coordinate languages.
The root decision uses certified zero, singleton or infinite cardinality for
each coordinate. Its sole possible recursive action projects the exceptions
to one infinite coordinate. Ordinary membership and inclusion are supplied
by the language backend and are used through their exact specifications.
-/

namespace RwLog.Optimized.ExceptionInclusion

inductive Cardinality where
  | empty
  | singleton (witness : GTerm)
  | infinite
  deriving DecidableEq, Repr

def Cardinality.Valid (L : Set GTerm) : Cardinality → Prop
  | .empty => L = ∅
  | .singleton t => L = {t}
  | .infinite => L.Infinite

structure Decisions (Domain : Type) where
  language : Domain → Set GTerm
  contains : Domain → GTerm → Bool
  classify : Domain → Cardinality
  includes : Domain → Domain → Bool
  contains_correct : ∀ a t, contains a t = true ↔ t ∈ language a
  classify_correct : ∀ a, (classify a).Valid (language a)
  includes_correct : ∀ a b, includes a b = true ↔ language a ⊆ language b

abbrev Tuple (n : Nat) := Fin n → GTerm

inductive RootAction (n : Nat) where
  | answer (value : Bool)
  | child (coordinate : Fin n)
  deriving DecidableEq, Repr

section Root

variable {Domain : Type}

private def targetContains (ops : Decisions Domain) (b : Option Domain) (t : GTerm) : Bool :=
  match b with
  | none => true
  | some b => ops.contains b t

private def targetIncludes (ops : Decisions Domain) (a : Domain) (b : Option Domain) : Bool :=
  match b with
  | none => true
  | some b => ops.includes a b

def targetLanguage (ops : Decisions Domain) : Option Domain → Set GTerm
  | none => Set.univ
  | some b => ops.language b

@[simp] private theorem targetContains_correct (ops : Decisions Domain) (b : Option Domain) (t : GTerm) :
    targetContains ops b t = true ↔ t ∈ targetLanguage ops b := by
  cases b <;> simp [targetContains, targetLanguage, ops.contains_correct]

@[simp] private theorem targetIncludes_correct (ops : Decisions Domain) (a : Domain) (b : Option Domain) :
    targetIncludes ops a b = true ↔ ops.language a ⊆ targetLanguage ops b := by
  cases b <;> simp [targetIncludes, targetLanguage, ops.includes_correct]

def Source (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain) (t : Tuple n) : Prop :=
  ∀ i, t i ∈ ops.language (a i)

def Target (ops : Decisions Domain) {n : Nat} (b : Option (Fin n → Option Domain))
    (t : Tuple n) : Prop :=
  match b with
  | none => False
  | some b => ∀ i, t i ∈ targetLanguage ops (b i)

def Outside {α : Type} (A B : Set α) (exceptions : List α) : Prop :=
  ∀ t ∈ A, t ∉ exceptions → t ∈ B

private def fixedChecks (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (b : Fin n → Option Domain) : Bool :=
  (List.finRange n).all fun i =>
    match ops.classify (a i) with
    | .singleton t => targetContains ops (b i) t
    | _ => true

/-- The exception list contains the already filtered tuples of this root. Only
its emptiness is needed until the caller follows a child action. -/
def rootAction (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (b : Option (Fin n → Option Domain)) (hasException : Bool) : RootAction n :=
  let indices := List.finRange n
  if indices.any (fun i => decide (ops.classify (a i) = .empty)) then
    .answer true
  else
    match indices.filter (fun i => decide (ops.classify (a i) = .infinite)) with
    | [] => .answer (hasException || b.any (fixedChecks ops a))
    | [i] =>
      match b with
      | none => .answer false
      | some b =>
        if fixedChecks ops a b then
          if (b i).isNone then .answer true else .child i
        else .answer false
    | _ :: _ :: _ =>
      .answer (b.any fun b => indices.all fun i => targetIncludes ops (a i) (b i))

def RootObligation (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (b : Option (Fin n → Option Domain)) (exceptions : List (Tuple n)) : Prop :=
  Outside {t | Source ops a t} {t | Target ops b t} exceptions

private theorem fixedChecks_correct (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (b : Fin n → Option Domain) :
    fixedChecks ops a b = true ↔
      ∀ (i : Fin n) t, ops.classify (a i) = .singleton t → t ∈ targetLanguage ops (b i) := by
  simp only [fixedChecks, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i t ht
    simpa only [ht, targetContains_correct] using h i
  · intro h i
    cases hc : ops.classify (a i) with
    | empty | infinite => rfl
    | singleton t => exact (targetContains_correct ops _ _).2 (h i t hc)

private theorem coordinate_nonempty (ops : Decisions Domain) (a : Domain)
    (h : ops.classify a ≠ .empty) : (ops.language a).Nonempty := by
  have hc := ops.classify_correct a
  cases hd : ops.classify a with
  | empty => contradiction
  | singleton t =>
    rw [hd] at hc
    exact ⟨t, by simp [Cardinality.Valid] at hc; rw [hc]; simp⟩
  | infinite =>
    rw [hd] at hc
    exact (show (ops.language a).Infinite from hc).nonempty

private theorem fixed_coordinate (ops : Decisions Domain) (a : Domain)
    (he : ops.classify a ≠ .empty) (hi : ops.classify a ≠ .infinite) :
    ∃ t, ops.classify a = .singleton t := by
  cases h : ops.classify a with
  | empty => exact (he h).elim
  | infinite => exact (hi h).elim
  | singleton t => exact ⟨t, rfl⟩

private theorem sourceTuple (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (hne : ∀ i, ops.classify (a i) ≠ .empty) : ∃ t : Tuple n, Source ops a t := by
  classical
  choose t ht using fun i => coordinate_nonempty ops (a i) (hne i)
  exact ⟨t, ht⟩

private theorem sourceUnique (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (hne : ∀ i, ops.classify (a i) ≠ .empty) (hfin : ∀ i, ops.classify (a i) ≠ .infinite)
    (t u : Tuple n) (ht : Source ops a t) (hu : Source ops a u) : t = u := by
  funext i
  obtain ⟨w, hw⟩ := fixed_coordinate ops (a i) (hne i) (hfin i)
  have hl := ops.classify_correct (a i)
  rw [hw] at hl
  change ops.language (a i) = {w} at hl
  have h₁ := ht i
  have h₂ := hu i
  rw [hl, Set.mem_singleton_iff] at h₁ h₂
  exact h₁.trans h₂.symm

private theorem fixed_source_value (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {i : Fin n} {t : Tuple n} {w : GTerm} (ht : Source ops a t)
    (hw : ops.classify (a i) = .singleton w) : t i = w := by
  have hc := ops.classify_correct (a i)
  rw [hw] at hc
  change ops.language (a i) = {w} at hc
  have hi := ht i
  rwa [hc, Set.mem_singleton_iff] at hi

private theorem target_of_fixed (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Fin n → Option Domain} (hcheck : fixedChecks ops a b = true)
    (hne : ∀ i, ops.classify (a i) ≠ .empty) {t : Tuple n} (ht : Source ops a t)
    (i : Fin n) (hi : ops.classify (a i) ≠ .infinite) : t i ∈ targetLanguage ops (b i) := by
  obtain ⟨w, hw⟩ := fixed_coordinate ops (a i) (hne i) hi
  rw [fixed_source_value ops ht hw]
  exact (fixedChecks_correct ops a b).1 hcheck i w hw

private theorem update_source (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {t : Tuple n} (ht : Source ops a t) (i : Fin n) {value : GTerm}
    (h : value ∈ ops.language (a i)) : Source ops a (Function.update t i value) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa using h
  · simpa [Function.update_of_ne he] using ht j

/-- Vary the infinite coordinate to avoid every listed exception. Other
coordinates retain exactly their prior values. -/
private theorem freshVariation (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {t : Tuple n} (ht : Source ops a t) (i : Fin n) (hinf : ops.classify (a i) = .infinite)
    (exceptions : List (Tuple n)) :
    ∃ u, Source ops a u ∧ u ∉ exceptions ∧ ∀ j, j ≠ i → u j = t j := by
  have hcard := ops.classify_correct (a i)
  rw [hinf] at hcard
  change (ops.language (a i)).Infinite at hcard
  obtain ⟨v, hv, hfresh⟩ :=
    hcard.exists_notMem_finite (exceptions.map (fun t => t i)).finite_toSet
  refine ⟨Function.update t i v, update_source ops ht i hv, ?_, fun j hj => Function.update_of_ne hj ..⟩
  intro he
  apply hfresh
  change v ∈ exceptions.map (fun t => t i)
  simpa using (List.mem_map_of_mem (f := fun t => t i) he)

private theorem root_empty (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Option (Fin n → Option Domain)} {exceptions : List (Tuple n)}
    (hempty : ∃ i, ops.classify (a i) = .empty) : RootObligation ops a b exceptions := by
  obtain ⟨i, hi⟩ := hempty
  intro t ht _
  have hc := hi ▸ ops.classify_correct (a i)
  change ops.language (a i) = ∅ at hc
  have hh := ht i
  rw [hc] at hh
  exact hh.elim

private theorem root_singleton (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Option (Fin n → Option Domain)} {exceptions : List (Tuple n)}
    (hvalid : ∀ t ∈ exceptions, Source ops a t) (hne : ∀ i, ops.classify (a i) ≠ .empty)
    (hfin : ∀ i, ops.classify (a i) ≠ .infinite) :
    (!exceptions.isEmpty || b.any (fixedChecks ops a)) = true ↔ RootObligation ops a b exceptions := by
  obtain ⟨t, ht⟩ := sourceTuple ops a hne
  cases exceptions with
  | cons e es =>
    constructor
    · intro _ u hu hex
      exact (hex ((sourceUnique ops a hne hfin u e hu (hvalid e (by simp))) ▸ List.mem_cons_self ..)).elim
    · intro _
      rfl
  | nil =>
    cases b with
    | none =>
      constructor
      · simp
      · intro h
        exact (h t ht (by simp)).elim
    | some b =>
      simp only [List.isEmpty_nil, Bool.not_true, Option.any_some, Bool.false_or]
      constructor
      · intro h u hu _ i
        exact target_of_fixed ops h hne hu i (hfin i)
      · intro h
        apply (fixedChecks_correct ops a b).2
        intro i w hw
        have hb := h t ht (by simp : t ∉ [])
        change ∀ i, t i ∈ targetLanguage ops (b i) at hb
        simpa only [fixed_source_value ops ht hw] using hb i

private theorem root_rejected (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {exceptions : List (Tuple n)} (hne : ∀ i, ops.classify (a i) ≠ .empty)
    (i : Fin n) (hi : ops.classify (a i) = .infinite) :
    ¬ RootObligation ops a none exceptions := by
  obtain ⟨t, ht⟩ := sourceTuple ops a hne
  obtain ⟨u, hu, he, _⟩ := freshVariation ops ht i hi exceptions
  exact fun h => h u hu he

private theorem fixed_mismatch (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Fin n → Option Domain} {exceptions : List (Tuple n)}
    (hne : ∀ i, ops.classify (a i) ≠ .empty)
    (i : Fin n) (hi : ops.classify (a i) = .infinite)
    (hbad : fixedChecks ops a b ≠ true) :
    ¬ RootObligation ops a (some b) exceptions := by
  classical
  have hbad' := mt (fixedChecks_correct ops a b).2 hbad
  push Not at hbad'
  obtain ⟨j, w, hw, hn⟩ := hbad'
  have hji : j ≠ i := by
    intro he
    subst j
    rw [hi] at hw
    contradiction
  obtain ⟨t, ht⟩ := sourceTuple ops a hne
  obtain ⟨u, hu, he, huj⟩ := freshVariation ops ht i hi exceptions
  intro hh
  have hb := hh u hu he
  change ∀ j, u j ∈ targetLanguage ops (b j) at hb
  exact hn (by simpa only [huj j hji, fixed_source_value ops ht hw] using hb j)

private theorem root_many (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Fin n → Option Domain} (exceptions : List (Tuple n))
    (hne : ∀ i, ops.classify (a i) ≠ .empty) {i j : Fin n}
    (hi : ops.classify (a i) = .infinite) (hj : ops.classify (a j) = .infinite) (hij : i ≠ j) :
    ((List.finRange n).all fun k => targetIncludes ops (a k) (b k)) = true ↔
      RootObligation ops a (some b) exceptions := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, targetIncludes_correct]
  constructor
  · intro inc t ht _
    exact fun k => inc k (ht k)
  · intro h k w hw
    obtain ⟨base, hbase⟩ := sourceTuple ops a hne
    let chosen := Function.update base k w
    have hchosen : Source ops a chosen := update_source ops hbase k hw
    have test (l : Fin n) (hl : ops.classify (a l) = .infinite) (hkl : k ≠ l) :
        w ∈ targetLanguage ops (b k) := by
      obtain ⟨u, hu, he, heq⟩ := freshVariation ops hchosen l hl exceptions
      have ht := h u hu he
      change ∀ k, u k ∈ targetLanguage ops (b k) at ht
      simpa only [heq k hkl, chosen, Function.update_self] using ht k
    by_cases hki : k = i
    · subst k
      exact test j hj hij
    · exact test i hi hki

private theorem root_unique_infinite (ops : Decisions Domain) {n : Nat} {a : Fin n → Domain}
    {b : Fin n → Option Domain} (exceptions : List (Tuple n))
    (hvalid : ∀ t ∈ exceptions, Source ops a t)
    (hne : ∀ k, ops.classify (a k) ≠ .empty) (i : Fin n)
    (honly : ∀ k ≠ i, ops.classify (a k) ≠ .infinite)
    (hfixed : fixedChecks ops a b = true) :
    Outside (ops.language (a i)) (targetLanguage ops (b i)) (exceptions.map (fun t => t i)) ↔
      RootObligation ops a (some b) exceptions := by
  constructor
  · intro incl t ht he j
    by_cases hji : j = i
    · subst j
      apply incl (t i) (ht i)
      intro hm
      obtain ⟨u, hu, hval⟩ := List.mem_map.1 hm
      have ht' : t = u := by
        funext k
        by_cases hki : k = i
        · subst k
          exact hval.symm
        · obtain ⟨w, hw⟩ := fixed_coordinate ops (a k) (hne k) (honly k hki)
          exact (fixed_source_value ops ht hw).trans (fixed_source_value ops (hvalid u hu) hw).symm
      exact he (ht' ▸ hu)
    · exact target_of_fixed ops hfixed hne ht j (honly j hji)
  · intro root x hx hex
    obtain ⟨t, ht⟩ := sourceTuple ops a hne
    have he : Function.update t i x ∉ exceptions := by
      intro hm
      apply hex
      simpa using (List.mem_map_of_mem (f := fun t => t i) hm)
    have hb := root (Function.update t i x) (update_source ops ht i hx) he
    change ∀ j, Function.update t i x j ∈ targetLanguage ops (b j) at hb
    simpa using hb i

/-- The Boolean branch decides exactly the root obligation. The child branch
is equivalent to the projected obligation with the same source and target
coordinate. -/
theorem rootAction_correct (ops : Decisions Domain) {n : Nat} (a : Fin n → Domain)
    (b : Option (Fin n → Option Domain)) (exceptions : List (Tuple n))
    (hvalid : ∀ t ∈ exceptions, Source ops a t) :
    (match rootAction ops a b (!exceptions.isEmpty) with
      | .answer ans => ans = true
      | .child i => Outside (ops.language (a i))
          (targetLanguage ops (b.bind fun b => b i)) (exceptions.map (fun t => t i))) ↔
      RootObligation ops a b exceptions := by
  unfold rootAction
  dsimp only
  by_cases he : ((List.finRange n).any fun i => decide (ops.classify (a i) = .empty)) = true
  · simp only [he, ite_true]
    have hm : ∃ i, ops.classify (a i) = .empty := by
      simpa only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] using he
    exact iff_of_true trivial (root_empty ops hm)
  · rw [ite_eq_right he]
    have hne : ∀ i, ops.classify (a i) ≠ .empty := by
      intro i hi
      apply he
      exact List.any_eq_true.2 ⟨i, List.mem_finRange i, decide_eq_true hi⟩
    have hm (k : Fin n) :
        k ∈ (List.finRange n).filter (fun j => decide (ops.classify (a j) = .infinite)) ↔
        ops.classify (a k) = .infinite := by simp
    cases hcard : (List.finRange n).filter (fun i => decide (ops.classify (a i) = .infinite)) with
    | nil =>
      have hfin (i : Fin n) : ops.classify (a i) ≠ .infinite := by
        intro hi
        have mem := (hm i).2 hi
        rw [hcard] at mem
        simp at mem
      exact root_singleton ops hvalid hne hfin
    | cons i tail =>
      have hi : ops.classify (a i) = .infinite := (hm i).1 (hcard ▸ List.mem_cons_self ..)
      cases tail with
      | nil =>
        have honly (k : Fin n) (hki : k ≠ i) : ops.classify (a k) ≠ .infinite := by
          intro hk
          exact hki (List.mem_singleton.1 (hcard ▸ (hm k).2 hk))
        cases b with
        | none => exact iff_of_false Bool.false_ne_true (root_rejected ops hne i hi)
        | some b =>
          change (match
              (if fixedChecks ops a b then
                if (b i).isNone then RootAction.answer true else RootAction.child i
              else RootAction.answer false) with
            | .answer ans => ans = true
            | .child j => Outside (ops.language (a j)) (targetLanguage ops (b j))
                (exceptions.map (fun t => t j))) ↔ RootObligation ops a (some b) exceptions
          by_cases hfixed : fixedChecks ops a b = true
          · simp only [hfixed, ite_true]
            by_cases huniv : (b i).isNone = true
            · simp only [huniv, ite_true]
              apply iff_of_true trivial
              apply (root_unique_infinite ops exceptions hvalid hne i honly hfixed).1
              have hb : b i = none := Option.isNone_iff_eq_none.1 huniv
              simp [hb, Outside, targetLanguage]
            · rw [ite_eq_right huniv]
              exact root_unique_infinite ops exceptions hvalid hne i honly hfixed
          · rw [ite_eq_right hfixed]
            exact iff_of_false Bool.false_ne_true (fixed_mismatch ops hne i hi hfixed)
      | cons j tail =>
        have hmem : j ∈ j :: tail := List.mem_cons_self ..
        have hj : ops.classify (a j) = .infinite :=
          (hm j).1 (hcard ▸ List.mem_cons_of_mem i hmem)
        have hnodup : (i :: j :: tail).Nodup := hcard ▸ (List.nodup_finRange n).filter _
        have hij : i ≠ j := by
          intro heq
          subst j
          exact (List.nodup_cons.1 hnodup).1 (List.mem_cons_self ..)
        cases b with
        | none => exact iff_of_false Bool.false_ne_true (root_rejected ops hne i hi)
        | some b => exact root_many ops exceptions hne hi hj hij

end Root

section GroundRoots

structure RootKey where
  symbol : Sym
  arity : Nat
  deriving DecidableEq, Repr

private def groundSpine (t : GTerm) : Sym × List GTerm :=
  (t.spine).getD ("", [])

private theorem groundSpine_some (t : GTerm) : t.spine = some (groundSpine t) := by
  induction t with
  | var v => exact v.elim
  | sym f => rfl
  | app head arg ih _ =>
    simp only [Term.spine, ih, Option.map_some]
    have h : (head.app arg).spine =
        some ((groundSpine head).1, (groundSpine head).2 ++ [arg]) := by
      simp only [Term.spine, ih, Option.map_some]
    simp only [groundSpine, h, Option.getD_some]

private theorem mk_groundSpine (t : GTerm) : Term.mk (groundSpine t).1 (groundSpine t).2 = t := by
  induction t with
  | var v => exact v.elim
  | sym f => rfl
  | app head arg ih _ =>
    have h : (head.app arg).spine =
        some ((groundSpine head).1, (groundSpine head).2 ++ [arg]) := by
      simp only [Term.spine, groundSpine_some head, Option.map_some]
    simp only [groundSpine, h, Option.getD_some, Term.mk, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    change (Term.mk (groundSpine head).1 (groundSpine head).2).app arg = _
    rw [ih]

def rootKey (t : GTerm) : RootKey :=
  ⟨(groundSpine t).1, (groundSpine t).2.length⟩

def rootTuple (t : GTerm) : Tuple (rootKey t).arity :=
  fun i => (groundSpine t).2[i.val]'i.isLt

def rootTerm (key : RootKey) (t : Tuple key.arity) : GTerm :=
  Term.mk key.symbol (List.ofFn t)

@[simp] theorem rootTerm_tuple (t : GTerm) : rootTerm (rootKey t) (rootTuple t) = t := by
  have h : List.ofFn (rootTuple t) = (groundSpine t).2 := by
    exact List.ofFn_getElem
  rw [rootTerm, h]
  exact mk_groundSpine t

@[simp] theorem rootKey_term (key : RootKey) (t : Tuple key.arity) :
    rootKey (rootTerm key t) = key := by
  cases key
  simp [rootKey, rootTerm, groundSpine, Term.spine_mk]

/-- Return a tuple only when the term belongs to the requested root. -/
def tupleFor (key : RootKey) (t : GTerm) : Option (Tuple key.arity) :=
  if h : rootKey t = key then some (h ▸ rootTuple t) else none

theorem tupleFor_some {key : RootKey} {t : GTerm} {u : Tuple key.arity} :
    tupleFor key t = some u ↔ rootTerm key u = t := by
  constructor
  · intro h
    unfold tupleFor at h
    split at h
    · rename_i hk
      subst key
      have hu : rootTuple t = u := Option.some.inj h
      rw [← hu, rootTerm_tuple]
    · contradiction
  · rintro rfl
    unfold tupleFor
    rw [dite_eq_left (rootKey_term key u)]
    congr 1
    have transport (k l : RootKey) (h : k = l) (v : Tuple k.arity) :
        rootTerm l (h ▸ v) = rootTerm k v := by
      subst l
      rfl
    have equality : rootTerm key ((rootKey_term key u) ▸ rootTuple (rootTerm key u)) =
        rootTerm key u := by
      rw [transport, rootTerm_tuple]
    exact List.ofFn_inj.1 (Term.mk_inj equality).2

/-- The height of the finite source tree, in its binary application form. -/
def termHeight : GTerm → Nat
  | .var v => v.elim
  | .sym _ => 0
  | .app f x => max (termHeight f) (termHeight x) + 1

private theorem height_argument_lt (t : GTerm) {u : GTerm} (h : u ∈ (groundSpine t).2) :
    termHeight u < termHeight t := by
  induction t with
  | var v => exact v.elim
  | sym f =>
    change u ∈ [] at h
    exact (List.not_mem_nil h).elim
  | app head arg ih _ =>
    have hs : (head.app arg).spine =
        some ((groundSpine head).1, (groundSpine head).2 ++ [arg]) := by
      simp only [Term.spine, groundSpine_some head, Option.map_some]
    have ha : u ∈ (groundSpine head).2 ++ [arg] := by
      simpa only [groundSpine, hs, Option.getD_some] using h
    rcases List.mem_append.1 ha with hh | ha
    · have hl := ih hh
      have hm := Nat.le_max_left (termHeight head) (termHeight arg)
      change termHeight u < max (termHeight head) (termHeight arg) + 1
      omega
    · obtain rfl := List.mem_singleton.1 ha
      rw [termHeight]
      exact Nat.lt_succ_of_le (Nat.le_max_right ..)

theorem projected_exception_decreases {key : RootKey} {t : GTerm} {u : Tuple key.arity}
    (h : tupleFor key t = some u) (i : Fin key.arity) :
    termHeight (u i) < termHeight t := by
  rw [← (tupleFor_some.1 h)]
  apply height_argument_lt
  simp [groundSpine, rootTerm, Term.spine_mk, List.mem_ofFn]

end GroundRoots

section RecursiveDecision

variable {Domain : Type}

/-- Exact root decomposition and the ordinary inclusion query for all roots
outside a finite list. An open-signature backend is responsible for its
ordinary finite root probes and symbolic fresh-root class. -/
structure RootBackend (Domain : Type) extends Decisions Domain where
  sourceRoot : Domain → (k : RootKey) → Option (Fin k.arity → Domain)
  targetRoot : Domain → (k : RootKey) → Option (Fin k.arity → Option Domain)
  otherIncludes : Domain → Domain → List RootKey → Bool
  sourceRoot_correct : ∀ a k t, rootTerm k t ∈ language a ↔
    match sourceRoot a k with
    | none => False
    | some coordinates => ∀ i, t i ∈ language (coordinates i)
  targetRoot_correct : ∀ b k t, rootTerm k t ∈ language b ↔
    Target toDecisions (targetRoot b k) t
  otherIncludes_correct : ∀ a b keys, otherIncludes a b keys = true ↔
    ∀ t ∈ language a, rootKey t ∉ keys → t ∈ language b

/-- Partition by an exact constructor/arity key. -/
def partition (key : RootKey) (exceptions : List GTerm) : List (Tuple key.arity) :=
  exceptions.filterMap (tupleFor key)

@[simp] theorem mem_partition {key : RootKey} {exceptions : List GTerm} {u : Tuple key.arity} :
    u ∈ partition key exceptions ↔ rootTerm key u ∈ exceptions := by
  simp only [partition, List.mem_filterMap, tupleFor_some]
  exact ⟨fun ⟨t, ht, he⟩ => he.symm ▸ ht, fun h => ⟨_, h, rfl⟩⟩

private theorem child_height_lt {key : RootKey} {exceptions : List GTerm}
    {z : Nat} (h : ∀ t ∈ exceptions, termHeight t < z + 1) (i : Fin key.arity)
    {u : GTerm} (hu : u ∈ (partition key exceptions).map (fun t => t i)) :
    termHeight u < z := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  have hm := mem_partition.1 ht
  have htup : tupleFor key (rootTerm key t) = some t := tupleFor_some.2 rfl
  have hd := projected_exception_decreases htup i
  exact Nat.lt_of_lt_of_le hd (Nat.lt_succ_iff.1 (h _ hm))

private def routeRoot (ops : RootBackend Domain) (a b : Domain)
    (key : RootKey) (exceptions : List GTerm) : Bool ⊕ (Domain × Domain × List GTerm) :=
  match ops.sourceRoot a key with
  | none => .inl true
  | some coordinates =>
    let target := ops.targetRoot b key
    let tuples := partition key exceptions
    match rootAction ops.toDecisions coordinates target (!tuples.isEmpty) with
    | .answer ans => .inl ans
    | .child i =>
      match target.bind (fun target => target i) with
      | none => .inl true
      | some dst => .inr (coordinates i, dst, tuples.map fun t => t i)

private def checkRoot (ops : RootBackend Domain) (recur : Domain → Domain → List GTerm → Bool)
    (a b : Domain) (key : RootKey) (exceptions : List GTerm) : Bool :=
  match routeRoot ops a b key exceptions with
  | .inl result => result
  | .inr (src, dst, projected) => recur src dst projected

private theorem checkRoot_correct (ops : RootBackend Domain)
    (recur : Domain → Domain → List GTerm → Bool)
    (a b : Domain) (key : RootKey) (exceptions : List GTerm)
    (valid : ∀ t ∈ exceptions, t ∈ ops.language a)
    (hrec : ∀ i a b, recur a b ((partition key exceptions).map (fun t => t i)) = true ↔
      Outside (ops.language a) (ops.language b) ((partition key exceptions).map (fun t => t i))) :
    checkRoot ops recur a b key exceptions = true ↔
      ∀ t : Tuple key.arity, rootTerm key t ∈ ops.language a →
        rootTerm key t ∉ exceptions → rootTerm key t ∈ ops.language b := by
  unfold checkRoot routeRoot
  cases hs : ops.sourceRoot a key with
  | none =>
    constructor
    · intro _ t ht _
      have hh := (ops.sourceRoot_correct a key t).1 ht
      rw [hs] at hh
      exact hh.elim
    · intro _
      rfl
  | some coordinates =>
    have hvalid : ∀ t ∈ partition key exceptions, Source ops.toDecisions coordinates t := by
      intro t ht
      have hh := (ops.sourceRoot_correct a key t).1 (valid _ (mem_partition.1 ht))
      rwa [hs] at hh
    have root := rootAction_correct ops.toDecisions coordinates (ops.targetRoot b key)
      (partition key exceptions) hvalid
    have hroot : RootObligation ops.toDecisions coordinates (ops.targetRoot b key)
        (partition key exceptions) ↔
        ∀ t : Tuple key.arity, rootTerm key t ∈ ops.language a →
          rootTerm key t ∉ exceptions → rootTerm key t ∈ ops.language b := by
      constructor
      · intro hr t ht he
        apply (ops.targetRoot_correct b key t).2
        apply hr t _ (fun hm => he (mem_partition.1 hm))
        have hh := (ops.sourceRoot_correct a key t).1 ht
        rwa [hs] at hh
      · intro hr t ht he
        apply (ops.targetRoot_correct b key t).1
        apply hr t _ (fun hm => he (mem_partition.2 hm))
        apply (ops.sourceRoot_correct a key t).2
        rw [hs]
        exact ht
    dsimp only
    rw [← hroot, ← root]
    cases rootAction ops.toDecisions coordinates (ops.targetRoot b key) (!(partition key exceptions).isEmpty) with
    | answer ans => rfl
    | child i =>
      cases ht : (ops.targetRoot b key).bind (fun target => target i) with
      | none =>
        simp only [ht, targetLanguage]
        simp [Outside]
      | some dst =>
        simp only [ht, targetLanguage]
        exact hrec i (coordinates i) dst

/-- Retain exactly the exceptions belonging to the current source language. -/
def filterExceptions (ops : RootBackend Domain) (a : Domain) (exceptions : List GTerm) : List GTerm :=
  exceptions.filter (ops.contains a)

private theorem mem_filterExceptions (ops : RootBackend Domain) (a : Domain) (exceptions : List GTerm) (t : GTerm) :
    t ∈ filterExceptions ops a exceptions ↔ t ∈ exceptions ∧ t ∈ ops.language a := by
  simp [filterExceptions, ops.contains_correct]

private theorem outside_filterExceptions (ops : RootBackend Domain) (a b : Domain) (exceptions : List GTerm) :
    Outside (ops.language a) (ops.language b) (filterExceptions ops a exceptions) ↔
      Outside (ops.language a) (ops.language b) exceptions := by
  simp only [Outside, mem_filterExceptions]
  exact ⟨fun h t ht he => h t ht (fun hm => he hm.1), fun h t ht he => h t ht (fun hm => he ⟨hm, ht⟩)⟩

private def keysOf (exceptions : List GTerm) : List RootKey :=
  (exceptions.map rootKey).dedup

private theorem mem_keysOf {exceptions : List GTerm} {key : RootKey} :
    key ∈ keysOf exceptions ↔ ∃ t ∈ exceptions, rootKey t = key := by
  simp [keysOf, List.mem_dedup, List.mem_map]

private theorem outside_partition (ops : RootBackend Domain) (a b : Domain) (kept : List GTerm) :
    (∀ t ∈ ops.language a, rootKey t ∉ keysOf kept → t ∈ ops.language b) ∧
      (∀ key ∈ keysOf kept, ∀ t : Tuple key.arity, rootTerm key t ∈ ops.language a →
        rootTerm key t ∉ kept → rootTerm key t ∈ ops.language b) ↔
      Outside (ops.language a) (ops.language b) kept := by
  constructor
  · rintro ⟨hother, hroots⟩ t ht he
    by_cases hk : rootKey t ∈ keysOf kept
    · simpa only [rootTerm_tuple] using hroots (rootKey t) hk (rootTuple t) (by simpa using ht) (by simpa using he)
    · exact hother t ht hk
  · intro h
    constructor
    · intro t ht hk
      exact h t ht (fun he => hk (mem_keysOf.2 ⟨t, he, rfl⟩))
    · intro k _ t ht he
      exact h (rootTerm k t) ht he

/-- Fuel tracks the height of individual exceptions only. Ordinary inclusion
is called immediately for an empty filtered exception set. -/
def decideFuel (ops : RootBackend Domain) : Nat → Domain → Domain → List GTerm → Bool
  | 0, a, b, _ => ops.includes a b
  | fuel + 1, a, b, exceptions =>
    let kept := filterExceptions ops a exceptions
    if kept.isEmpty then ops.includes a b
    else
      let keys := keysOf kept
      ops.otherIncludes a b keys &&
        keys.all fun key => checkRoot ops (decideFuel ops fuel) a b key kept

theorem decideFuel_correct (ops : RootBackend Domain) (fuel : Nat) (a b : Domain) (exceptions : List GTerm)
    (heightBound : ∀ t ∈ exceptions, termHeight t < fuel) :
    decideFuel ops fuel a b exceptions = true ↔ Outside (ops.language a) (ops.language b) exceptions := by
  induction fuel generalizing a b exceptions with
  | zero =>
    cases exceptions with
    | nil => simp [decideFuel, Outside, ops.includes_correct, Set.subset_def]
    | cons t rest => exact (Nat.not_lt_zero _ (heightBound t (by simp))).elim
  | succ fuel ih =>
    rw [decideFuel, ← outside_filterExceptions]
    dsimp only
    by_cases hkept : (filterExceptions ops a exceptions).isEmpty = true
    · rw [ite_eq_left hkept, List.isEmpty_iff.1 hkept]
      simp [Outside, ops.includes_correct, Set.subset_def]
    · rw [ite_eq_right hkept, Bool.and_eq_true_iff, ops.otherIncludes_correct, List.all_eq_true,
        ← outside_partition]
      apply and_congr Iff.rfl
      refine forall_congr' fun key => imp_congr_right fun _ => ?_
      apply checkRoot_correct
      · exact fun t ht => ((mem_filterExceptions ops a exceptions t).1 ht).2
      · intro i sa sb
        apply ih
        apply child_height_lt
        exact fun t ht => heightBound t ((mem_filterExceptions ops a exceptions t).1 ht).1

private def maxHeight (exceptions : List GTerm) : Nat :=
  (exceptions.map termHeight).foldr max 0

private theorem height_le_maxHeight {t : GTerm} {exceptions : List GTerm} (h : t ∈ exceptions) :
    termHeight t ≤ maxHeight exceptions := by
  induction exceptions with
  | nil => cases h
  | cons e es ih =>
    rcases List.mem_cons.1 h with rfl | ht
    · exact Nat.le_max_left ..
    · exact (ih ht).trans (Nat.le_max_right ..)

/-- Decide inclusion outside ground exceptions using the exact backend's
cardinality, membership, and ordinary inclusion operations. -/
def decideOutside (ops : RootBackend Domain) (a b : Domain) (exceptions : List GTerm) : Bool :=
  let unique := exceptions.dedup
  decideFuel ops (maxHeight unique + 1) a b unique

theorem decideOutside_correct (ops : RootBackend Domain) (a b : Domain) (exceptions : List GTerm) :
    decideOutside ops a b exceptions = true ↔
      Outside (ops.language a) (ops.language b) exceptions := by
  unfold decideOutside
  dsimp only
  rw [decideFuel_correct ops _ _ _ _ (fun _ ht => Nat.lt_succ_of_le (height_le_maxHeight ht))]
  simp only [Outside, List.mem_dedup]

/-- One unit for each remaining level of an exception and one for its
current frame. Multiplicity is counted here, before any deduplication. -/
def exceptionMass (exceptions : List GTerm) : Nat :=
  (exceptions.map fun t => termHeight t + 1).sum

private def rootHeightMass (key : RootKey) (exceptions : List GTerm) : Nat :=
  (exceptions.map fun t => if rootKey t = key then termHeight t else 0).sum

private theorem projected_mass_le (key : RootKey) (exceptions : List GTerm) (i : Fin key.arity) :
    exceptionMass ((partition key exceptions).map (fun t => t i)) ≤ rootHeightMass key exceptions := by
  induction exceptions with
  | nil => rfl
  | cons t rest ih =>
    cases ht : tupleFor key t with
    | none =>
      have hn : rootKey t ≠ key := by
        intro hk
        rw [tupleFor, dite_eq_left hk] at ht
        contradiction
      simpa [partition, ht, rootHeightMass, hn] using ih
    | some u =>
      have hk : rootKey t = key := by
        rw [← tupleFor_some.1 ht, rootKey_term]
      have hs := projected_exception_decreases ht i
      simp only [partition, List.filterMap_cons, ht, List.map_cons, exceptionMass, List.sum_cons,
        rootHeightMass, hk, ite_true] at ih ⊢
      omega

private theorem sum_map_bound {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_indicator_le (keys : List RootKey) (nodup : keys.Nodup) (k : RootKey) (m : Nat) :
    (keys.map fun j => if k = j then m else 0).sum ≤ m := by
  induction keys with
  | nil => exact Nat.zero_le _
  | cons j rest ih =>
    have ⟨hhead, htail⟩ := List.nodup_cons.1 nodup
    by_cases he : k = j
    · subst j
      have zero : (rest.map fun j => if k = j then m else 0).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.2
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have hn : k ≠ j := fun h => hhead (by simpa only [h] using hj)
        simp [hn]
      simp [zero]
    · simpa [he] using ih htail

private theorem sum_rootHeightMass_le (keys : List RootKey) (nodup : keys.Nodup)
    (exceptions : List GTerm) :
    (keys.map fun k => rootHeightMass k exceptions).sum ≤ (exceptions.map termHeight).sum := by
  induction exceptions with
  | nil => simp [rootHeightMass]
  | cons t rest ih =>
    have h (k : RootKey) : rootHeightMass k (t :: rest) =
        (if rootKey t = k then termHeight t else 0) + rootHeightMass k rest := rfl
    simp only [h, List.sum_map_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (sum_indicator_le keys nodup (rootKey t) (termHeight t)) ih

private theorem exceptionMass_eq (exceptions : List GTerm) :
    exceptionMass exceptions = (exceptions.map termHeight).sum + exceptions.length := by
  induction exceptions with
  | nil => rfl
  | cons t rest ih =>
    change termHeight t + 1 + exceptionMass rest =
      termHeight t + (rest.map termHeight).sum + (rest.length + 1)
    omega

private theorem exceptionMass_filter (exceptions : List GTerm) (p : GTerm → Bool) :
    exceptionMass (exceptions.filter p) ≤ exceptionMass exceptions := by
  induction exceptions with
  | nil => rfl
  | cons t rest ih =>
    cases h : p t <;> simp [h, exceptionMass] at ih ⊢ <;> omega

/-- Count nonempty-exception frames when all dispatched branches are visited.
The Boolean decision may short-circuit and visit fewer branches. -/
def framesFuel (ops : RootBackend Domain) : Nat → Domain → Domain → List GTerm → Nat
  | 0, _, _, _ => 0
  | fuel + 1, a, b, exceptions =>
    let kept := filterExceptions ops a exceptions
    if kept.isEmpty then 0
    else
      1 + ((keysOf kept).map fun key =>
        match routeRoot ops a b key kept with
        | .inl _ => 0
        | .inr (src, dst, projected) => framesFuel ops fuel src dst projected).sum

/-- Root branches are disjoint and each projected exception loses at least
one level before it enters another counted frame. -/
theorem framesFuel_le_live_mass (ops : RootBackend Domain) (fuel : Nat) (a b : Domain)
    (exceptions : List GTerm) :
    framesFuel ops fuel a b exceptions ≤ exceptionMass (filterExceptions ops a exceptions) := by
  induction fuel generalizing a b exceptions with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [framesFuel]
    by_cases empty : (filterExceptions ops a exceptions).isEmpty = true
    · rw [ite_eq_left empty]
      exact Nat.zero_le _
    · rw [ite_eq_right empty]
      let kept := filterExceptions ops a exceptions
      let count (key : RootKey) : Nat :=
        match routeRoot ops a b key kept with
        | .inl _ => 0
        | .inr (src, dst, projected) => framesFuel ops fuel src dst projected
      have step (key : RootKey) : count key ≤ rootHeightMass key kept := by
        unfold count routeRoot
        cases hs : ops.sourceRoot a key with
        | none => exact Nat.zero_le _
        | some coords =>
          dsimp only
          cases rootAction ops.toDecisions coords (ops.targetRoot b key) (!(partition key kept).isEmpty) with
          | answer result => exact Nat.zero_le _
          | child i =>
            dsimp only
            cases (ops.targetRoot b key).bind (fun target => target i) with
            | none => exact Nat.zero_le _
            | some dst =>
              let children := (partition key kept).map (fun t => t i)
              have hchild := ih (coords i) dst children
              have hfiltered : exceptionMass (filterExceptions ops (coords i) children) ≤ exceptionMass children :=
                exceptionMass_filter _ _
              exact hchild.trans (hfiltered.trans (projected_mass_le key kept i))
      have htotal := (sum_map_bound (keysOf kept) count (fun key => rootHeightMass key kept)
        (fun key _ => step key)).trans
        (sum_rootHeightMass_le (keysOf kept) (List.nodup_dedup _) kept)
      have hlen : 1 ≤ kept.length := by
        have hn : kept ≠ [] := fun h => empty (List.isEmpty_iff.2 h)
        exact Nat.succ_le_of_lt (List.length_pos_iff.2 hn)
      change 1 + ((keysOf kept).map count).sum ≤ exceptionMass kept
      rw [exceptionMass_eq]
      omega

def exceptionFrames (ops : RootBackend Domain) (a b : Domain) (exceptions : List GTerm) : Nat :=
  let unique := exceptions.dedup
  framesFuel ops (maxHeight unique + 1) a b unique

theorem exceptionFrames_le (ops : RootBackend Domain) (a b : Domain) (exceptions : List GTerm) :
    exceptionFrames ops a b exceptions ≤ exceptionMass (filterExceptions ops a exceptions.dedup) :=
  framesFuel_le_live_mass ops _ _ _ _

/-- A height bound (D) gives the bound `|E| * (D + 1)`. In a DAG
presentation one may take `D` to be any bound on a strict-child path. -/
theorem exceptionFrames_le_length_mul (ops : RootBackend Domain) (a b : Domain)
    (exceptions : List GTerm) (D : Nat)
    (heightBound : ∀ t ∈ exceptions, termHeight t ≤ D) :
    exceptionFrames ops a b exceptions ≤ exceptions.length * (D + 1) := by
  apply (exceptionFrames_le ops a b exceptions).trans
  apply (exceptionMass_filter _ _).trans
  have hmass : exceptionMass exceptions.dedup ≤ exceptions.dedup.length * (D + 1) := by
    unfold exceptionMass
    have h := sum_map_bound exceptions.dedup (fun t => termHeight t + 1) (fun _ => D + 1)
      (fun t ht => Nat.add_le_add_right (heightBound t (List.mem_dedup.1 ht)) 1)
    simpa [List.map_const, List.sum_replicate] using h
  exact hmass.trans (Nat.mul_le_mul_right _ (List.dedup_sublist _).length_le)

end RecursiveDecision

section SortFrontier

abbrev Conjunction := List Name

def conjunctionLanguage (S : Sorts) (requirements : Conjunction) : Set GTerm :=
  {t | ∀ name ∈ requirements, S.Mem name t}

def conjunctionContains (S : Sorts) (requirements : Conjunction) (t : GTerm) : Bool :=
  requirements.all fun name => SortDecision.contains S name t

theorem conjunctionContains_correct (S : Sorts) (requirements : Conjunction) (t : GTerm) :
    conjunctionContains S requirements t = true ↔ t ∈ conjunctionLanguage S requirements := by
  simp only [conjunctionContains, conjunctionLanguage, List.all_eq_true,
    SortDecision.contains_iff_mem, Set.mem_ofPred_eq]

private def declarationRoot (d : SortDef) (key : RootKey) : Option (Fin key.arity → Conjunction) :=
  match d.caseOf key.symbol key.arity with
  | some fields => some fun i => (fields[i.val]?.join).toList
  | none =>
    match d.rest with
    | none => none
    | some (excluded, required) =>
      if excluded.contains (key.symbol, key.arity) then none else some fun _ => required.toList

private def sortRoot (S : Sorts) (name : Name) (key : RootKey) :
    Option (Fin key.arity → Conjunction) :=
  (S.lookup name).bind fun d => declarationRoot d key

/-- The coordinate requirements at one accepted root. -/
def RootHolds (S : Sorts) {n : Nat} (src : Option (Fin n → Conjunction)) (t : Tuple n) : Prop :=
  match src with
  | none => False
  | some reqs => ∀ i, t i ∈ conjunctionLanguage S (reqs i)

private theorem explicitChecks_iff (S : Sorts) {key : RootKey} (t : Tuple key.arity)
    (fields : List (Option Name)) :
    (∀ (i : Nat) (name : Name) (u : GTerm),
        fields[i]? = some (some name) → (List.ofFn t)[i]? = some u → S.Mem name u) ↔
      ∀ i : Fin key.arity, t i ∈ conjunctionLanguage S ((fields[i.val]?.join).toList) := by
  constructor
  · intro h i name hm
    have hf : fields[i.val]? = some (some name) := by
      cases hx : fields[i.val]? with
      | none => simp [hx] at hm
      | some inner =>
        cases inner with
        | none => simp [hx] at hm
        | some n => simpa [hx, eq_comm] using hm
    apply h i.val name (t i) hf
    simp [i.isLt]
  · intro h i name u hr hu
    have hi : i < key.arity := by
      by_contra! hn
      simp [hn] at hu
    have he : t ⟨i, hi⟩ = u := by simpa [List.getElem?_ofFn, hi] using hu
    rw [← he]
    apply h ⟨i, hi⟩ name
    simp [hr]

private theorem defaultChecks_iff (S : Sorts) {key : RootKey} (t : Tuple key.arity)
    (required : Option Name) :
    (∀ (name : Name) (u : GTerm), required = some name → u ∈ List.ofFn t → S.Mem name u) ↔
      ∀ i : Fin key.arity, t i ∈ conjunctionLanguage S required.toList := by
  constructor
  · intro h i name hm
    have hr : required = some name := by
      cases hreq : required with
      | none => simp [hreq] at hm
      | some n => simpa [hreq, eq_comm] using hm
    exact h name (t i) hr (List.mem_ofFn.2 ⟨i, rfl⟩)
  · intro h name u hr hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    exact h i name (by simp [hr])

private theorem sortRoot_correct (S : Sorts) (name : Name) (key : RootKey) (t : Tuple key.arity) :
    S.Mem name (rootTerm key t) ↔ RootHolds S (sortRoot S name key) t := by
  have hsp : (rootTerm key t).spine = some (key.symbol, List.ofFn t) := Term.spine_mk _ _
  have size_args : (List.ofFn t).length = key.arity := List.length_ofFn
  constructor
  · intro hm
    cases hm with
    | @case _ d _ f children fields hlookup hs hc hchildren =>
      rw [hsp, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      rw [size_args] at hc
      unfold sortRoot declarationRoot
      rw [hlookup]
      change RootHolds S (match d.caseOf key.symbol key.arity with
        | some fields => some fun i => (fields[i.val]?.join).toList
        | none => _) t
      rw [hc]
      exact (explicitChecks_iff S t fields).1 hchildren
    | @rest _ d _ f children excluded required hlookup hs hc hr he hchildren =>
      rw [hsp, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      rw [size_args] at hc he
      have hcontains : excluded.contains (key.symbol, key.arity) = false := by
        simpa using he
      simp only [sortRoot, hlookup, Option.bind_some, declarationRoot, hc, hr, hcontains,
        Bool.false_eq_true, ite_false, RootHolds]
      exact (defaultChecks_iff S t required).1 hchildren
  · intro h
    cases hl : S.lookup name with
    | none => simp [sortRoot, hl, RootHolds] at h
    | some d =>
      have hd : RootHolds S (declarationRoot d key) t := by
        simpa only [sortRoot, hl, Option.bind_some] using h
      unfold declarationRoot at hd
      cases hc : d.caseOf key.symbol key.arity with
      | some fields =>
        rw [hc] at hd
        exact .case hl hsp (by simpa only [size_args] using hc) ((explicitChecks_iff S t fields).2 hd)
      | none =>
        rw [hc] at hd
        cases hr : d.rest with
        | none => simp [hr, RootHolds] at hd
        | some rest =>
          obtain ⟨excluded, required⟩ := rest
          simp only [hr] at hd
          by_cases he : excluded.contains (key.symbol, key.arity) = true
          · rw [ite_eq_left he] at hd
            exact hd.elim
          · rw [ite_eq_right he] at hd
            exact .rest hl hsp (by simpa only [size_args] using hc) hr
              (by simpa [size_args] using he) ((defaultChecks_iff S t required).2 hd)

/-- Project a source conjunction through a known root. An accepted root
concatenates the child requirements from the declarations in source order. -/
def conjunctionRoot (S : Sorts) (key : RootKey) : Conjunction → Option (Fin key.arity → Conjunction)
  | [] => some fun _ => []
  | name :: rest =>
    match sortRoot S name key, conjunctionRoot S key rest with
    | some first, some others => some fun i => first i ++ others i
    | _, _ => none

theorem conjunctionRoot_correct (S : Sorts) (key : RootKey) (requirements : Conjunction)
    (t : Tuple key.arity) :
    rootTerm key t ∈ conjunctionLanguage S requirements ↔
      RootHolds S (conjunctionRoot S key requirements) t := by
  induction requirements with
  | nil => simp [conjunctionLanguage, conjunctionRoot, RootHolds]
  | cons name rest ih =>
    have hconj : rootTerm key t ∈ conjunctionLanguage S (name :: rest) ↔
        S.Mem name (rootTerm key t) ∧ rootTerm key t ∈ conjunctionLanguage S rest := by
      simp [conjunctionLanguage]
    rw [hconj, sortRoot_correct S name key t, ih, conjunctionRoot]
    cases sortRoot S name key with
    | none => simp [RootHolds]
    | some first =>
      cases conjunctionRoot S key rest with
      | none => simp [RootHolds]
      | some others =>
        simp only [RootHolds, conjunctionLanguage, Set.mem_ofPred_eq, List.mem_append]
        constructor
        · rintro ⟨hfirst, hrest⟩ i n (hn | hn)
          · exact hfirst i n hn
          · exact hrest i n hn
        · intro h
          exact ⟨fun i n hn => h i n (Or.inl hn), fun i n hn => h i n (Or.inr hn)⟩

private def targetConjunctionRoot (S : Sorts) (key : RootKey) (requirements : Conjunction) :
    Option (Fin key.arity → Option Conjunction) :=
  (conjunctionRoot S key requirements).map fun children i =>
    if (children i).isEmpty then none else some (children i)

/-- The checked frontier for trusted source sort conjunctions. The three supplied
decisions represent cardinality classification and ordinary inclusion, including
inclusion on the open-signature remainder outside the exceptional roots. -/
def sortBackend (S : Sorts) (classify : Conjunction → Cardinality)
    (includes : Conjunction → Conjunction → Bool)
    (otherIncludes : Conjunction → Conjunction → List RootKey → Bool)
    (hcard : ∀ a, (classify a).Valid (conjunctionLanguage S a))
    (hincl : ∀ a b, includes a b = true ↔ conjunctionLanguage S a ⊆ conjunctionLanguage S b)
    (hother : ∀ a b keys, otherIncludes a b keys = true ↔
      ∀ t ∈ conjunctionLanguage S a, rootKey t ∉ keys → t ∈ conjunctionLanguage S b) :
    RootBackend Conjunction where
  language := conjunctionLanguage S
  contains := conjunctionContains S
  classify := classify
  includes := includes
  contains_correct := conjunctionContains_correct S
  classify_correct := hcard
  includes_correct := hincl
  sourceRoot a k := conjunctionRoot S k a
  targetRoot b k := targetConjunctionRoot S k b
  otherIncludes := otherIncludes
  sourceRoot_correct := by
    intro a k t
    have h := conjunctionRoot_correct S k a t
    cases hv : conjunctionRoot S k a with
    | none => simpa only [hv, RootHolds] using h
    | some coords => simpa only [hv, RootHolds] using h
  targetRoot_correct := by
    intro b k t
    rw [conjunctionRoot_correct S k b t]
    unfold targetConjunctionRoot
    cases conjunctionRoot S k b with
    | none => rfl
    | some children =>
      change (∀ i, t i ∈ conjunctionLanguage S (children i)) ↔
        ∀ i, t i ∈ targetLanguage _ (if (children i).isEmpty then none else some (children i))
      apply forall_congr'
      intro i
      by_cases h : (children i).isEmpty = true
      · simp [List.isEmpty_iff.1 h, targetLanguage, conjunctionLanguage]
      · rw [ite_eq_right h]
        rfl
  otherIncludes_correct := hother

private def declarationKeys (d : SortDef) : List RootKey :=
  (d.cases.map fun (symbol, children) => ⟨symbol, children.length⟩) ++
    (d.rest.map fun (excluded, _) => excluded.map fun (symbol, arity) => ⟨symbol, arity⟩).getD []

private def declaredKeys (S : Sorts) (reqs : Conjunction) : List RootKey :=
  reqs.flatMap fun name => ((S.lookup name).map declarationKeys).getD []

private def defaults (S : Sorts) : Conjunction → Option Conjunction
  | [] => some []
  | name :: rest => do
    let d ← S.lookup name
    let (_, next) ← d.rest
    let tail ← defaults S rest
    pure (next.toList ++ tail)

private theorem declarationRoot_default (d : SortDef) (key : RootKey)
    (hkey : key ∉ declarationKeys d) :
    declarationRoot d key = (d.rest.map fun (_, child) => fun _ => child.toList) := by
  have hcase : d.caseOf key.symbol key.arity = none := by
    unfold SortDef.caseOf
    have hfind : (d.cases.find? fun c => c.1 = key.symbol ∧ c.2.length = key.arity) = none := by
      apply List.find?_eq_none.2
      intro entry hm he
      obtain ⟨symbol, children⟩ := entry
      have hmatch : symbol = key.symbol ∧ children.length = key.arity := by
        simpa only [decide_eq_true_eq] using he
      apply hkey
      unfold declarationKeys
      apply List.mem_append_left
      apply List.mem_map.2
      refine ⟨(symbol, children), hm, ?_⟩
      cases key
      simp_all
    rw [hfind]
    rfl
  unfold declarationRoot
  rw [hcase]
  cases hrest : d.rest with
  | none => rfl
  | some rest =>
    obtain ⟨excluded, required⟩ := rest
    have hnot : (key.symbol, key.arity) ∉ excluded := by
      intro hm
      apply hkey
      unfold declarationKeys
      simp only [hrest, Option.map_some, Option.getD_some]
      apply List.mem_append_right
      cases key
      exact List.mem_map_of_mem hm
    have hfalse : ¬ excluded.contains (key.symbol, key.arity) = true := by simpa using hnot
    dsimp only
    rw [ite_eq_right hfalse]
    rfl

private theorem conjunctionRoot_default (S : Sorts) (key : RootKey) (reqs : Conjunction)
    (hkey : key ∉ declaredKeys S reqs) :
    conjunctionRoot S key reqs = (defaults S reqs).map (fun reqs => fun _ => reqs) := by
  induction reqs with
  | nil => rfl
  | cons name rest ih =>
    have hhead : key ∉ ((S.lookup name).map declarationKeys).getD [] :=
      fun hm => hkey (List.mem_append_left _ hm)
    have htail : key ∉ declaredKeys S rest := fun hm => hkey (List.mem_append_right _ hm)
    simp only [conjunctionRoot, defaults, sortRoot, ih htail]
    cases hl : S.lookup name with
    | none => rfl
    | some d =>
      simp only [Option.bind_some]
      rw [declarationRoot_default d key (by simpa only [hl, Option.map_some, Option.getD_some] using hhead)]
      cases hr : d.rest <;> cases defaults S rest <;> simp [hr]

private def ordinaryRoot (ops : Decisions Conjunction) {n : Nat}
    (source target : Option (Fin n → Conjunction)) : Bool :=
  match source with
  | none => true
  | some a =>
    if (List.finRange n).any (fun i => decide (ops.classify (a i) = .empty)) then true
    else target.any fun b => (List.finRange n).all fun i => ops.includes (a i) (b i)

private theorem ordinaryRoot_correct (S : Sorts) (ops : Decisions Conjunction)
    (hlang : ops.language = conjunctionLanguage S) {n : Nat} (src dst : Option (Fin n → Conjunction)) :
    ordinaryRoot ops src dst = true ↔ ∀ t : Tuple n, RootHolds S src t → RootHolds S dst t := by
  cases src with
  | none => simp [ordinaryRoot, RootHolds]
  | some a =>
    unfold ordinaryRoot
    dsimp only
    by_cases he : ((List.finRange n).any (fun i => decide (ops.classify (a i) = .empty))) = true
    · rw [ite_eq_left he]
      obtain ⟨i, _, hi⟩ := List.any_eq_true.1 he
      have hclass := ops.classify_correct (a i)
      have hi' : ops.classify (a i) = .empty := by simpa only [decide_eq_true_eq] using hi
      rw [hi', hlang] at hclass
      change conjunctionLanguage S (a i) = ∅ at hclass
      constructor
      · intro _ t ht
        have hm := ht i
        rw [hclass] at hm
        exact hm.elim
      · intro _
        rfl
    · rw [ite_eq_right he]
      have hne (i : Fin n) : ops.classify (a i) ≠ .empty := by
        intro hi
        apply he
        exact List.any_eq_true.2 ⟨i, List.mem_finRange i, decide_eq_true hi⟩
      obtain ⟨sample, hs⟩ := sourceTuple ops a hne
      cases dst with
      | none =>
        constructor
        · intro h
          exact Bool.false_ne_true h |>.elim
        · intro h
          exact (h sample (by simpa only [Source, hlang, RootHolds] using hs)).elim
      | some b =>
        simp only [Option.any_some, List.all_eq_true, List.mem_finRange, true_implies,
          ops.includes_correct, RootHolds, ← hlang]
        constructor
        · intro h t ht i
          exact h i (ht i)
        · intro h i x hx
          have hc := h (Function.update sample i x) (update_source ops hs i hx) i
          simpa using hc

private def maxSymbolLength (keys : List RootKey) : Nat :=
  (keys.map fun key => key.symbol.length).foldr max 0

private theorem symbolLength_le {keys : List RootKey} {key : RootKey} (h : key ∈ keys) :
    key.symbol.length ≤ maxSymbolLength keys := by
  induction keys with
  | nil => cases h
  | cons k keys ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left ..
    · exact (ih h).trans (Nat.le_max_right ..)

private def freshKey (keys : List RootKey) (arity : Nat) : RootKey :=
  ⟨String.ofList (List.replicate (maxSymbolLength keys + 1) 'x'), arity⟩

private theorem freshKey_notMem (keys : List RootKey) (arity : Nat) :
    freshKey keys arity ∉ keys := by
  intro hm
  have hl := symbolLength_le hm
  simp [freshKey, String.length_ofList] at hl
  omega

private def defaultIncluded (ops : Decisions Conjunction) (source target : Option Conjunction) : Bool :=
  match source, target with
  | none, _ => true
  | some _, none => false
  | some a, some b => ops.includes a b

private theorem defaultIncluded_correct (S : Sorts) (ops : Decisions Conjunction)
    (hlang : ops.language = conjunctionLanguage S) (a b : Conjunction) (known : List RootKey)
    (hsupport : declaredKeys S a ++ declaredKeys S b ⊆ known) :
    defaultIncluded ops (defaults S a) (defaults S b) = true ↔
      ∀ t ∈ conjunctionLanguage S a, rootKey t ∉ known → t ∈ conjunctionLanguage S b := by
  have hshape (key : RootKey) (h : key ∉ known) (t : Tuple key.arity) :=
    (conjunctionRoot_correct S key a t).trans (Iff.of_eq (congrArg (fun r => RootHolds S r t)
      (conjunctionRoot_default S key a
        (fun ha => h (hsupport (List.mem_append_left _ ha))))))
  have htarget (key : RootKey) (h : key ∉ known) (t : Tuple key.arity) :=
    (conjunctionRoot_correct S key b t).trans (Iff.of_eq (congrArg (fun r => RootHolds S r t)
      (conjunctionRoot_default S key b
        (fun hb => h (hsupport (List.mem_append_right _ hb))))))
  cases hs : defaults S a with
  | none =>
    constructor
    · intro _ t ht hm
      have hn := (hshape (rootKey t) hm (rootTuple t)).1 (by simpa only [rootTerm_tuple] using ht)
      rw [hs] at hn
      exact hn.elim
    · intro _
      rfl
  | some source =>
    cases ht : defaults S b with
    | none =>
      constructor
      · intro h
        exact Bool.false_ne_true h |>.elim
      · intro h
        let k := freshKey known 0
        let t : Tuple k.arity := fun i => Fin.elim0 i
        have hk : k ∉ known := freshKey_notMem known 0
        have hsrc : rootTerm k t ∈ conjunctionLanguage S a := by
          apply (hshape k hk t).2
          rw [hs]
          exact fun i => Fin.elim0 i
        have hdst := (htarget k hk t).1 (h _ hsrc (by simpa only [rootKey_term] using hk))
        rw [ht] at hdst
        exact hdst.elim
    | some target =>
      simp only [defaultIncluded, ops.includes_correct, hlang]
      constructor
      · intro h t ht' hk
        have hm := (hshape (rootKey t) hk (rootTuple t)).1 (by simpa only [rootTerm_tuple] using ht')
        rw [hs] at hm
        have hh : rootTerm (rootKey t) (rootTuple t) ∈ conjunctionLanguage S b := by
          apply (htarget (rootKey t) hk (rootTuple t)).2
          rw [ht]
          exact fun i => h (hm i)
        simpa only [rootTerm_tuple] using hh
      · intro h t hm
        let k := freshKey known 1
        let tu : Tuple k.arity := fun _ => t
        have hk : k ∉ known := freshKey_notMem known 1
        have hsrc : rootTerm k tu ∈ conjunctionLanguage S a := by
          apply (hshape k hk tu).2
          rw [hs]
          exact fun _ => hm
        have hdst := (htarget k hk tu).1 (h _ hsrc (by simpa only [rootKey_term] using hk))
        rw [ht] at hdst
        exact hdst ⟨0, Nat.zero_lt_succ 0⟩

private def sortOtherIncludes (S : Sorts) (ops : Decisions Conjunction) (a b : Conjunction)
    (exceptionKeys : List RootKey) : Bool :=
  let keys := (declaredKeys S a ++ declaredKeys S b).dedup
  (keys.all fun key => exceptionKeys.contains key ||
    ordinaryRoot ops (conjunctionRoot S key a) (conjunctionRoot S key b)) &&
      defaultIncluded ops (defaults S a) (defaults S b)

private theorem sortOtherIncludes_correct (S : Sorts) (ops : Decisions Conjunction)
    (hlang : ops.language = conjunctionLanguage S) (a b : Conjunction) (exceptionKeys : List RootKey) :
    sortOtherIncludes S ops a b exceptionKeys = true ↔
      ∀ t ∈ conjunctionLanguage S a, rootKey t ∉ exceptionKeys → t ∈ conjunctionLanguage S b := by
  let named := declaredKeys S a ++ declaredKeys S b
  have hc := defaultIncluded_correct S ops hlang a b (named ++ exceptionKeys)
    (fun _ hk => List.mem_append_left _ hk)
  rw [sortOtherIncludes, Bool.and_eq_true_iff, hc, List.all_eq_true]
  constructor
  · rintro ⟨listed, ordinary⟩ t ht he
    by_cases hkey : rootKey t ∈ named
    · have h := listed (rootKey t) (List.mem_dedup.2 hkey)
      have hfalse : exceptionKeys.contains (rootKey t) = false := by simpa using he
      simp only [hfalse, Bool.false_or] at h
      have hr := (ordinaryRoot_correct S ops hlang _ _).1 h (rootTuple t)
      have ha := (conjunctionRoot_correct S (rootKey t) a (rootTuple t)).1
        (by simpa only [rootTerm_tuple] using ht)
      simpa only [rootTerm_tuple] using (conjunctionRoot_correct S (rootKey t) b (rootTuple t)).2 (hr ha)
    · exact ordinary t ht (fun hm => (List.mem_append.1 hm).elim hkey he)
  · intro h
    refine ⟨?_, fun t ht hm => h t ht (fun hk => hm (List.mem_append_right _ hk))⟩
    intro key _
    by_cases he : key ∈ exceptionKeys
    · simp [he]
    · have hf : exceptionKeys.contains key = false := by simpa using he
      simp only [hf, Bool.false_or]
      apply (ordinaryRoot_correct S ops hlang _ _).2
      intro t ha
      apply (conjunctionRoot_correct S key b t).1
      apply h _ ((conjunctionRoot_correct S key a t).2 ha)
      simpa only [rootKey_term] using he

/-- Use trusted source sort frontiers and compute the symbolic open-signature
remainder. The caller supplies only ordinary cardinality and inclusion decisions
for conjunction states. -/
def compileSortBackend (S : Sorts) (classify : Conjunction → Cardinality)
    (includes : Conjunction → Conjunction → Bool)
    (hcard : ∀ a, (classify a).Valid (conjunctionLanguage S a))
    (hincl : ∀ a b, includes a b = true ↔ conjunctionLanguage S a ⊆ conjunctionLanguage S b) :
    RootBackend Conjunction :=
  let ops : Decisions Conjunction := {
    language := conjunctionLanguage S
    contains := conjunctionContains S
    classify := classify
    includes := includes
    contains_correct := conjunctionContains_correct S
    classify_correct := hcard
    includes_correct := hincl
  }
  sortBackend S classify includes (sortOtherIncludes S ops) hcard hincl
    (sortOtherIncludes_correct S ops rfl)

end SortFrontier

end RwLog.Optimized.ExceptionInclusion
