import RwLog.Optimized.FailureReplay
import RwLog.Optimized.FiniteJoinPlan

/-!
# Source coverage for finite atomic joins

A checked fragment consists of a union of binary compositions. Each factor
is zero or a union of constraint-free spans with ground symbol endpoints.
The public slots are the two endpoints, and each alternative has one private
join coordinate. Every successful derivation costs two source span leaves.
-/

namespace RwLogVerified.FailureReplaySource

open RwLog RwLog.Optimized
open RwLog.Optimized.FailureReplay
open RwLog.Optimized.FiniteJoinPlan (GroundRows readRows rowPairs)

variable {V : Type} {encode : Sym → Option V} {label : V → Sym}

abbrev Rows (V : Type) := List (V × V)

private def readAtomicPair (encode : Sym → Option V) : GTerm × GTerm → Option (V × V)
  | (.sym left, .sym right) => (encode left).bind fun l => (encode right).map (fun r => (l, r))
  | _ => none

def decodePair (label : V → Sym) (p : V × V) : GTerm × GTerm :=
  (.sym (label p.1), .sym (label p.2))

private def factor (encode : Sym → Option V) (body : Rel) : Option (Rows V) :=
  (readRows body).bind fun rows => rows.mapM (readAtomicPair encode)

private theorem readAtomicPair_exact (hkeys : ∀ name key, encode name = some key → label key = name)
    {pair : GTerm × GTerm} {keys : V × V} (h : readAtomicPair encode pair = some keys) :
    decodePair label keys = pair := by
  rcases pair with ⟨l, r⟩
  cases l <;> cases r <;> try contradiction
  case sym.sym l r =>
    simp only [readAtomicPair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨left, hl, right, hr, rfl⟩ := h
    simp [decodePair, hkeys _ _ hl, hkeys _ _ hr]

private theorem factor_exact (hkeys : ∀ name key, encode name = some key → label key = name)
    {q : Rel} {keys : Rows V} (h : factor encode q = some keys) : readRows q = some (keys.map (decodePair label)) := by
  rw [factor, Option.bind_eq_some_iff] at h
  obtain ⟨rows, hr, hmap⟩ := h
  have decode {rows : GroundRows} {keys : Rows V} (h : rows.mapM (readAtomicPair encode) = some keys) :
      keys.map (decodePair label) = rows := by
    induction rows generalizing keys with
    | nil => simp at h; simp [← h]
    | cons row tail ih =>
      cases hk : readAtomicPair encode row with
      | none => simp [List.mapM_cons, hk] at h
      | some key =>
        cases ht : tail.mapM (readAtomicPair encode) with
        | none => simp [List.mapM_cons, hk, ht] at h
        | some rest =>
          simp [List.mapM_cons, hk, ht] at h
          subst keys
          rw [List.map_cons, readAtomicPair_exact hkeys hk, ih ht]
  rwa [← decode hmap] at hr

def observe (label : V → Sym) (values : Assignment 2 V) : GTerm × GTerm :=
  decodePair label (values 0, values 1)

def pin (slot : Fin 2) (value : V) : Mask 2 V := fun i => if i = slot then some value else none

@[simp] private theorem accepts_pin (i : Fin 2) (x : V) (v : Assignment 2 V) :
    Mask.Accepts (pin i x) v ↔ v i = x := by
  constructor
  · intro h
    exact h i x (by simp [pin])
  · intro h j y hj
    by_cases he : j = i
    · subst j
      simp only [pin, ite_true, Option.some.injEq] at hj
      rw [← hj]
      exact h
    · simp [pin, he] at hj

def branch (left right : Rows V) : Alternative 2 V :=
  ⟨1, 0, left.map (fun (x, key) => ⟨pin 0 x, fun _ => key, 1⟩),
    right.map (fun (key, y) => ⟨pin 1 y, fun _ => key, 1⟩)⟩

/-- Compile all supported join alternatives in source order. -/
def branches (encode : Sym → Option V) : Rel → Option (List (Alternative 2 V))
  | .zero => some []
  | .or a b => (branches encode a).bind fun l => (branches encode b).bind fun r => some (l ++ r)
  | .seq a b => (factor encode a).bind fun l => (factor encode b).bind fun r => some [branch l r]
  | _ => none

def compile (encode : Sym → Option V) (snapshotId : Nat) (q : Rel) : Option (Snapshot 2 V) :=
  (branches encode q).map (Snapshot.compile snapshotId)

private theorem factor_of_rows (hkeys : ∀ key, encode (label key) = some key)
    {q : Rel} (keys : Rows V) (h : readRows q = some (keys.map (decodePair label))) : factor encode q = some keys := by
  unfold factor
  rw [h]
  change (keys.map (decodePair label)).mapM (readAtomicPair encode) = some keys
  clear h
  induction keys with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨left, right⟩
    simp only [List.map_cons, List.mapM_cons, ih]
    simp [decodePair, readAtomicPair, hkeys]

/-- The canonical single-composition table uses the same checked recognizer
as a general union of atomic compositions. -/
theorem compile_single_join (hkeys : ∀ key, encode (label key) = some key) (id : Nat) (left right : Rows V)
    {l r : Rel} (hl : readRows l = some (left.map (decodePair label)))
    (hr : readRows r = some (right.map (decodePair label))) :
    compile encode id (.seq l r) = some (Snapshot.compile id [branch left right]) := by
  simp [compile, branches, factor_of_rows hkeys left hl, factor_of_rows hkeys right hr]

private theorem branch_holds (label : V → Sym) (hl : Function.Injective label) (left right : Rows V)
    (grade : Nat) (v : Assignment 2 V) : (branch left right).Holds grade v ↔
      2 ≤ grade ∧ observe label v ∈ (rowPairs (left.map (decodePair label))).comp (rowPairs (right.map (decodePair label))) := by
  constructor
  · rintro ⟨l, hlm, r, hrm, holds⟩
    obtain ⟨⟨x, a⟩, hx, rfl⟩ := List.mem_map.mp hlm
    obtain ⟨⟨b, y⟩, hy, rfl⟩ := List.mem_map.mp hrm
    obtain ⟨hg, hj, hleft, hright⟩ := holds
    have join : a = b := hj ⟨0, Nat.zero_lt_succ 0⟩
    have lx := (accepts_pin 0 x v).mp hleft
    have ry := (accepts_pin 1 y v).mp hright
    exact ⟨hg, .sym (label a), List.mem_map.mpr ⟨(x, a), hx, by simp [observe, decodePair, lx]⟩,
      List.mem_map.mpr ⟨(b, y), hy, by simp [observe, decodePair, ry, join]⟩⟩
  · rintro ⟨hg, middle, hleft, hright⟩
    obtain ⟨⟨x, a⟩, hx, heL⟩ := List.mem_map.mp hleft
    obtain ⟨⟨b, y⟩, hy, heR⟩ := List.mem_map.mp hright
    have lx : x = v 0 := hl (Term.sym.inj (congrArg Prod.fst heL))
    have ry : y = v 1 := hl (Term.sym.inj (congrArg Prod.snd heR))
    have join : a = b := hl (Term.sym.inj ((congrArg Prod.snd heL).trans (congrArg Prod.fst heR).symm))
    exact ⟨_, List.mem_map_of_mem hx, _, List.mem_map_of_mem hy, hg, (fun _ => join),
      (accepts_pin 0 x v).mpr lx.symm, (accepts_pin 1 y v).mpr ry.symm⟩

private theorem readRows_grade {P : Program} {q : Rel} {s : Span} {g : Nat}
    (hg : GradedDerives P g q s) {rows : GroundRows} (h : readRows q = some rows) : g = 1 := by
  induction hg generalizing rows with
  | span => rfl
  | @orl _ a b _ _ ih =>
    cases hA : readRows a with
    | none => simp [readRows, hA] at h
    | some rows => exact ih hA
  | @orr _ a b _ _ ih =>
    cases hB : readRows b with
    | none => cases readRows a <;> simp [readRows, *] at h
    | some rows => exact ih hB
  | seq | and | conv | call => contradiction

private theorem branches_grade {P : Program} {q : Rel} {s : Span} {g : Nat}
    (hg : GradedDerives P g q s) {alts : List (Alternative 2 V)} (h : branches encode q = some alts) : g = 2 := by
  induction hg generalizing alts with
  | orl hq ih =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, hr, _, _, _⟩ := h
    exact ih hr
  | orr hq ih =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, hr, _⟩ := h
    exact ih hr
  | seq l r compose ihL ihR =>
    simp only [branches, factor, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ⟨_, hleft, _⟩, _, ⟨_, hright, _⟩, _⟩ := h
    rw [readRows_grade l hleft, readRows_grade r hright]
  | span | and | conv | call => contradiction

private theorem branches_holds (hkeys : ∀ name key, encode name = some key → label key = name)
    (hl : Function.Injective label) (P : Program) (q : Rel) (grade : Nat) (v : Assignment 2 V)
    {alts : List (Alternative 2 V)} (h : branches encode q = some alts) :
    (∃ alt ∈ alts, alt.Holds grade v) ↔ 2 ≤ grade ∧ observe label v ∈ P.pairs q := by
  induction q generalizing alts with
  | zero =>
    have hn := Option.some.inj h
    subst alts
    change (∃ alt ∈ ([] : List (Alternative 2 V)), alt.Holds grade v) ↔ 2 ≤ grade ∧ observe label v ∈ (∅ : PRel)
    simp
  | or a b ihL ihR =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ls, hL, rs, hR, rfl⟩ := h
    change _ ↔ 2 ≤ grade ∧ observe label v ∈ P.pairs a ∪ P.pairs b
    simp only [List.mem_append, Set.mem_union]
    constructor
    · rintro ⟨alt, hm | hm, hg⟩
      · obtain ⟨hg, hp⟩ := (ihL hL).1 ⟨alt, hm, hg⟩
        exact ⟨hg, Or.inl hp⟩
      · obtain ⟨hg, hp⟩ := (ihR hR).1 ⟨alt, hm, hg⟩
        exact ⟨hg, Or.inr hp⟩
    · rintro ⟨hg, hz | hz⟩
      · obtain ⟨alt, ha, hd⟩ := (ihL hL).2 ⟨hg, hz⟩
        exact ⟨alt, Or.inl ha, hd⟩
      · obtain ⟨alt, ha, hd⟩ := (ihR hR).2 ⟨hg, hz⟩
        exact ⟨alt, Or.inr ha, hd⟩
  | seq a b _ _ =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ls, hL, rs, hR, rfl⟩ := h
    change _ ↔ 2 ≤ grade ∧ observe label v ∈ (P.pairs a).comp (P.pairs b)
    rw [show P.pairs a = rowPairs (ls.map (decodePair label)) from
      FiniteJoinPlan.readRows_denote (factor_exact hkeys hL) _ _,
      show P.pairs b = rowPairs (rs.map (decodePair label)) from
      FiniteJoinPlan.readRows_denote (factor_exact hkeys hR) _ _]
    simpa using branch_holds label hl ls rs grade v
  | span | and | conv | call => contradiction

private theorem levelPairs_of_fixed_grade (P : Program) (q : Rel) (grade : Nat) (point : GTerm × GTerm)
    (hfixed : ∀ (g : Nat) (s : Span), GradedDerives P g q s → g = 2) :
    point ∈ levelPairs P grade q ↔ 2 ≤ grade ∧ point ∈ P.pairs q := by
  have unionSource : (⋃ budget, levelPairs P budget q) = P.pairs q := iUnion_levelPairs P q
  constructor
  · intro h
    have hp : point ∈ P.pairs q := unionSource ▸ Set.mem_iUnion.mpr ⟨grade, h⟩
    simp only [levelPairs, Answer.pairs, Set.mem_iUnion, List.mem_map] at h
    obtain ⟨_, ⟨⟨g, s⟩, hrs, rfl⟩, _⟩ := h
    obtain ⟨hderive, hb⟩ := (mem_gradedAnswers P grade q g s).mp hrs
    exact ⟨hfixed g s hderive ▸ hb, hp⟩
  · rintro ⟨hg, hp⟩
    rw [← unionSource, Set.mem_iUnion] at hp
    obtain ⟨earlier, hp⟩ := hp
    simp only [levelPairs, Answer.pairs, Set.mem_iUnion, List.mem_map] at hp ⊢
    obtain ⟨_, ⟨⟨g, s⟩, hrs, rfl⟩, hden⟩ := hp
    have hderive := ((mem_gradedAnswers P earlier q g s).mp hrs).1
    exact ⟨s, ⟨⟨g, s⟩, (mem_gradedAnswers P grade q g s).mpr ⟨hderive, (hfixed g s hderive).symm ▸ hg⟩, rfl⟩, hden⟩

/-- The recognized table includes precisely the source pairs at every grade,
including the empty levels before a binary join can derive a pair. -/
theorem compile_sourceBridge (hkeys : ∀ name key, encode name = some key → label key = name)
    (hl : Function.Injective label) (P : Program) (q : Rel) (id : Nat) {snapshot : Snapshot 2 V}
    (h : compile encode id q = some snapshot) : SourceBridge snapshot P q (observe label) := by
  unfold compile at h
  obtain ⟨alts, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨fun grade v => ?_⟩
  rw [Snapshot.compile_correct, branches_holds hkeys hl P q grade v ha,
    levelPairs_of_fixed_grade P q grade (observe label v) (fun _ _ hd => branches_grade hd ha)]

/-- Two source leaves already cover the entire recognized query. -/
theorem compile_grade_complete (P : Program) (q : Rel) (id : Nat) {snapshot : Snapshot 2 V}
    (h : compile encode id q = some snapshot) (grade : Nat) (hg : 2 ≤ grade) :
    levelPairs P grade q = P.pairs q := by
  unfold compile at h
  obtain ⟨alts, ha, _⟩ := Option.map_eq_some_iff.mp h
  ext point
  rw [levelPairs_of_fixed_grade P q grade point (fun _ _ hd => branches_grade hd ha), and_iff_right hg]

private theorem branches_observe (hkeys : ∀ name key, encode name = some key → label key = name)
    (P : Program) (q : Rel) {alts : List (Alternative 2 V)} (h : branches encode q = some alts) :
    P.pairs q ⊆ Set.range (observe label) := by
  induction q generalizing alts with
  | zero => exact Set.empty_subset _
  | or a b ihL ihR =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, hl, _, hr, rfl⟩ := h
    exact Set.union_subset (ihL hl) (ihR hr)
  | seq a b _ _ =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨left, hl, right, hr, rfl⟩ := h
    intro point hp
    change point ∈ (P.pairs a).comp (P.pairs b) at hp
    rw [show P.pairs a = rowPairs (left.map (decodePair label)) from
      FiniteJoinPlan.readRows_denote (factor_exact hkeys hl) _ _,
      show P.pairs b = rowPairs (right.map (decodePair label)) from
      FiniteJoinPlan.readRows_denote (factor_exact hkeys hr) _ _] at hp
    obtain ⟨middle, hleft, hright⟩ := hp
    obtain ⟨⟨x, _⟩, _, hx⟩ := List.mem_map.mp hleft
    obtain ⟨⟨_, y⟩, _, hy⟩ := List.mem_map.mp hright
    refine ⟨fun i => if i = 0 then x else y, ?_⟩
    change (Term.sym (label x), Term.sym (label y)) = point
    have houtL : Term.sym (label x) = point.1 := congrArg Prod.fst hx
    have houtR : Term.sym (label y) = point.2 := congrArg Prod.snd hy
    exact Prod.ext houtL houtR
  | span | and | conv | call => contradiction

/-- Every answer of the checked fragment has both public coordinates in the
same alphabet used by the captured table. -/
theorem compile_observe (hkeys : ∀ name key, encode name = some key → label key = name)
    (P : Program) (q : Rel) (id : Nat) {snapshot : Snapshot 2 V}
    (h : compile encode id q = some snapshot) : P.pairs q ⊆ Set.range (observe label) := by
  unfold compile at h
  obtain ⟨_, ha, _⟩ := Option.map_eq_some_iff.mp h
  exact branches_observe hkeys P q ha

section Example

private def exampleCode (name : Sym) : Option Bool :=
  if name = "zero" then some false else if name = "one" then some true else none

private def exampleLabel (bit : Bool) : Sym := if bit then "one" else "zero"

private def exampleFact (l r : Sym) : Rel := .span ⟨.sym l, .sym r, []⟩

/-- The first alternative has disagreeing private keys. The second
supports `(zero,one)` when that public pair is demanded. -/
def exampleQuery : Rel := .or
  (.seq (exampleFact "one" "zero") (exampleFact "one" "zero"))
  (.seq (exampleFact "zero" "zero") (exampleFact "zero" "one"))

private theorem exampleKeys (n : Sym) (k : Bool) (h : exampleCode n = some k) : exampleLabel k = n := by
  unfold exampleCode at h
  split at h
  · rename_i hzero
    subst n
    cases h
    rfl
  · split at h
    · rename_i hone
      subst n
      cases h
      rfl
    · contradiction

private theorem exampleInjective : Function.Injective exampleLabel := by
  intro a b h
  cases a <;> cases b <;> simp_all [exampleLabel]

#guard ((compile exampleCode 0 exampleQuery).map (·.entries.length)) == some 4

/-- This compiled example agrees with both alternatives of the source at
every grade. The representation keeps their join positions separate. -/
theorem example_sourceBridge (P : Program) :
    ∃ snapshot, compile exampleCode 0 exampleQuery = some snapshot ∧
      SourceBridge snapshot P exampleQuery (observe exampleLabel) := by
  let snapshot := Snapshot.compile 0 [branch [(true, false)] [(true, false)], branch [(false, false)] [(false, true)]]
  have h : compile exampleCode 0 exampleQuery = some snapshot := rfl
  exact ⟨snapshot, h, compile_sourceBridge exampleKeys exampleInjective P exampleQuery 0 h⟩

end Example

end RwLogVerified.FailureReplaySource
