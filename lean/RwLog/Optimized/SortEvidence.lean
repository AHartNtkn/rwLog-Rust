import RwLog.Optimized.Validation

/-!
# Sort evidence from empty, singleton, and finite exclusion declarations

The recognizer respects first declarations and explicit cases before defaults.
Each recognized sort is empty, one atom, or all terms whose constructor and
arity avoid a finite list. These shapes are closed under finite intersection.
-/

namespace RwLog.Optimized.SortEvidence

abbrev Key := Sym × Nat

/-- The constructor and arity of a ground term. -/
def rootKey : GTerm → Key
  | .sym f => (f, 0)
  | .app head _ => ((rootKey head).1, (rootKey head).2 + 1)
  | .var v => nomatch v

private theorem spine_root (t : GTerm) :
    ∃ args, t.spine = some ((rootKey t).1, args) ∧ (rootKey t).2 = args.length := by
  induction t with
  | var v => cases v
  | sym f => exact ⟨[], rfl, rfl⟩
  | app head arg ih _ =>
    obtain ⟨children, hspine, hlen⟩ := ih
    exact ⟨children ++ [arg], by simp [Term.spine, rootKey, hspine], by simp [rootKey, hlen]⟩

private theorem rootKey_of_spine {term : GTerm} {f : Sym} {args : List GTerm}
    (h : term.spine = some (f, args)) : rootKey term = (f, args.length) := by
  obtain ⟨children, hs, hlen⟩ := spine_root term
  rw [h, Option.some.injEq, Prod.mk.injEq] at hs
  exact Prod.ext hs.1.symm (hlen.trans (congrArg List.length hs.2.symm))

private theorem eq_sym_of_spine {term : GTerm} {f : Sym} (h : term.spine = some (f, [])) :
    term = .sym f := by
  cases term with
  | var v => cases v
  | sym g => simpa [Term.spine] using h
  | app head arg =>
    obtain ⟨children, hs, _⟩ := spine_root head
    simp [Term.spine, hs] at h

inductive Shape where
  | empty
  | singleton (symbol : Sym)
  | outside (excluded : List Key)
  deriving DecidableEq, Repr

/-- The exact set described by a recognized shape. -/
def Shape.den : Shape → Set GTerm
  | .empty => ∅
  | .singleton f => {Term.sym f}
  | .outside excluded => {term | rootKey term ∉ excluded}

/-- Intersect two shapes with no enumeration of either language. -/
def Shape.intersect : Shape → Shape → Shape
  | .empty, _ | _, .empty => .empty
  | .singleton f, .singleton g => if f = g then .singleton f else .empty
  | .singleton f, .outside ex | .outside ex, .singleton f =>
    if (f, 0) ∈ ex then .empty else .singleton f
  | .outside ex, .outside ey => .outside (ex ++ ey)

theorem Shape.den_intersect (left right : Shape) :
    (left.intersect right).den = left.den ∩ right.den := by
  ext term
  cases left <;> cases right <;> simp [Shape.intersect, Shape.den]
  case singleton.singleton f g =>
    by_cases h : f = g
    · subst g
      simp
    · constructor
      · simp [h]
      · rintro ⟨rfl, he⟩
        exact (h (Term.sym.inj he)).elim
  case singleton.outside f ex =>
    by_cases h : (f, 0) ∈ ex
    · constructor
      · simp [h]
      · rintro ⟨rfl, hn⟩
        exact (hn h).elim
    · simp only [ite_eq_right h, Set.mem_singleton_iff]
      exact ⟨fun e => ⟨e, e.symm ▸ h⟩, And.left⟩
  case outside.singleton ex f =>
    by_cases h : (f, 0) ∈ ex
    · constructor
      · simp [h]
      · rintro ⟨hn, rfl⟩
        exact (hn h).elim
    · simp only [ite_eq_right h, Set.mem_singleton_iff]
      exact ⟨fun e => ⟨e.symm ▸ h, e⟩, And.right⟩


private theorem arity_le_sum (excluded : List Key) {k : Key} (h : k ∈ excluded) :
    k.2 ≤ (excluded.map Prod.snd).sum := by
  induction excluded with
  | nil => simp at h
  | cons key rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.sum_cons]
    · have hh := ih h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A finite list of excluded constructor/arity keys leaves infinitely many
terms, even for a fixed constructor. -/
theorem outside_infinite (excluded : List Key) : (Shape.outside excluded).den.Infinite := by
  let offset := (excluded.map Prod.snd).sum + 1
  let term (i : Nat) : GTerm := Term.mk "" (List.replicate (offset + i) (.sym ""))
  have hkey (i : Nat) : rootKey (term i) = ("", offset + i) := by
    have h := rootKey_of_spine (Term.spine_mk (V := Empty) "" (List.replicate (offset + i) (.sym "")))
    simpa only [List.length_replicate] using h
  have hinj : Function.Injective term := by
    intro i j h
    have hk := congrArg rootKey h
    rw [hkey i, hkey j, Prod.mk.injEq] at hk
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  change rootKey (term i) ∉ excluded
  rw [hkey]
  intro h
  have hb := arity_le_sum excluded h
  dsimp only [offset] at hb ⊢
  change (excluded.map Prod.snd).sum + 1 + i ≤ (excluded.map Prod.snd).sum at hb
  omega


private def unrestricted (d : SortDef) : Bool :=
  d.cases.all fun row => row.2.all Option.isNone

private def activeExclusions (d : SortDef) (excluded : List Key) : List Key :=
  excluded.filter fun key => (d.caseOf key.1 key.2).isNone

/-- Recognize one declaration. An unrestricted explicit case overrides the
matching exclusion in the default, exactly as in the source lookup. -/
def classify (d : SortDef) : Option Shape :=
  match d.rest with
  | some (excluded, none) =>
    if unrestricted d then some (.outside (activeExclusions d excluded)) else none
  | some (_, some _) => none
  | none =>
    match d.cases with
    | [] => some .empty
    | (symbol, []) :: tail =>
      if tail.all (fun row => decide (row = (symbol, []))) then some (.singleton symbol) else none
    | (_, _ :: _) :: _ => none

private theorem empty_correct {S : Sorts} {n : Name} {d : SortDef}
    (hl : S.lookup n = some d) (hc : d.cases = []) (hr : d.rest = none) (term : GTerm) :
    S.Mem n term ↔ term ∈ Shape.empty.den := by
  constructor
  · intro h
    cases h with
    | case lookup _ found _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      simp [SortDef.caseOf, hc] at found
    | rest lookup _ _ rest _ _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      simp [hr] at rest
  · simp [Shape.den]

private theorem atom_correct {S : Sorts} {n : Name} {d : SortDef} (symbol : Sym)
    (hl : S.lookup n = some d) (hr : d.rest = none)
    {tail : List (Sym × List (Option Name))} (hcases : d.cases = (symbol, []) :: tail)
    (hall : ∀ row ∈ tail, row = (symbol, [])) (term : GTerm) :
    S.Mem n term ↔ term ∈ (Shape.singleton symbol).den := by
  constructor
  · intro h
    cases h with
    | case lookup hs hc _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      unfold SortDef.caseOf at hc
      obtain ⟨row, hrow, _⟩ := Option.map_eq_some_iff.mp hc
      have hm := List.mem_of_find?_eq_some hrow
      rw [hcases, List.mem_cons] at hm
      have he : row = (symbol, []) := hm.elim id (hall row)
      subst row
      have hkey := List.find?_some hrow
      simp only [decide_eq_true_eq, List.length_nil] at hkey
      obtain ⟨rfl, hempty⟩ := hkey
      have hn := List.length_eq_zero_iff.mp hempty.symm
      rw [hn] at hs
      exact Set.mem_singleton_iff.mpr (eq_sym_of_spine hs)
    | rest lookup _ _ rest _ _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      simp [hr] at rest
  · intro hterm
    change term = .sym symbol at hterm
    subst term
    refine .case hl (f := symbol) (ts := []) (as := []) rfl ?_ ?_
    · simp [SortDef.caseOf, hcases]
    · simp

private theorem no_required_children {d : SortDef} (h : unrestricted d = true)
    {ctor : Sym} {arity : Nat} {requirements : List (Option Name)}
    (hc : d.caseOf ctor arity = some requirements) (i : Nat) (n : Name) :
    requirements[i]? ≠ some (some n) := by
  unfold SortDef.caseOf at hc
  obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hm := List.mem_of_find?_eq_some hrow
  have hrow' := (List.all_eq_true.mp h) row hm
  intro he
  have hmem := List.mem_of_getElem? he
  have hnone := (List.all_eq_true.mp hrow') (some n) hmem
  contradiction

private theorem outside_correct {S : Sorts} {n : Name} {d : SortDef} {ex : List Key}
    (hl : S.lookup n = some d) (hr : d.rest = some (ex, none)) (hu : unrestricted d = true)
    (term : GTerm) : S.Mem n term ↔ term ∈ (Shape.outside (activeExclusions d ex)).den := by
  change S.Mem n term ↔ rootKey term ∉ activeExclusions d ex
  constructor
  · intro h
    cases h with
    | case lookup hs hc _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      rw [rootKey_of_spine hs]
      simp [activeExclusions, hc]
    | rest lookup hs _ hrest hex _ =>
      rw [hl, Option.some.injEq] at lookup
      subst d
      rw [hr, Option.some.injEq, Prod.mk.injEq] at hrest
      rw [rootKey_of_spine hs]
      simp [activeExclusions, hrest.1, hex]
  · intro h
    obtain ⟨children, hs, hlen⟩ := spine_root term
    have hk : rootKey term = ((rootKey term).1, children.length) := Prod.ext rfl hlen
    rw [hk] at h
    cases hc : d.caseOf (rootKey term).1 children.length with
    | none =>
      refine .rest hl hs hc hr ?_ ?_
      · simpa [activeExclusions, hc] using h
      · simp
    | some req =>
      exact .case hl hs hc (fun i m _ he _ => (no_required_children hu hc i m he).elim)

/-- The chosen shape gives the exact interpretation of the active source
sort, including priority between explicit cases and defaults. -/
theorem classify_correct {S : Sorts} {n : Name} {d : SortDef} {shape : Shape}
    (hl : S.lookup n = some d) (h : classify d = some shape) (term : GTerm) :
    S.Mem n term ↔ term ∈ shape.den := by
  cases hr : d.rest with
  | some rest =>
    obtain ⟨ex, requirement⟩ := rest
    cases requirement with
    | none =>
      by_cases hu : unrestricted d = true
      · simp [classify, hr, hu] at h
        subst shape
        exact outside_correct hl hr hu term
      · simp [classify, hr, hu] at h
    | some req => simp [classify, hr] at h
  | none =>
    cases hc : d.cases with
    | nil =>
      simp [classify, hr, hc] at h
      subst shape
      exact empty_correct hl hc hr term
    | cons row tail =>
      obtain ⟨symbol, children⟩ := row
      cases children with
      | nil =>
        by_cases ha : tail.all (fun row => decide (row = (symbol, []))) = true
        · simp [classify, hr, hc, ha] at h
          subst shape
          exact atom_correct symbol hl hr hc
            (fun row hm => decide_eq_true_eq.mp ((List.all_eq_true.mp ha) row hm)) term
        · simp [classify, hr, hc, ha] at h
      | cons child children => simp [classify, hr, hc] at h


/-- Select the first declaration of a name. An undeclared name is empty. -/
def classifyName (S : Sorts) (n : Name) : Option Shape :=
  match S.lookup n with
  | none => some .empty
  | some d => classify d

theorem classifyName_correct {S : Sorts} {n : Name} {shape : Shape}
    (h : classifyName S n = some shape) (term : GTerm) : S.Mem n term ↔ term ∈ shape.den := by
  cases hl : S.lookup n with
  | none =>
    simp [classifyName, hl] at h
    subst shape
    constructor
    · intro hm
      cases hm <;> simp_all
    · simp [Shape.den]
  | some d => exact classify_correct hl (by simpa [classifyName, hl] using h) term

/-- Check the first declaration of each name in the table. -/
def recognizes (S : Sorts) : Bool :=
  (S.map Prod.fst).eraseDups.all fun name => (classifyName S name).isSome

theorem recognizes_iff (S : Sorts) : recognizes S = true ↔
    ∀ n d, S.lookup n = some d → (classify d).isSome = true := by
  rw [recognizes, List.all_eq_true]
  constructor
  · intro h n d hl
    have hm : n ∈ (S.map Prod.fst).eraseDups := by
      obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp hl
      simp
    simpa only [classifyName, hl] using h n hm
  · intro h n _
    cases hl : S.lookup n with
    | none => simp [classifyName, hl]
    | some d => simpa only [classifyName, hl] using h n d hl

/-- Classify a selected finite intersection. Unsupported active declarations
produce `none` for this classifier. -/
def intersection (S : Sorts) : List Name → Option Shape
  | [] => some (.outside [])
  | n :: ns => do
    let head ← classifyName S n
    let tail ← intersection S ns
    return head.intersect tail

theorem intersection_correct {S : Sorts} {ns : List Name} {shape : Shape}
    (h : intersection S ns = some shape) : shape.den = {t : GTerm | ∀ n ∈ ns, S.Mem n t} := by
  induction ns generalizing shape with
  | nil =>
    simp [intersection] at h
    subst shape
    ext term
    simp [Shape.den]
  | cons n ns ih =>
    cases hhead : classifyName S n with
    | none => simp [intersection, hhead] at h
    | some head =>
      cases htail : intersection S ns with
      | none => simp [intersection, hhead, htail] at h
      | some tail =>
        simp [intersection, hhead, htail] at h
        subst shape
        rw [Shape.den_intersect, ih htail]
        ext term
        simp [← classifyName_correct hhead term]

private theorem intersection_exists {S : Sorts} (h : recognizes S = true) (ns : List Name) :
    ∃ shape, intersection S ns = some shape := by
  induction ns with
  | nil => exact ⟨.outside [], rfl⟩
  | cons n ns ih =>
    obtain ⟨tail, ht⟩ := ih
    cases hl : S.lookup n with
    | none => exact ⟨.empty, by simp [intersection, classifyName, hl, ht, Shape.intersect]⟩
    | some d =>
      have hd := (recognizes_iff S).mp h n d hl
      cases hc : classify d with
      | none => simp [hc] at hd
      | some head => exact ⟨head.intersect tail, by simp [intersection, classifyName, hl, hc, ht]⟩

/-- Every finite intersection of a recognized table is empty, a singleton,
or infinite, which is the trusted source sort condition. -/
theorem wellFormed_of_recognizes {S : Sorts} (h : recognizes S = true) : S.WellFormed := by
  intro ns
  obtain ⟨shape, hs⟩ := intersection_exists h ns
  rw [← intersection_correct hs]
  cases shape with
  | empty => exact Or.inl rfl
  | singleton f => exact Or.inr (Or.inl ⟨.sym f, rfl⟩)
  | outside ex => exact Or.inr (Or.inr (outside_infinite ex))

/-- Compute the sort proof that the existing source validation consumes. -/
def evidence (S : Sorts) : Option (PLift S.WellFormed) :=
  if h : recognizes S = true then some ⟨wellFormed_of_recognizes h⟩ else none

/-- Check source syntax, with automatic evidence on the recognized fragment. -/
def validate (P : Program) (q : Rel) : (status : Validation.Status) × Validation.Checked P q status :=
  Validation.check P q (evidence P.sorts)


/-- On the recognized fragment, the existing checker has all the sort
evidence it needs to give the source well-formedness verdict. -/
theorem validate_valid_iff {P : Program} {q : Rel} (h : recognizes P.sorts = true) :
    (validate P q).1 = .valid ↔ P.WellFormed q := by
  constructor
  · intro hs
    have proof := (validate P q).2
    rw [hs] at proof
    cases proof with
    | valid hw => exact hw
  · intro hw
    simpa [validate, evidence, h] using Validation.check_accepts_of_wellFormed hw (wellFormed_of_recognizes h)

section Examples

private def atom : SortDef := ⟨[("a", []), ("a", [])], none⟩
private def outside : SortDef :=
  ⟨[("f", [none]), ("a", [])], some ([("f", 1), ("f", 2), ("a", 0)], none)⟩
private def withoutAtom : SortDef := ⟨[], some ([("a", 0)], none)⟩
private def unsupported : SortDef := ⟨[("f", [some "a"])], some ([], none)⟩
private def twoAtoms : SortDef := ⟨[("a", []), ("b", [])], none⟩
private def table : Sorts :=
  [("atom", atom), ("outside", outside), ("withoutAtom", withoutAtom), ("atom", unsupported)]

#guard classify ⟨[], none⟩ = some .empty
#guard classify atom = some (.singleton "a")
#guard classify outside = some (.outside [("f", 2)])
#guard classify unsupported = none
#guard classify twoAtoms = none
#guard classify ⟨[], some ([], some "a")⟩ = none
#guard recognizes table
#guard !(recognizes (("atom", unsupported) :: table))
#guard intersection table ["atom", "outside"] = some (.singleton "a")
#guard intersection table ["atom", "withoutAtom"] = some .empty
#guard intersection table ["outside", "withoutAtom"] = some (.outside [("f", 2), ("a", 0)])
#guard intersection table ["absent"] = some .empty
#guard (validate ⟨[], table⟩ .zero).1 = .valid
#guard (validate ⟨[], [("atom", unsupported)]⟩ .zero).1 = .needsSortEvidence

end Examples

end RwLog.Optimized.SortEvidence
