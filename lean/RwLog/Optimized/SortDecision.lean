import RwLog.Trusted.Semantics

/-!
# Ground sort and constraint decisions

A sort lookup uses the source declaration order. The first constructor and
arity case determines the checks on the children. A default is considered
only when no explicit case applies. Recursion checks smaller terms, including
for recursively declared sorts.
-/

namespace RwLog.Optimized.SortDecision

private theorem spine_child_smaller {V : Type} (term : Term V) {ctor : Sym}
    {children : List (Term V)} {child : Term V}
    (hspine : term.spine = some (ctor, children)) (hchild : child ∈ children) :
    child.size < term.size := by
  induction term generalizing ctor children with
  | var v => simp [Term.spine] at hspine
  | sym symbol =>
    simp [Term.spine] at hspine
    obtain ⟨_, rfl⟩ := hspine
    cases hchild
  | app head argument ih _ =>
    cases hhead : head.spine with
    | none => simp [Term.spine, hhead] at hspine
    | some p =>
      obtain ⟨headSymbol, earlier⟩ := p
      simp [Term.spine, hhead] at hspine
      obtain ⟨rfl, rfl⟩ := hspine
      rcases List.mem_append.mp hchild with h | h
      · have hsmaller := ih hhead h
        simp only [Term.size]
        omega
      · obtain rfl := List.mem_singleton.mp h
        simp only [Term.size]
        omega

private def Checks (P : Name → GTerm → Prop) (children : List GTerm)
    (requirements : List (Option Name)) : Prop :=
  ∀ (i : Nat) (name : Name) (child : GTerm),
    requirements[i]? = some (some name) → children[i]? = some child → P name child

private theorem checks_cons (P : Name → GTerm → Prop) (child : GTerm)
    (children : List GTerm) (requirement : Option Name) (requirements : List (Option Name)) :
    Checks P (child :: children) (requirement :: requirements) ↔
      (∀ name, requirement = some name → P name child) ∧ Checks P children requirements := by
  constructor
  · intro h
    exact ⟨fun name hn => h 0 name child (by simp [hn]) (by simp),
      fun i name t hn ht => h (i + 1) name t (by simpa using hn) (by simpa using ht)⟩
  · rintro ⟨hhead, htail⟩ i name t hn ht
    cases i with
    | zero =>
      have he : child = t := by simpa using ht
      subst t
      exact hhead name (by simpa using hn)
    | succ i => exact htail i name t (by simpa using hn) (by simpa using ht)

/-- Inspect aligned child/sort pairs in order. A child with no required
sort does not enter the recursive decision. -/
private def checkCase (children : List GTerm) (requirements : List (Option Name))
    (accept : (child : GTerm) → child ∈ children → Name → Bool) : Bool :=
  match children, requirements with
  | child :: rest, requirement :: tail =>
    (match requirement with
    | none => true
    | some name => accept child (List.mem_cons_self ..) name) &&
      checkCase rest tail (fun u hu => accept u (List.mem_cons_of_mem _ hu))
  | _, _ => true

private theorem checkCase_correct (P : Name → GTerm → Prop) (children : List GTerm)
    (requirements : List (Option Name))
    (accept : (child : GTerm) → child ∈ children → Name → Bool)
    (correct : ∀ child h name, accept child h name = true ↔ P name child) :
    checkCase children requirements accept = true ↔ Checks P children requirements := by
  induction children generalizing requirements with
  | nil => simp [checkCase, Checks]
  | cons child children ih =>
    cases requirements with
    | nil => simp [checkCase, Checks]
    | cons required requirements =>
      rw [checks_cons]
      change ((match required with
        | none => true
        | some name => accept child (List.mem_cons_self ..) name) &&
          checkCase children requirements (fun u hu => accept u (List.mem_cons_of_mem _ hu))) =
            true ↔ _
      rw [Bool.and_eq_true_iff, ih]
      · cases required <;> simp [correct]
      · intro u hu name
        exact correct u (List.mem_cons_of_mem _ hu) name

private def DefaultChecks (P : Name → GTerm → Prop) (children : List GTerm)
    (constraint : Option Name) : Prop :=
  ∀ (name : Name) (child : GTerm), constraint = some name → child ∈ children → P name child

private def checkDefault (children : List GTerm) (constraint : Option Name)
    (accept : (child : GTerm) → child ∈ children → Name → Bool) : Bool :=
  match constraint with
  | none => true
  | some name => children.attach.all fun arg => accept arg.val arg.property name

private theorem checkDefault_correct (P : Name → GTerm → Prop) (children : List GTerm)
    (constraint : Option Name)
    (accept : (child : GTerm) → child ∈ children → Name → Bool)
    (correct : ∀ child h name, accept child h name = true ↔ P name child) :
    checkDefault children constraint accept = true ↔ DefaultChecks P children constraint := by
  cases constraint with
  | none => simp [checkDefault, DefaultChecks]
  | some name =>
    simp only [checkDefault, List.all_eq_true, DefaultChecks]
    constructor
    · intro h other child hname hchild
      cases hname
      exact (correct child hchild name).mp (h ⟨child, hchild⟩ (List.mem_attach ..))
    · intro h arg _
      exact (correct arg.val arg.property name).mpr (h name arg.val rfl arg.property)

private def DeclarationHolds (P : Name → GTerm → Prop) (d : SortDef) (ctor : Sym)
    (children : List GTerm) : Prop :=
  match d.caseOf ctor children.length with
  | some requirements => Checks P children requirements
  | none =>
    match d.rest with
    | none => False
    | some (excluded, constraint) =>
      (ctor, children.length) ∉ excluded ∧ DefaultChecks P children constraint

private def checkDeclaration (d : SortDef) (ctor : Sym) (children : List GTerm)
    (accept : (child : GTerm) → child ∈ children → Name → Bool) : Bool :=
  match d.caseOf ctor children.length with
  | some requirements => checkCase children requirements accept
  | none =>
    match d.rest with
    | none => false
    | some (excluded, constraint) =>
      !(excluded.contains (ctor, children.length)) && checkDefault children constraint accept

private theorem checkDeclaration_correct (P : Name → GTerm → Prop) (d : SortDef)
    (ctor : Sym) (children : List GTerm)
    (accept : (child : GTerm) → child ∈ children → Name → Bool)
    (correct : ∀ child h name, accept child h name = true ↔ P name child) :
    checkDeclaration d ctor children accept = true ↔ DeclarationHolds P d ctor children := by
  unfold checkDeclaration DeclarationHolds
  split
  · exact checkCase_correct P children _ accept correct
  · cases d.rest with
    | none => simp
    | some pair =>
      obtain ⟨excluded, constraint⟩ := pair
      simp [checkDefault_correct P children constraint accept correct]

private theorem declarationHolds_iff_mem (S : Sorts) {name : Name} {term : GTerm}
    {d : SortDef} {ctor : Sym} {children : List GTerm}
    (hlookup : S.lookup name = some d) (hspine : term.spine = some (ctor, children)) :
    DeclarationHolds (Sorts.Mem S) d ctor children ↔ Sorts.Mem S name term := by
  constructor
  · unfold DeclarationHolds
    split
    · rename_i requirements hcase
      exact fun hm => .case hlookup hspine hcase hm
    · rename_i hcase
      split
      · exact False.elim
      · rename_i excluded constraint hrest
        exact fun ⟨hex, hm⟩ => .rest hlookup hspine hcase hrest hex hm
  · intro h
    cases h with
    | case hl hs hc hm =>
      rw [hlookup] at hl
      cases hl
      rw [hspine] at hs
      cases hs
      simpa only [DeclarationHolds, hc, Checks] using hm
    | rest hl hs hc hr he hm =>
      rw [hlookup] at hl
      cases hl
      rw [hspine] at hs
      cases hs
      simp only [DeclarationHolds, hc, hr]
      exact ⟨he, hm⟩

/-- Decide whether a ground term belongs to a named source sort. The
constructor table and the sort table are read using the source lookups. -/
def contains (S : Sorts) (name : Name) (term : GTerm) : Bool :=
  match S.lookup name with
  | none => false
  | some d =>
    match _hspine : term.spine with
    | none => false
    | some (ctor, children) =>
      checkDeclaration d ctor children fun child _ childSort => contains S childSort child
termination_by term.size
decreasing_by exact spine_child_smaller term _hspine ‹child ∈ children›

theorem contains_iff_mem (S : Sorts) (name : Name) (term : GTerm) :
    contains S name term = true ↔ Sorts.Mem S name term := by
  rw [contains]
  split
  · rename_i hlookup
    constructor
    · simp
    · intro h
      cases h <;> simp_all
  · rename_i d hlookup
    split
    · rename_i hspine
      constructor
      · simp
      · intro h
        cases h <;> simp_all
    · rename_i ctor children hspine
      rw [← declarationHolds_iff_mem S hlookup hspine]
      apply checkDeclaration_correct
      intro child hchild childName
      exact contains_iff_mem S childName child
termination_by term.size
decreasing_by
  rename_i hspine
  exact spine_child_smaller term hspine hchild

/-- Ground constraints use the source sort and disequality forms. -/
def holds (S : Sorts) : GTerm → Bool
  | .app (.sym n) t => contains S n t
  | .app (.app (.sym f) t) u => decide (f = neSym ∧ t ≠ u)
  | _ => false

theorem holds_iff (S : Sorts) (constraint : GTerm) :
    holds S constraint = true ↔ Sorts.Holds S constraint := by
  cases constraint with
  | var impossible => cases impossible
  | sym symbol => simp [holds, Sorts.Holds]
  | app head tail =>
    cases head with
    | var impossible => cases impossible
    | sym sort => exact contains_iff_mem S sort tail
    | app operator argument =>
      cases operator with
      | var impossible => cases impossible
      | sym symbol => simp [holds, Sorts.Holds]
      | app left right => simp [holds, Sorts.Holds]

section Examples

private def exampleSorts : Sorts :=
  [("nat", ⟨[("z", []), ("s", [some "nat"])], none⟩),
   ("selected", ⟨[("f", [some "nat"]), ("f", [none]), ("z", [])],
      some ([("z", 0), ("blocked", 1)], none)⟩),
   ("selected", ⟨[], some ([], none)⟩),
   ("walk", ⟨[("z", [])], some ([], some "walk")⟩)]

#guard contains exampleSorts "selected" (.sym "z")
#guard contains exampleSorts "selected" (Term.mk "f" [.sym "z"])
#guard !(contains exampleSorts "selected" (Term.mk "f" [.sym "other"]))
#guard contains exampleSorts "selected" (Term.mk "f" [.sym "other", .sym "other"])
#guard !(contains exampleSorts "selected" (Term.mk "blocked" [.sym "z"]))
#guard contains exampleSorts "selected" (.sym "blocked")
#guard contains exampleSorts "walk" (Term.mk "f" [Term.mk "f" [.sym "z"]])
#guard !(contains exampleSorts "missing" (.sym "z"))
#guard holds exampleSorts (Term.mk "!=" [.sym "z", Term.mk "s" [.sym "z"]])
#guard !(holds exampleSorts (Term.mk "!=" [.sym "z", .sym "z"]))
#guard !(holds exampleSorts (Term.mk "other" [.sym "z", .sym "z"]))

end Examples

end RwLog.Optimized.SortDecision
