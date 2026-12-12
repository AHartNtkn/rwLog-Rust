import RwLog.Runtime.DemandSemantics
import RwLog.Optimized.EpochTrace

/-! Replacement of unresolved calls by an upper relation separates the
derivations that still need a call from the call-free part. -/

namespace RwLog.Runtime.OpenCalls

open Optimized

/-- A satisfying branch may use an unresolved call. Its other premises
may use any values from unresolved calls and must use the same witnesses. -/
inductive Possible (M : Interp) : Graph → Assignment → Prop where
  | call {name left right σ} : Possible M (.call name left right) σ
  | choiceLeft {left right σ} : Possible M left σ → Possible M (.choice left right) σ
  | choiceRight {left right σ} : Possible M right σ → Possible M (.choice left right) σ
  | bothLeft {left right σ} : Possible M left σ → right.holds M ⊤ σ → Possible M (.both left right) σ
  | bothRight {left right σ} : left.holds M ⊤ σ → Possible M right σ → Possible M (.both left right) σ
  | hide {count body σ} {locals : Fin count → GTerm} : Possible M body (σ.enter locals) →
      Possible M (.hide count body) σ

private theorem holds_widens {M N : Interp} (included : M ≤ N) (env : Name → PRel) :
    ∀ (graph : Graph) (σ : Assignment), graph.holds M env σ → graph.holds N env σ
  | .empty, _, h => h
  | .unit, _, h => h
  | .equation _ _, _, h => h
  | .domain _, _, h => included h
  | .call _ _ _, _, h => h
  | .choice left right, σ, h =>
    h.imp (holds_widens included env left σ) (holds_widens included env right σ)
  | .both left right, σ, h =>
    ⟨holds_widens included env left σ h.1, holds_widens included env right σ h.2⟩
  | .hide _ body, σ, ⟨locals, h⟩ =>
    ⟨locals, holds_widens included env body (σ.enter locals) h⟩

/-- Widening guard membership keeps every branch witnessed with an
unresolved call and the same local assignment. -/
theorem Possible.interp_mono {M N : Interp} (included : M ≤ N) {graph : Graph} {σ : Assignment}
    (possible : Possible M graph σ) : Possible N graph σ := by
  induction possible with
  | call => exact .call
  | choiceLeft _ left => exact .choiceLeft left
  | choiceRight _ right => exact .choiceRight right
  | bothLeft _ right left => exact .bothLeft left (holds_widens included ⊤ _ _ right)
  | bothRight left _ right => exact .bothRight (holds_widens included ⊤ _ _ left) right
  | hide _ found => exact .hide found

theorem possible_choice {M : Interp} {left right : Graph} {σ : Assignment} :
    Possible M (.choice left right) σ ↔
      Possible M left σ ∨ Possible M right σ := by
  constructor
  · intro used
    cases used with
    | choiceLeft left => exact Or.inl left
    | choiceRight right => exact Or.inr right
  · exact fun proof => proof.elim Possible.choiceLeft Possible.choiceRight

theorem possible_both {M : Interp} {left right : Graph} {σ : Assignment} :
    Possible M (.both left right) σ ↔
      (Possible M left σ ∧ right.holds M ⊤ σ) ∨
        (left.holds M ⊤ σ ∧ Possible M right σ) := by
  constructor
  · intro used
    cases used with
    | bothLeft left right => exact Or.inl ⟨left, right⟩
    | bothRight left right => exact Or.inr ⟨left, right⟩
  · rintro (⟨left, right⟩ | ⟨left, right⟩)
    · exact .bothLeft left right
    · exact .bothRight left right

theorem possible_hide {M : Interp} {body : Graph} {count : Nat} {σ : Assignment} :
    Possible M (.hide count body) σ ↔ ∃ localValues : Fin count → GTerm,
      Possible M body (σ.enter localValues) := by
  constructor
  · intro used
    cases used with
    | hide found => exact ⟨_, found⟩
  · rintro ⟨_, found⟩
    exact .hide found

theorem upper {M : Interp} {graph : Graph} {σ : Assignment} (possible : Possible M graph σ) :
    graph.holds M ⊤ σ := by
  induction possible with
  | call => trivial
  | choiceLeft _ proof => exact .inl proof
  | choiceRight _ proof => exact .inr proof
  | bothLeft _ right left => exact ⟨left, right⟩
  | bothRight left _ right => exact ⟨left, right⟩
  | hide _ proof => exact ⟨_, proof⟩

/-- Every satisfying assignment either has a call-free derivation or
belongs to the upper relation for branches using unresolved calls. -/
theorem split {M : Interp} (env : Name → PRel) (graph : Graph) (σ : Assignment)
    (member : graph.holds M env σ) : graph.holds M ⊥ σ ∨ Possible M graph σ := by
  induction graph generalizing σ with
  | empty | unit | equation | domain => exact .inl member
  | call => exact .inr .call
  | choice left right ihLeft ihRight =>
    rcases member with lhs | rhs
    · exact (ihLeft σ lhs).elim (fun clean => .inl (.inl clean)) (fun openCall => .inr (.choiceLeft openCall))
    · exact (ihRight σ rhs).elim (fun clean => .inl (.inr clean)) (fun openCall => .inr (.choiceRight openCall))
  | both left right ihLeft ihRight =>
    rcases ihLeft σ member.1 with cleanLeft | openLeft
    · rcases ihRight σ member.2 with cleanRight | openRight
      · exact .inl ⟨cleanLeft, cleanRight⟩
      · exact .inr (.bothRight (left.holds_mono M le_top σ member.1) openRight)
    · exact .inr (.bothLeft openLeft (right.holds_mono M le_top σ member.2))
  | hide count body ih =>
    obtain ⟨locals, found⟩ := member
    exact (ih (σ.enter locals) found).elim (fun clean => .inl ⟨locals, clean⟩) (fun openCall => .inr (.hide openCall))

/-- An empty upper observation of the call-dependent branches certifies
that the call-free producer covers the exact demand. -/
theorem exact_of_empty {M : Interp} (env : Name → PRel) (graph : Graph) (key : DemandSemantics.Bindings)
    (refuted : ∀ σ, DemandSemantics.Holds key σ → ¬ Possible M graph σ)
    (σ : Assignment) (requested : DemandSemantics.Holds key σ) :
    graph.holds M env σ ↔ graph.holds M ⊥ σ :=
  ⟨fun member => (split env graph σ member).resolve_right (refuted σ requested),
    fun clean => graph.holds_mono M bot_le σ clean⟩

private def Marked (M : Interp) (marked : Bool) (graph : Graph) (σ : Assignment) : Prop :=
  if marked then Possible M graph σ else graph.holds M ⊤ σ

private theorem marked_choice {M : Interp} {marked : Bool} {a b : Graph} {σ : Assignment}
    (found : Marked M marked (.choice a b) σ) : Marked M marked a σ ∨ Marked M marked b σ := by
  cases marked with
  | false => exact found
  | true =>
    change Possible M (.choice a b) σ at found
    cases found with
    | choiceLeft left => exact .inl left
    | choiceRight right => exact .inr right

private theorem marked_both {M : Interp} {marked : Bool} {a b : Graph} {σ : Assignment}
    (found : Marked M marked (.both a b) σ) :
    ∃ left right : Bool, (left || right) = marked ∧ Marked M left a σ ∧ Marked M right b σ := by
  cases marked with
  | false => exact ⟨false, false, rfl, found.1, found.2⟩
  | true =>
    change Possible M (.both a b) σ at found
    cases found with
    | bothLeft left right => exact ⟨true, false, rfl, left, right⟩
    | bothRight left right => exact ⟨false, true, rfl, left, right⟩

private theorem marked_hide {M : Interp} {marked : Bool} {n : Nat} {g : Graph} {σ : Assignment}
    (found : Marked M marked (.hide n g) σ) : ∃ χ : Fin n → GTerm, Marked M marked g (σ.enter χ) := by
  cases marked with
  | false => exact found
  | true =>
    change Possible M (.hide n g) σ at found
    cases found with
    | hide body => exact ⟨_, body⟩

private theorem guards_cannot_call {M : Interp} (cs : Store) (rename : Nat → Nat) (σ : Assignment) :
    ¬ Possible M (cs.foldr (fun t rest => .both (.domain (t.rename rename)) rest) .unit) σ := by
  induction cs with
  | nil => intro found; cases found
  | cons c cs ih =>
    intro found
    change Possible M (.both (.domain (c.rename rename)) _) σ at found
    cases found with
    | bothLeft domain _ => cases domain
    | bothRight _ tail => exact ih tail

private theorem span_cannot_call {M : Interp} (s : Span) (l r : Nat) (σ : Assignment) :
    ¬ Possible M (compileWith l r (.span s)) σ := by
  rw [compileWith_span_eq, possible_hide]
  rintro ⟨_, inside⟩
  cases inside with
  | bothLeft first _ => cases first
  | bothRight _ rest =>
    cases rest with
    | bothLeft second _ => cases second
    | bothRight _ guards => exact guards_cannot_call s.c _ _ guards

/-- A source relation's marked branches depend only on the two exposed ports. -/
theorem possible_compile_congr (M : Interp) (q : Rel) (l r l' r' : Nat) (σ τ : Assignment)
    (left : σ l = τ l') (right : σ r = τ r') :
    Possible M (compileWith l r q) σ ↔ Possible M (compileWith l' r' q) τ := by
  induction q generalizing l r l' r' σ τ with
  | zero => constructor <;> intro found <;> cases found
  | span s => exact iff_of_false (span_cannot_call s l r σ) (span_cannot_call s l' r' τ)
  | call _ => exact ⟨fun _ => .call, fun _ => .call⟩
  | conv _ ih => exact ih r l r' l' σ τ right left
  | or a b ihA ihB =>
    simp only [compileWith, possible_choice, ihA l r l' r' σ τ left right, ihB l r l' r' σ τ left right]
  | and a b ihA ihB =>
    simp only [compileWith, possible_both, ihA l r l' r' σ τ left right, ihB l r l' r' σ τ left right,
      compileWith_holds, left, right]
  | seq a b ihA ihB =>
    simp only [compileWith, possible_hide, possible_both]
    refine exists_congr fun χ => ?_
    have middle : (σ.enter χ) 0 = (τ.enter χ) 0 := by simp [Assignment.enter]
    rw [ihA (l + 1) 0 (l' + 1) 0 (σ.enter χ) (τ.enter χ) (by simpa using left) middle,
      ihB 0 (r + 1) 0 (r' + 1) (σ.enter χ) (τ.enter χ) middle (by simpa using right)]
    simp only [compileWith_holds, Assignment.enter_outer, middle, left, right]

def possiblePairs (M : Interp) (q : Rel) : PRel :=
  {pair | ∃ σ : Assignment, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ Possible M (compileGraph q) σ}

theorem possible_compile_pairs (M : Interp) (q : Rel) (l r : Nat) (σ : Assignment) :
    Possible M (compileWith l r q) σ ↔ (σ l, σ r) ∈ possiblePairs M q := by
  constructor
  · intro found
    let τ : Assignment := fun i => if i = 0 then σ l else σ r
    have left : σ l = τ 0 := by simp [τ]
    have right : σ r = τ 1 := by simp [τ]
    exact ⟨τ, left.symm, right.symm, (possible_compile_congr M q l r 0 1 σ τ left right).mp found⟩
  · rintro ⟨τ, left, right, found⟩
    exact (possible_compile_congr M q l r 0 1 σ τ left.symm right.symm).mpr found

open EpochNormalize in
private def ProductOf (products : List (List Rel)) (marked : Bool) (left right : GTerm) : Prop :=
  ∃ p ∈ products, (∃ store : GStore, (left, right, store) ∈ denote ⊤ (toRel p)) ∧
    (marked = true → (toRel p).calls ≠ [])

open EpochNormalize in
private theorem product_of_merge {left right : List (List Rel)} {ml mr : Bool} {x y u v : GTerm}
    (merge : List Rel → List Rel → Option (List Rel)) (L : ProductOf left ml x y) (R : ProductOf right mr u v)
    (retains : ∀ p q : List Rel, (∃ A : GStore, (x, y, A) ∈ denote ⊤ (toRel p)) →
      (∃ B : GStore, (u, v, B) ∈ denote ⊤ (toRel q)) →
      ∃ r, merge p q = some r ∧ (∃ C : GStore, (x, v, C) ∈ denote ⊤ (toRel r)) ∧
        (toRel r).calls = (toRel p).calls ++ (toRel q).calls) :
    ProductOf (left.flatMap fun p => right.filterMap (merge p)) (ml || mr) x v := by
  obtain ⟨p, hp, leftGround, markLeft⟩ := L
  obtain ⟨q, hq, rightGround, markRight⟩ := R
  obtain ⟨r, merged, ground, calls⟩ := retains p q leftGround rightGround
  refine ⟨r, List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨q, hq, merged⟩⟩, ground, ?_⟩
  intro marked gone
  rw [calls, List.append_eq_nil_iff] at gone
  rcases Bool.or_eq_true_iff.mp marked with used | used
  · exact markLeft used gone.1
  · exact markRight used gone.2

open EpochNormalize in
private theorem product_of_seq {left right : List (List Rel)} {ml mr : Bool} {x m y : GTerm}
    (L : ProductOf left ml x m) (R : ProductOf right mr m y) :
    ProductOf (left.flatMap fun p => right.filterMap (joinSeq p)) (ml || mr) x y := by
  apply product_of_merge joinSeq L R
  rintro p q ⟨A, foundLeft⟩ ⟨B, foundRight⟩
  obtain ⟨r, merged, ground, calls⟩ := joinSeq_witness ⊤ (x := (x, y, A ∪ B))
    ⟨m, A, B, foundLeft, foundRight, rfl⟩
  exact ⟨r, merged, ⟨A ∪ B, ground⟩, calls⟩

open EpochNormalize in
private theorem product_of_and {left right : List (List Rel)} {ml mr : Bool} {x y : GTerm}
    (L : ProductOf left ml x y) (R : ProductOf right mr x y) :
    ProductOf (left.flatMap fun p => right.filterMap (mkAnd p)) (ml || mr) x y := by
  apply product_of_merge mkAnd L R
  rintro p q ⟨A, foundLeft⟩ ⟨B, foundRight⟩
  obtain ⟨r, merged, ground, calls⟩ := mkAnd_witness ⊤ (x := (x, y, A ∪ B))
    ⟨A, B, foundLeft, foundRight, rfl⟩
  exact ⟨r, merged, ⟨A ∪ B, ground⟩, calls⟩

open EpochNormalize in
private theorem normalized_of_marked (M : Interp) (q : Rel) (neg marked : Bool) (l r : Nat) (σ : Assignment)
    (found : Marked M marked (compileWith l r q) σ) :
    ProductOf (norm neg q) marked (if neg then σ r else σ l) (if neg then σ l else σ r) := by
  induction q generalizing neg marked l r σ with
  | zero =>
    cases marked with
    | false => exact False.elim found
    | true => change Possible M .empty σ at found; cases found
  | span s =>
    cases marked with
    | false =>
      have pair := (compileWith_holds M ⊤ (.span s) l r σ).mp found
      change (σ l, σ r) ∈ s.denAt M at pair
      rw [Span.denAt_eq] at pair
      obtain ⟨store, witness, _⟩ := pair
      cases neg with
      | false => exact ⟨[.span s], by simp [norm], ⟨store, witness⟩, by simp⟩
      | true =>
        refine ⟨[.span s.swap], by simp [norm], ⟨store, ?_⟩, by simp⟩
        change (σ r, σ l, store) ∈ s.swap.den
        rw [swap_den]
        exact witness
    | true => exact (span_cannot_call s l r σ found).elim
  | call name =>
    cases neg with
    | false => exact ⟨[.call name], by simp [norm], ⟨∅, trivial⟩, by simp [toRel, RelOf.calls]⟩
    | true => exact ⟨[.conv (.call name)], by simp [norm], ⟨∅, trivial⟩, by simp [toRel, RelOf.calls]⟩
  | or a b ihA ihB =>
    rcases marked_choice found with lhs | rhs
    · obtain ⟨p, hp, witness, calls⟩ := ihA neg marked l r σ lhs
      exact ⟨p, by simp [norm, hp], witness, calls⟩
    · obtain ⟨p, hp, witness, calls⟩ := ihB neg marked l r σ rhs
      exact ⟨p, by simp [norm, hp], witness, calls⟩
  | and a b ihA ihB =>
    obtain ⟨ml, mr, rfl, lhs, rhs⟩ := marked_both found
    exact product_of_and (ihA neg ml l r σ lhs) (ihB neg mr l r σ rhs)
  | seq a b ihA ihB =>
    obtain ⟨χ, inside⟩ := marked_hide found
    obtain ⟨ml, mr, rfl, lhs, rhs⟩ := marked_both inside
    cases neg with
    | false => simpa [norm] using
        product_of_seq (ihA false ml (l + 1) 0 (σ.enter χ) lhs) (ihB false mr 0 (r + 1) (σ.enter χ) rhs)
    | true => simpa [norm, Bool.or_comm] using
        product_of_seq (ihB true mr 0 (r + 1) (σ.enter χ) rhs) (ihA true ml (l + 1) 0 (σ.enter χ) lhs)
  | conv a ih =>
    cases neg with
    | false => exact ih true marked r l σ found
    | true => exact ih false marked r l σ found

/-- When the pinned reference can finish, no admissible branch of its unfolded query still needs a call. -/
theorem reference_final_refutes (P : Program) (q : Rel) (depth : Nat) (M : Interp) (l r : Nat) (σ : Assignment)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true) :
    ¬ Possible M (compileWith l r (EpochNormalize.unfoldN P depth q)) σ := by
  intro possible
  obtain ⟨p, member, _, mark⟩ := normalized_of_marked M _ false true l r σ possible
  rw [EpochTrace.roundFinal_eq] at final
  exact mark rfl (EpochNormalize.roundFinal_iff.mp final p member)

/-- Refuting the open part of a finite unfolding certifies the retained part of the original demand. -/
theorem unfolded_exact_of_empty (P : Program) (q : Rel) (depth : Nat) (M : Interp) (l r : Nat)
    (key : DemandSemantics.Bindings)
    (refuted : ∀ σ, DemandSemantics.Holds key σ → ¬ Possible M (compileWith l r (EpochNormalize.unfoldN P depth q)) σ)
    (σ : Assignment) (requested : DemandSemantics.Holds key σ) :
    (compileWith l r (EpochNormalize.unfoldN P depth q)).holds M ⊥ σ ↔
      (compileWith l r q).holds M (P.meaningAt M) σ := by
  have unrolled : P.semAt M (EpochNormalize.unfoldN P depth q) = P.semAt M q := by
    rw [P.semAt_eq, P.semAt_eq, EpochNormalize.sem_unfoldN]
  have same := exact_of_empty (P.meaningAt M) (compileWith l r (EpochNormalize.unfoldN P depth q)) key refuted σ requested
  calc
    _ ↔ (compileWith l r (EpochNormalize.unfoldN P depth q)).holds M (P.meaningAt M) σ := same.symm
    _ ↔ (σ l, σ r) ∈ P.semAt M (EpochNormalize.unfoldN P depth q) := compileWith_holds ..
    _ ↔ (σ l, σ r) ∈ P.semAt M q := by rw [unrolled]
    _ ↔ _ := (compileWith_holds M (P.meaningAt M) q l r σ).symm

/-- The retained part of a final cut denotes the original query in every sort interpretation. -/
theorem reference_final_exact (P : Program) (q : Rel) (depth : Nat) (M : Interp) (l r : Nat) (σ : Assignment)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true) :
    (compileWith l r (EpochNormalize.unfoldN P depth q)).holds M ⊥ σ ↔
      (compileWith l r q).holds M (P.meaningAt M) σ :=
  unfolded_exact_of_empty P q depth M l r []
    (fun values _ => reference_final_refutes P q depth M l r values final) σ (by simp [DemandSemantics.Holds])

end RwLog.Runtime.OpenCalls
