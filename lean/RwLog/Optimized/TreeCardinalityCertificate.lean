import RwLog.Optimized.SortWellFormed

/-!
# Checking cardinalities of individual tree automaton states

A state with a productive predecessor can be witnessed by a smaller
construction. Finite states rank every productive incoming application,
and infinite states cite the default class or a productive application
with an infinite child.
-/

namespace RwLog.Optimized.TreeAutomata.CardinalityCertificate

open Cardinality

inductive Grade where
  | empty
  | one
  | finiteMany
  | infinite
  deriving DecidableEq

def Live (grade : Grade) : Prop := grade ≠ .empty

def Bounded (grade : Grade) : Prop := grade = .one ∨ grade = .finiteMany

def merge : Grade → Grade → Grade
  | .infinite, _ | _, .infinite => .infinite
  | .empty, grade | grade, .empty => grade
  | _, _ => .finiteMany

def GradeAt (language : Set GTerm) : Grade → Prop
  | .empty => language = ∅
  | .one => ∃ term, language = {term}
  | .finiteMany => language.Finite ∧ ∃ left ∈ language, ∃ right ∈ language, left ≠ right
  | .infinite => language.Infinite

variable {State : Type} (machine : Automaton State)

def fiber (state : State) : Set GTerm := {term | machine.run term = state}

def Usable (grade : State → Grade) : Production State → Prop
  | .symbol none => True
  | .symbol (some name) => name ∈ machine.tracked
  | .application left right => Live (grade left) ∧ Live (grade right)

def Ranked (rank : State → Nat) (out : State) : Production State → Prop
  | .symbol _ => True
  | .application left right => rank left < rank out ∧ rank right < rank out

structure Certificate (grade : State → Grade) (origin : State → Production State)
    (reachRank finiteRank : State → Nat) : Prop where
  openClass : grade (machine.atom none) = .infinite
  closed : ∀ production, Usable machine grade production →
    Live (grade (productionTarget machine production))
  rankedOrigin : ∀ state, Live (grade state) →
    Usable machine grade (origin state) ∧ productionTarget machine (origin state) = state ∧
      Ranked reachRank state (origin state)
  finiteApplication : ∀ left right, Live (grade left) → Live (grade right) →
    Bounded (grade (machine.apply left right)) →
    Bounded (grade left) ∧ Bounded (grade right) ∧
      finiteRank left < finiteRank (machine.apply left right) ∧
      finiteRank right < finiteRank (machine.apply left right)
  singleOrigin : ∀ state, grade state = .one →
    ∀ production, Usable machine grade production → productionTarget machine production = state →
      production = origin state
  singleChildren : ∀ state, grade state = .one →
    ∀ left right, origin state = .application left right → grade left = .one ∧ grade right = .one
  many : ∀ state, grade state = .finiteMany →
    (∃ first second, Usable machine grade first ∧ Usable machine grade second ∧
      productionTarget machine first = state ∧ productionTarget machine second = state ∧ first ≠ second) ∨
    (∃ left right, Live (grade left) ∧ Live (grade right) ∧ machine.apply left right = state ∧
      (grade left = .finiteMany ∨ grade right = .finiteMany))
  infinite : ∀ state, grade state = .infinite →
    state = machine.atom none ∨
    ∃ left right, Live (grade left) ∧ Live (grade right) ∧ machine.apply left right = state ∧
      (grade left = .infinite ∨ grade right = .infinite)

variable {machine} {grade : State → Grade} {origin : State → Production State}
  {reachRank finiteRank : State → Nat}
  (cert : Certificate machine grade origin reachRank finiteRank)

include cert

theorem Certificate.live_run (term : GTerm) : Live (grade (machine.run term)) := by
  induction term with
  | var impossible => nomatch impossible
  | sym name =>
    by_cases ht : name ∈ machine.tracked
    · exact cert.closed (.symbol (some name)) ht
    · rw [Automaton.run, machine.symbol_untracked ht, cert.openClass]
      simp [Live]
  | app left right hl hr => exact cert.closed (.application (machine.run left) (machine.run right)) ⟨hl, hr⟩

theorem Certificate.live_iff (state : State) : Live (grade state) ↔ ∃ term, machine.run term = state := by
  refine ⟨?_, ?_⟩
  · generalize he : reachRank state = rank
    induction rank using Nat.strong_induction_on generalizing state with
    | h rank ih =>
      intro h
      obtain ⟨huse, htarget, hrank⟩ := cert.rankedOrigin state h
      cases hh : origin state with
      | symbol name =>
        rw [hh] at huse htarget
        cases name with
        | some name => exact ⟨.sym name, htarget⟩
        | none =>
          exact ⟨.sym (freshSymbol machine.tracked),
            (machine.symbol_untracked (freshSymbol_not_mem machine.tracked)).trans htarget⟩
      | application left right =>
        rw [hh] at huse htarget hrank
        obtain ⟨hl, hr⟩ := huse
        obtain ⟨hleft, hright⟩ := hrank
        obtain ⟨l, hL⟩ := ih (reachRank left) (he ▸ hleft) left rfl hl
        obtain ⟨r, hR⟩ := ih (reachRank right) (he ▸ hright) right rfl hr
        change machine.apply left right = state at htarget
        exact ⟨.app l r, by simpa only [Automaton.run, hL, hR] using htarget⟩
  · rintro ⟨term, rfl⟩
    exact cert.live_run term

omit cert in
private theorem tracked_bounded_finite (names : Finset Sym) (n : Nat) :
    ({term | Tracked names term ∧ height term ≤ n} : Set GTerm).Finite := by
  let atoms := names.image (Term.sym : Sym → GTerm)
  induction n with
  | zero =>
    refine atoms.finite_toSet.subset ?_
    intro term ht
    cases term with
    | var impossible => nomatch impossible
    | sym name => exact Finset.mem_image.mpr ⟨name, ht.1, rfl⟩
    | app left right =>
      have hb := ht.2
      simp [height] at hb
  | succ n ih =>
    let trees := ih.toFinset
    let terms := atoms ∪ (trees ×ˢ trees).image (fun pair => Term.app pair.1 pair.2)
    refine terms.finite_toSet.subset ?_
    intro term ht
    cases term with
    | var impossible => nomatch impossible
    | sym name => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨name, ht.1, rfl⟩)
    | app left right =>
      have hmax : max (height left) (height right) ≤ n := Nat.le_of_succ_le_succ ht.2
      have hl : left ∈ trees := ih.mem_toFinset.mpr ⟨ht.1.1, (le_max_left _ _).trans hmax⟩
      have hr : right ∈ trees := ih.mem_toFinset.mpr ⟨ht.1.2, (le_max_right _ _).trans hmax⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(left, right), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩)

theorem Certificate.finite_run (term : GTerm) (bounded : Bounded (grade (machine.run term))) :
    Tracked machine.tracked term ∧ height term ≤ finiteRank (machine.run term) := by
  induction term with
  | var impossible => nomatch impossible
  | sym name =>
    refine ⟨?_, Nat.zero_le _⟩
    by_contra h
    rw [Automaton.run, machine.symbol_untracked h, cert.openClass] at bounded
    exact (by simp [Bounded] : ¬ Bounded .infinite) bounded
  | app left right hl hr =>
    obtain ⟨hbL, hbR, hdL, hdR⟩ := cert.finiteApplication _ _ (cert.live_run left) (cert.live_run right) bounded
    obtain ⟨htL, hhL⟩ := hl hbL
    obtain ⟨htR, hhR⟩ := hr hbR
    exact ⟨⟨htL, htR⟩, Nat.succ_le_of_lt (max_lt (hhL.trans_lt hdL) (hhR.trans_lt hdR))⟩

theorem Certificate.fiber_finite (state : State) (bounded : Bounded (grade state)) : (fiber machine state).Finite := by
  refine (tracked_bounded_finite machine.tracked (finiteRank state)).subset ?_
  intro term he
  change machine.run term = state at he
  exact he ▸ cert.finite_run term (he.symm ▸ bounded)

private def selecting (machine : Automaton State) [DecidableEq State] (state : State) : Automaton State :=
  { machine with accepting := fun q => decide (q = state) }

omit cert in
private theorem selecting_run [DecidableEq State] (state : State) (term : GTerm) :
    (selecting machine state).run term = machine.run term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => rfl
  | app left right hl hr =>
    simp only [Automaton.run, hl, hr]
    rfl

omit cert in
private theorem selecting_language [DecidableEq State] (state : State) :
    (selecting machine state).language = fiber machine state := by
  ext term
  change decide ((selecting machine state).run term = state) = true ↔ _
  simp [fiber, selecting_run]

omit cert in
private theorem open_fiber_infinite [DecidableEq State] [Fintype State] :
    (fiber machine (machine.atom none)).Infinite := by
  let m := selecting machine (machine.atom none)
  have hUp : upwardAccepts m (m.atom none) = true := by
    exact (upwardAccepts_iff m _).mpr ⟨m.atom none, by simp [m, selecting], .refl⟩
  rw [← selecting_language (machine.atom none)]
  exact untracked_infinite m hUp

omit cert in
private theorem finite_child {child parent : State} (context : Context)
    (hcontext : context.run machine child = parent) (hfinite : (fiber machine parent).Finite) :
    (fiber machine child).Finite := by
  let emb : GTerm ↪ GTerm := ⟨context.fill, context.fill_injective⟩
  refine (hfinite.preimage_embedding emb).subset ?_
  intro term ht
  change machine.run term = child at ht
  change machine.run (context.fill term) = parent
  rw [run_fill, ht, hcontext]

private theorem no_finite_infinite_bound [DecidableEq State] [Fintype State] (bound : Nat) :
    ∀ state, grade state = .infinite → (fiber machine state).Finite →
      (∀ term ∈ fiber machine state, height term ≤ bound) → False := by
  induction bound with
  | zero =>
    intro state hs hf hb
    rcases cert.infinite state hs with he | ⟨l, r, hl, hr, htarget, _⟩
    · exact (he.symm ▸ open_fiber_infinite (machine := machine)) hf
    · obtain ⟨lt, hlt⟩ := (cert.live_iff l).mp hl
      obtain ⟨rt, hrt⟩ := (cert.live_iff r).mp hr
      have h := hb (.app lt rt) (by simp only [fiber, Set.mem_ofPred_eq, Automaton.run, hlt, hrt, htarget])
      simp [height] at h
  | succ bound ih =>
    intro state hs hf hb
    rcases cert.infinite state hs with he | ⟨l, r, hl, hr, htarget, hinf⟩
    · exact (he.symm ▸ open_fiber_infinite (machine := machine)) hf
    · rcases hinf with hL | hR
      · obtain ⟨rt, hrt⟩ := (cert.live_iff r).mp hr
        have hc : (Context.left .hole rt).run machine l = state := by
          simpa [Context.run, hrt] using htarget
        apply ih l hL (finite_child (Context.left .hole rt) hc hf)
        intro term ht
        have hfill := hb (.app term rt) (by
          change machine.run term = l at ht
          simp only [fiber, Set.mem_ofPred_eq, Automaton.run, ht, hrt, htarget])
        exact Nat.le_of_succ_le_succ ((Nat.succ_le_succ (le_max_left _ _)).trans hfill)
      · obtain ⟨lt, hlt⟩ := (cert.live_iff l).mp hl
        have hc : (Context.right lt .hole).run machine r = state := by
          simpa [Context.run, hlt] using htarget
        apply ih r hR (finite_child (Context.right lt .hole) hc hf)
        intro term ht
        have hfill := hb (.app lt term) (by
          change machine.run term = r at ht
          simp only [fiber, Set.mem_ofPred_eq, Automaton.run, hlt, ht, htarget])
        exact Nat.le_of_succ_le_succ ((Nat.succ_le_succ (le_max_right _ _)).trans hfill)

theorem Certificate.fiber_infinite [DecidableEq State] [Fintype State] (state : State)
    (hinf : grade state = .infinite) : (fiber machine state).Infinite := by
  intro finite
  exact no_finite_infinite_bound cert (finite.toFinset.sup height) state hinf finite
    (fun term hm => Finset.le_sup (f := height) (finite.mem_toFinset.mpr hm))


private theorem production_usable (term : GTerm) : Usable machine grade (production machine term) := by
  cases term with
  | var impossible => nomatch impossible
  | sym name =>
    by_cases h : name ∈ machine.tracked
    · simp [production, symbolKey, Usable, h]
    · simp [production, symbolKey, Usable, h]
  | app left right => exact ⟨cert.live_run left, cert.live_run right⟩

private theorem usable_realized {p : Production State} (h : Usable machine grade p) :
    ∃ term, production machine term = p := by
  cases p with
  | symbol name =>
    cases name with
    | none => exact ⟨.sym (freshSymbol machine.tracked), by simp [production, symbolKey]⟩
    | some name =>
      change name ∈ machine.tracked at h
      exact ⟨.sym name, by simp [production, symbolKey, h]⟩
  | application left right =>
    obtain ⟨hl, hr⟩ := h
    obtain ⟨l, hL⟩ := (cert.live_iff left).mp hl
    obtain ⟨r, hR⟩ := (cert.live_iff right).mp hr
    exact ⟨.app l r, by simp only [production, hL, hR]⟩

private theorem unique_fiber (state : State) (single : grade state = .one) (left right : GTerm)
    (hl : machine.run left = state) (hr : machine.run right = state) : left = right := by
  generalize he : finiteRank state = rank
  induction rank using Nat.strong_induction_on generalizing state left right with
  | h rank ih =>
    have hLeft := cert.singleOrigin state single (production machine left) (production_usable cert left)
      ((target_production machine left).trans hl)
    have hRight := cert.singleOrigin state single (production machine right) (production_usable cert right)
      ((target_production machine right).trans hr)
    have hSame := hLeft.trans hRight.symm
    have hB : Bounded (grade state) := Or.inl single
    cases left with
    | var impossible => nomatch impossible
    | sym name =>
      cases right with
      | var impossible => nomatch impossible
      | sym other =>
        have ht : name ∈ machine.tracked := (cert.finite_run (.sym name) (hl.symm ▸ hB)).1
        have hu : other ∈ machine.tracked := (cert.finite_run (.sym other) (hr.symm ▸ hB)).1
        simpa only [production, symbolKey, ite_eq_left ht, ite_eq_left hu, Production.symbol.injEq,
          Option.some.injEq, Term.sym.injEq] using hSame
      | app l r =>
        cases hSame
    | app l r =>
      cases right with
      | var impossible => nomatch impossible
      | sym name => cases hSame
      | app oldL oldR =>
        obtain ⟨hlState, hrState⟩ := Production.application.inj hSame
        have hO : origin state = .application (machine.run l) (machine.run r) := hLeft.symm
        obtain ⟨hL, hR⟩ := cert.singleChildren state single _ _ hO
        have hT : machine.apply (machine.run l) (machine.run r) = state := hl
        obtain ⟨_, _, hdL, hdR⟩ := cert.finiteApplication _ _ (cert.live_run l) (cert.live_run r)
          (hT.symm ▸ hB)
        rw [hT, he] at hdL hdR
        have heL := ih _ hdL (machine.run l) hL l oldL rfl hlState.symm rfl
        have heR := ih _ hdR (machine.run r) hR r oldR rfl hrState.symm rfl
        exact congrArg₂ Term.app heL heR

private theorem many_fiber (state : State) (many : grade state = .finiteMany) :
    Ambiguous machine state := by
  generalize he : finiteRank state = rank
  induction rank using Nat.strong_induction_on generalizing state with
  | h rank ih =>
    rcases cert.many state many with hDistinct | hBranch
    · obtain ⟨p, p', hp, hp', hq, hq', hne⟩ := hDistinct
      obtain ⟨l, hl⟩ := usable_realized cert hp
      obtain ⟨r, hr⟩ := usable_realized cert hp'
      exact ⟨l, r, fun he => hne (hl.symm.trans (he ▸ hr)),
        (target_production machine l).symm.trans ((congrArg (productionTarget machine) hl).trans hq),
        (target_production machine r).symm.trans ((congrArg (productionTarget machine) hr).trans hq')⟩
    · obtain ⟨l, r, hl, hr, hTarget, hm⟩ := hBranch
      have hbounded : Bounded (grade (machine.apply l r)) := Or.inr (hTarget.symm ▸ many)
      obtain ⟨_, _, hdl, hdr⟩ := cert.finiteApplication l r hl hr hbounded
      rw [hTarget, he] at hdl hdr
      rcases hm with hL | hR
      · obtain ⟨a, b, hne, ha, hb⟩ := ih _ hdl l hL rfl
        obtain ⟨c, hc⟩ := (cert.live_iff r).mp hr
        exact ⟨.app a c, .app b c, fun h => hne (Term.app.inj h).1,
          by simp only [Automaton.run, ha, hc, hTarget], by simp only [Automaton.run, hb, hc, hTarget]⟩
      · obtain ⟨a, b, hne, ha, hb⟩ := ih _ hdr r hR rfl
        obtain ⟨c, hc⟩ := (cert.live_iff l).mp hl
        exact ⟨.app c a, .app c b, fun h => hne (Term.app.inj h).2,
          by simp only [Automaton.run, ha, hc, hTarget], by simp only [Automaton.run, hb, hc, hTarget]⟩

theorem Certificate.exact [DecidableEq State] [Fintype State] (state : State) :
    GradeAt (fiber machine state) (grade state) := by
  cases h : grade state with
  | empty =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro term ht
    exact ((cert.live_iff state).mpr ⟨term, ht⟩) h
  | one =>
    have hLive : Live (grade state) := by simp [h, Live]
    obtain ⟨term, ht⟩ := (cert.live_iff state).mp hLive
    refine ⟨term, Set.ext fun other => ?_⟩
    simp only [Set.mem_singleton_iff]
    exact ⟨fun ho => unique_fiber cert state h other term ho ht, fun he => he ▸ ht⟩
  | finiteMany =>
    refine ⟨cert.fiber_finite state (.inr h), ?_⟩
    obtain ⟨left, right, hne, hl, hr⟩ := many_fiber cert state h
    exact ⟨left, hl, right, hr, hne⟩
  | infinite => exact cert.fiber_infinite state h

omit cert in
theorem merge_exact {left right : Set GTerm} {l r : Grade}
    (hdisjoint : Disjoint left right) (hl : GradeAt left l) (hr : GradeAt right r) :
    GradeAt (left ∪ right) (merge l r) := by
  cases l <;> cases r
  all_goals (try solve | rw [hl, Set.empty_union]; exact hr | rw [hr, Set.union_empty]; exact hl)
  all_goals (try solve | exact hl.mono Set.subset_union_left | exact hr.mono Set.subset_union_right)
  · obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    have hne : a ≠ b := by
      intro he
      rw [ha, hb, he] at hdisjoint
      exact (Set.disjoint_left.mp hdisjoint) (Set.mem_singleton b) (Set.mem_singleton b)
    rw [ha, hb]
    exact ⟨(Set.finite_singleton a).union (Set.finite_singleton b), a, Or.inl (Set.mem_singleton a),
      b, Or.inr (Set.mem_singleton b), hne⟩
  · obtain ⟨a, ha⟩ := hl
    obtain ⟨hfin, l, hL, r, hR, hne⟩ := hr
    rw [ha]
    exact ⟨(Set.finite_singleton a).union hfin, l, Or.inr hL, r, Or.inr hR, hne⟩
  · obtain ⟨a, ha⟩ := hr
    obtain ⟨hfin, l, hL, r, hR, hne⟩ := hl
    rw [ha]
    exact ⟨hfin.union (Set.finite_singleton a), l, Or.inl hL, r, Or.inl hR, hne⟩
  · obtain ⟨hfin, l, hL, r, hR, hne⟩ := hl
    exact ⟨hfin.union hr.1, l, Or.inl hL, r, Or.inl hR, hne⟩

omit cert in
theorem grade_admissible {S : Set GTerm} {grade : Grade} (h : GradeAt S grade) :
    SortAutomata.ValidSet S ↔ grade ≠ .finiteMany := by
  cases grade with
  | empty =>
    constructor
    · intro _ he
      cases he
    · intro _
      exact Or.inl h
  | one =>
    constructor
    · intro _ he
      cases he
    · intro _
      exact Or.inr (Or.inl h)
  | infinite =>
    constructor
    · intro _ he
      cases he
    · intro _
      exact Or.inr (Or.inr h)
  | finiteMany =>
    obtain ⟨hfin, l, hl, r, hr, hne⟩ := h
    constructor
    · intro hok _
      rcases hok with he | ⟨single, he⟩ | hi
      · rw [he] at hl
        exact hl
      · rw [he] at hl hr
        exact hne ((Set.mem_singleton_iff.mp hl).trans (Set.mem_singleton_iff.mp hr).symm)
      · exact hi hfin
    · intro he
      exact (he rfl).elim

end RwLog.Optimized.TreeAutomata.CardinalityCertificate
