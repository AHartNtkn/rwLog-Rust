import RwLog.Optimized.TreeCardinalityCertificate
import Mathlib.Data.Set.Finite.Lattice

/-!
# Checking all sort intersections by pairs of productive states

The strongest conjunction shared by two ground terms contains exactly
their common declared sorts. It contains both terms. If it also contains
an infinite fiber, every weaker conjunction containing the pair does too.
-/

namespace RwLog.Optimized.SortCardinalityPairs

open SortAutomata (ValidSet declared wellFormed_iff_declared_subsets)
open TreeAutomata (Automaton)
open TreeAutomata.CardinalityCertificate (Grade GradeAt Live fiber)

variable {State : Type} (machine : Automaton State) (read : State → Name → Prop)

def language (keys : Finset Name) : Set GTerm :=
  {term | ∀ key ∈ keys, read (machine.run term) key}

def NeedsCover (grade : State → Grade) (left right : State) : Prop :=
  Live (grade left) ∧ Live (grade right) ∧ (left ≠ right ∨ grade left ≠ .one)

def Covers (names : Finset Name) (left right cover : State) : Prop :=
  ∀ key ∈ names, read left key → read right key → read cover key

def Checks (names : Finset Name) (grade : State → Grade) : Prop :=
  ∀ left right, NeedsCover grade left right →
    ∃ cover, grade cover = .infinite ∧ Covers read names left right cover

private theorem grade_nonempty {S : Set GTerm} {g : Grade} (h : GradeAt S g) :
    Live g ↔ S.Nonempty := by
  cases g with
  | empty =>
    have he : S = ∅ := h
    simp [Live, he]
  | one =>
    obtain ⟨term, he⟩ := h
    simp [Live, he]
  | finiteMany => exact ⟨fun _ => ⟨_, h.2.choose_spec.1⟩, fun _ => by simp [Live]⟩
  | infinite => exact ⟨fun _ => (show S.Infinite from h).nonempty, fun _ => by simp [Live]⟩

private theorem grade_two {S : Set GTerm} {g : Grade} (h : GradeAt S g) :
    Live g → g ≠ .one → S.Nontrivial := by
  cases g with
  | empty => intro he; exact (he rfl).elim
  | one => intro _ he; exact (he rfl).elim
  | finiteMany => exact fun _ _ => h.2
  | infinite => exact fun _ _ => (show S.Infinite from h).nontrivial

private theorem grade_finite {S : Set GTerm} {g : Grade} (h : GradeAt S g) :
    g ≠ .infinite → S.Finite := by
  cases g with
  | empty => intro _; rw [(show S = ∅ from h)]; exact Set.finite_empty
  | one => rintro _; obtain ⟨term, he⟩ := h; rw [he]; exact Set.finite_singleton term
  | finiteMany => exact fun _ => h.1
  | infinite => intro hn; exact (hn rfl).elim

private theorem pair_terms {grade : State → Grade} (grades : ∀ q, GradeAt (fiber machine q) (grade q))
    (left right : State) (h : NeedsCover grade left right) :
    ∃ t u, machine.run t = left ∧ machine.run u = right ∧ t ≠ u := by
  obtain ⟨hL, hR, hPair⟩ := h
  rcases hPair with hn | hmany
  · obtain ⟨a, ha⟩ := (grade_nonempty (grades left)).mp hL
    obtain ⟨b, hb⟩ := (grade_nonempty (grades right)).mp hR
    exact ⟨a, b, ha, hb, fun he => hn (ha.symm.trans (he ▸ hb))⟩
  · by_cases he : left = right
    · subst right
      obtain ⟨a, ha, b, hb, hab⟩ := grade_two (grades left) hL hmany
      exact ⟨a, b, ha, hb, hab⟩
    · obtain ⟨a, ha⟩ := (grade_nonempty (grades left)).mp hL
      obtain ⟨b, hb⟩ := (grade_nonempty (grades right)).mp hR
      exact ⟨a, b, ha, hb, fun hab => he (ha.symm.trans (hab ▸ hb))⟩

private theorem needs_cover_of_two {grade : State → Grade} (grades : ∀ q, GradeAt (fiber machine q) (grade q))
    {left right : GTerm} (hne : left ≠ right) :
    NeedsCover grade (machine.run left) (machine.run right) := by
  refine ⟨(grade_nonempty (grades (machine.run left))).mpr ⟨left, rfl⟩,
    (grade_nonempty (grades (machine.run right))).mpr ⟨right, rfl⟩, ?_⟩
  by_cases he : machine.run left = machine.run right
  · refine .inr ?_
    intro hs
    have h := grades (machine.run left)
    rw [hs] at h
    obtain ⟨term, ht⟩ := h
    have hl : left ∈ fiber machine (machine.run left) := rfl
    have hr : right ∈ fiber machine (machine.run left) := he.symm
    rw [ht] at hl hr
    exact hne ((Set.mem_singleton_iff.mp hl).trans (Set.mem_singleton_iff.mp hr).symm)
  · exact .inl he

private theorem finite_if_no_infinite [Finite State] {grade : State → Grade}
    (grades : ∀ q, GradeAt (fiber machine q) (grade q)) (keys : Finset Name)
    (h : ∀ q, (∀ key ∈ keys, read q key) → grade q ≠ .infinite) :
    (language machine read keys).Finite := by
  let States := {q : State // ∀ key ∈ keys, read q key}
  let allFibers : Set GTerm := ⋃ q : States, fiber machine q.val
  have hF : allFibers.Finite := Set.finite_iUnion (fun q : States => grade_finite (grades q.val) (h q.val q.property))
  refine hF.subset ?_
  intro term ht
  exact Set.mem_iUnion.mpr ⟨⟨machine.run term, ht⟩, rfl⟩

theorem checks_iff [Finite State] {grade : State → Grade}
    (grades : ∀ q, GradeAt (fiber machine q) (grade q)) (names : Finset Name) :
    Checks read names grade ↔ ∀ keys ⊆ names, ValidSet (language machine read keys) := by
  classical
  constructor
  · intro checked keys hkeys
    by_cases hn : ∃ t ∈ language machine read keys, ∃ u ∈ language machine read keys, t ≠ u
    · obtain ⟨t, ht, u, hu, hne⟩ := hn
      obtain ⟨cover, hinf, hcover⟩ := checked _ _ (needs_cover_of_two machine grades hne)
      have h := grades cover
      rw [hinf] at h
      exact .inr (.inr ((show (fiber machine cover).Infinite from h).mono (by
        intro term hterm key hk
        change machine.run term = cover at hterm
        rw [hterm]
        exact hcover key (hkeys hk) (ht key hk) (hu key hk))))
    · by_cases he : ∃ term, term ∈ language machine read keys
      · obtain ⟨term, ht⟩ := he
        refine .inr (.inl ⟨term, Set.ext fun other => ?_⟩)
        rw [Set.mem_singleton_iff]
        exact ⟨fun ho => Classical.byContradiction fun hd => hn ⟨other, ho, term, ht, hd⟩,
          fun he => he ▸ ht⟩
      · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun term hm => he ⟨term, hm⟩)
  · intro wf left right hPair
    let common := names.filter fun key => read left key ∧ read right key
    obtain ⟨a, b, ha, hb, hne⟩ := pair_terms machine grades left right hPair
    have ha' : a ∈ language machine read common := by
      intro key hk
      rw [ha]
      exact (Finset.mem_filter.mp hk).2.1
    have hb' : b ∈ language machine read common := by
      intro key hk
      rw [hb]
      exact (Finset.mem_filter.mp hk).2.2
    have hp := wf common (Finset.filter_subset _ _)
    have hInf : (language machine read common).Infinite := by
      rcases hp with h0 | ⟨term, h1⟩ | hInf
      · rw [h0] at ha'
        exact ha'.elim
      · rw [h1] at ha' hb'
        exact (hne ((Set.mem_singleton_iff.mp ha').trans (Set.mem_singleton_iff.mp hb').symm)).elim
      · exact hInf
    by_contra hn
    apply hInf
    refine finite_if_no_infinite machine read grades common ?_
    intro q hq hInfinite
    apply hn
    exact ⟨q, hInfinite, fun key hk hl hr => hq key (Finset.mem_filter.mpr ⟨hk, hl, hr⟩)⟩

theorem checks_iff_wellFormed [Finite State] {grade : State → Grade}
    (grades : ∀ q, GradeAt (fiber machine q) (grade q)) (sorts : Sorts)
    (exact : ∀ term key, key ∈ declared sorts → (read (machine.run term) key ↔ sorts.Mem key term)) :
    Checks read (declared sorts) grade ↔ sorts.WellFormed := by
  rw [checks_iff machine read grades, wellFormed_iff_declared_subsets]
  refine forall_congr' fun keys => ?_
  rw [Finset.mem_powerset]
  apply imp_congr_right
  intro hkeys
  have hEq : language machine read keys = {term | ∀ key ∈ keys, sorts.Mem key term} := by
    ext term
    exact forall_congr' fun key => imp_congr_right fun hk => exact term key (hkeys hk)
  rw [hEq]

end RwLog.Optimized.SortCardinalityPairs
