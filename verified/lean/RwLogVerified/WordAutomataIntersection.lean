import RwLog.Optimized.WordAnswer
import RwLogVerified.WordAutomataSource
import RwLogVerified.WordAutomataProduct

/-!
# Native shared-table word intersections

Both starts have the bounds of the same validated row table. Deciding a word
follows those two automata directly; deciding emptiness uses the finite
product solver and returns its capacity errors unchanged.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.WordAutomataIntersection

open RwLog.Optimized.WordAutomata (DFA classify)
open RwLog.Optimized.WordAnswer (Family)
open RwLogVerified.WordAutomata (RustDfa Valid model)
open RwLogVerified.WordAutomataSource (AlphabetAt GroundAt spineReads Classification observed)

abbrev Native := word_automata.Intersection

abbrev left (p : Native) : RustDfa := ⟨p.rows.deref, p.first⟩

abbrev right (p : Native) : RustDfa := ⟨p.rows.deref, p.second⟩

structure Checked (p : Native) : Prop where
  left_valid : Valid (left p)
  right_valid : Valid (right p)

def family (p : Native) (h : Checked p) : Family (left p).rows.val.length :=
  ⟨model (left p) h.left_valid, model (right p) h.right_valid⟩

/-- Validation retains the supplied ownership of the table and both starts. -/
theorem validate_spec (rows : Vec word_automata.Row) (first second : Usize) :
    word_automata.validate_intersection rows first second ⦃ result =>
      ∀ p, result = some p → p = ⟨rows, first, second⟩ ∧ Checked p ⦄ := by
  unfold word_automata.validate_intersection
  dsimp only
  split
  · simp
  · rename_i hfirst
    step with WordAutomata.validate_spec second rows.deref as ⟨out, hout⟩
    cases out with
    | Err _ => simp
    | Ok dfa =>
      obtain ⟨rfl, hv⟩ := hout
      rw [WP.spec_ok]
      intro p hp
      cases hp
      exact ⟨rfl, ⟨⟨by simpa [left, Vec.deref] using hfirst, hv.2⟩, hv⟩⟩

private theorem view_spec (p : Native) (start : Usize) :
    word_automata.Intersection.view p start ⦃ dfa => dfa = ⟨p.rows.deref, start⟩ ⦄ := by
  simp [word_automata.Intersection.view, WP.spec_ok]

/-- A membership query uses the common word in both state runs. -/
theorem accepts_spec (p : Native) (h : Checked p) (word : Slice Bool) :
    word_automata.Intersection.accepts p word ⦃ accepted =>
      accepted = ((family p h).left.accepts word.val && (family p h).right.accepts word.val) ⦄ := by
  unfold word_automata.Intersection.accepts
  step with view_spec p p.first as ⟨l, hl⟩
  subst l
  step with WordAutomata.accepts_word_spec (left p) h.left_valid word as ⟨accepted, ha⟩
  split
  · step with view_spec p p.second as ⟨r, hr⟩
    subst r
    step with WordAutomata.accepts_word_spec (right p) h.right_valid word as ⟨out, ho⟩
    simp_all [family]
  · simp_all [family]

/-- A returned decision agrees with the verified finite-state Lean model. -/
theorem is_empty_spec (p : Native) (h : Checked p) (capacity : Usize) :
    word_automata.Intersection.is_empty p capacity ⦃ decision =>
      match decision with
      | .Ok empty => empty = (family p h).isEmpty
      | .Err _ => True ⦄ := by
  unfold word_automata.Intersection.is_empty
  step with view_spec p p.first as ⟨l, hl⟩
  subst l
  step with view_spec p p.second as ⟨r, hr⟩
  subst r
  step with WordAutomataProduct.intersection_is_empty_language_spec
    (left p) (right p) h.left_valid h.right_valid capacity as ⟨out, hOut⟩
  cases out with
  | Err _ => simp
  | Ok empty =>
    apply Bool.eq_iff_iff.mpr
    simpa [WordAnswer.Family.isEmpty, DFA.isEmpty_iff, family] using hOut

private theorem classify_product {State Other : Type} (l : DFA State) (r : DFA Other) (term : GTerm) :
    classify (l.intersection r) term =
      match classify l term with
      | some true => classify r term
      | other => other := by
  unfold classify
  cases WordAutomata.decode term <;> simp
  split <;> simp_all

variable {nm : Option Nat → Sym}

/-- Classifying an out-of-range handle stops before it uses the automata. -/
theorem classify_invalid_spec (p : Native) (alphabet : word_automata.Alphabet)
    (arena : store.Store) (handle : store.TermId) (hbad : arena.nodes.val.length ≤ handle.val) :
    word_automata.Intersection.classify p alphabet arena handle ⦃ result next =>
      result = .InvalidTerm ∧ next = arena ⦄ := by
  unfold word_automata.Intersection.classify
  step with view_spec p p.first as ⟨l, hl⟩
  subst l
  step with WordAutomataSource.classify_invalid_handle_spec (left p) alphabet arena handle hbad
    as ⟨result, next, hResult, hNext⟩
  subst result next
  simp [WP.spec_ok]

/-- Traversal reads at most two copies of the checked term spine. Rejecting
or out-of-alphabet first classifications need only one traversal. -/
theorem classify_spec (p : Native) (hp : Checked p) (alphabet : word_automata.Alphabet)
    (arena : store.Store) (handle : store.TermId) (term : GTerm) (hinj : Function.Injective nm)
    (ha : AlphabetAt nm alphabet) (hi : Inv arena) (ht : GroundAt nm arena handle term)
    (hr : Room arena (2 * spineReads term)) :
    word_automata.Intersection.classify p alphabet arena handle ⦃ result next =>
      ∃ cost ≤ 2 * spineReads term,
        Classification arena next cost (classify ((family p hp).left.intersection (family p hp).right) term) result ⦄ := by
  unfold word_automata.Intersection.classify
  step with view_spec p p.first as ⟨l, hl⟩
  subst l
  have hr1 : Room arena (spineReads term) := hr.mono (by omega)
  step with WordAutomataSource.classify_source_spec (left p) hp.left_valid alphabet arena handle term
    hinj ha hi ht hr1 as ⟨result, next, hOut⟩
  rw [family, classify_product]
  obtain ⟨hi₁, hn₁, ht₁, hResult⟩ := hOut
  subst result
  cases classify (model (left p) hp.left_valid) term with
  | none =>
    simp only [observed, WP.spec_ok]
    exact ⟨spineReads term, by omega, hi₁, hn₁, ht₁, rfl⟩
  | some first =>
    cases first
    · simp only [observed, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨spineReads term, by omega, hi₁, hn₁, ht₁, rfl⟩
    · simp only [observed, ite_true]
      have hr2 : Room next (spineReads term) := by
        simpa only [Nat.two_mul, Nat.add_sub_cancel] using
          hr.next (k := spineReads term) ht₁.le (by omega)
      have hTerm : GroundAt nm next handle term := by simpa only [GroundAt, hn₁] using ht
      step with view_spec p p.second as ⟨r, hRight⟩
      subst r
      step with WordAutomataSource.classify_source_spec (right p) hp.right_valid alphabet next handle term
        hinj ha hi₁ hTerm hr2 as ⟨out, final, hFinal⟩
      refine ⟨2 * spineReads term, le_rfl, hFinal.inv, hFinal.nodes.trans hn₁, ?_, hFinal.accepted⟩
      have ht₂ := hFinal.ticks
      omega

end RwLogVerified.WordAutomataIntersection
