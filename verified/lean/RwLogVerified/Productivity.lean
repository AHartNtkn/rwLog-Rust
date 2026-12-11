import RwLog.Optimized.Productivity
import RwLogVerified.Eval

/-!
# Verified finite productivity certificates

The checker verifies a supplied Boolean upper assignment. Out-of-range
indices cannot resolve to definitions in the Rust program. Source names not
represented by an index are assigned true, so they cannot justify rejection.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized


variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The Boolean assignment as read at a Rust call index. -/
private def indexedFlag (flags : Slice Bool) (i : Nat) : Bool :=
  (flags.val[i]?).getD false

/-- Lift an indexed certificate to all source names. Unrepresented names
remain possible. This lift is used in the proof, not by the Rust checker. -/
noncomputable def liftFlags (names : Nat → Name) (flags : Slice Bool) (n : Name) : Bool := by
  classical
  exact if ∃ i, names i = n ∧ indexedFlag flags i = false then false else true

private theorem liftFlags_at (hnames : Function.Injective names) (flags : Slice Bool) (i : Nat) :
    liftFlags names flags (names i) = indexedFlag flags i := by
  classical
  unfold liftFlags
  cases h : indexedFlag flags i with
  | false => exact ite_eq_left ⟨i, rfl, h⟩
  | true =>
    apply ite_eq_right
    rintro ⟨j, hj, hf⟩
    have he : j = i := hnames hj
    simp [he, h] at hf

private theorem liftFlags_unseen (flags : Slice Bool) (n : Name)
    (hn : ∀ i, names i ≠ n) : liftFlags names flags n = true := by
  classical
  unfold liftFlags
  exact ite_eq_right fun ⟨i, hi, _⟩ => hn i hi

/-- The equations in a suffix of the definition table satisfy the certificate. -/
private def SuffixValid (names : Nat → Name) (P : Program) (flags : Slice Bool)
    (length start : Nat) : Prop :=
  ∀ i, start ≤ i → i < length →
    RwLog.Optimized.Productivity.possible (liftFlags names flags) (P.body (names i)) = true →
    indexedFlag flags i = true

private theorem upper_of_suffix {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    {flags : Slice Bool} (hnames : Function.Injective names)
    (hP : ProgramAt nm names s defs P) (hvalid : SuffixValid names P flags defs.val.length 0) :
    RwLog.Optimized.Productivity.Upper P (liftFlags names flags) := by
  classical
  intro n h
  by_cases represented : ∃ i, names i = n
  · obtain ⟨i, rfl⟩ := represented
    rw [liftFlags_at hnames]
    by_cases hi : i < defs.val.length
    · exact hvalid i (Nat.zero_le _) hi h
    · have hbody := hP i
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hbody
      simp [hbody, RwLog.Optimized.Productivity.possible] at h
  · exact liftFlags_unseen flags n (fun i hi => represented ⟨i, hi⟩)

private theorem indexedFlag_get {flags : Slice Bool} {i : Nat} (hi : i < flags.val.length) :
    indexedFlag flags i = flags.val[i] := by
  simp [indexedFlag, List.getElem?_eq_getElem hi]

private theorem indexedFlag_absent {flags : Slice Bool} {i : Nat} (hi : flags.val.length ≤ i) :
    indexedFlag flags i = false := by
  simp [indexedFlag, List.getElem?_eq_none hi]

private theorem suffixValid_of_ge {P : Program} {flags : Slice Bool} {length start : Nat}
    (h : length ≤ start) :
    SuffixValid names P flags length start :=
  fun _ hs hl => False.elim (Nat.not_lt_of_ge (h.trans hs) hl)

private theorem suffixValid_step {P : Program} {flags : Slice Bool} {length start : Nat}
    (head : RwLog.Optimized.Productivity.possible (liftFlags names flags)
        (P.body (names start)) = true → indexedFlag flags start = true)
    (tail : SuffixValid names P flags length (start + 1)) :
    SuffixValid names P flags length start := by
  intro i hs hl hp
  by_cases he : i = start
  · subst i
    exact head hp
  · exact tail i (by omega) hl hp

private theorem possible_refines {s : store.Store} {e : eval.Expr} {q : Rel}
    (hnames : Function.Injective names) (flags : Slice Bool) (hq : ExprAt nm names s e q) :
    productivity.possible flags e ⦃ result => result = Productivity.possible (liftFlags names flags) q ⦄ := by
  induction hq with
  | zero =>
    rw [productivity.possible, WP.spec_ok]
    rfl
  | span _ =>
    rw [productivity.possible, WP.spec_ok]
    rfl
  | or _ _ ihl ihr =>
    rw [productivity.possible, Productivity.possible]
    step with ihl as ⟨b, hb⟩
    cases b
    · simpa [← hb] using ihr
    · simp [← hb]
  | seq _ _ ihl ihr | and _ _ ihl ihr =>
    rw [productivity.possible, Productivity.possible]
    step with ihl as ⟨b, hb⟩
    cases b
    · simp [← hb]
    · simpa [← hb] using ihr
  | conv _ ih =>
    rw [productivity.possible]
    exact ih
  | call i =>
    rw [productivity.possible, Productivity.possible, liftFlags_at hnames]
    split
    · rename_i h
      have hi : i.val < flags.val.length := by scalar_tac
      rw [indexedFlag_get hi]
      exact Slice.index_usize_spec flags i hi
    · rename_i h
      have hi : flags.val.length ≤ i.val := by scalar_tac
      rw [indexedFlag_absent hi, WP.spec_ok]

private theorem check_suffix_refines {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P)
    (flags : Slice Bool) (hlen : flags.val.length = defs.val.length) (index : Usize) :
    productivity.check_suffix defs flags index ⦃ checked => checked = true →
      SuffixValid names P flags defs.val.length index.val ⦄ := by
  rw [productivity.check_suffix]
  dsimp only
  split
  · rename_i h
    have hge : defs.val.length ≤ index.val := by scalar_tac
    rw [WP.spec_ok]
    exact fun _ => suffixValid_of_ge hge
  · rename_i h
    have hi : index.val < defs.val.length := by scalar_tac
    have hfi : index.val < flags.val.length := by omega
    have hlt : ¬ flags.len ≤ index := by scalar_tac
    rw [ite_eq_right hlt]
    step with Slice.index_usize_spec flags index hfi as ⟨b, hb⟩
    have hget : b = indexedFlag flags index.val := hb.trans (indexedFlag_get hfi).symm
    have rest
        (head : Productivity.possible (liftFlags names flags) (P.body (names index.val)) = true →
          indexedFlag flags index.val = true) :
        (do
          let i ← index + 1#usize
          productivity.check_suffix defs flags i) ⦃ checked => checked = true →
            SuffixValid names P flags defs.val.length index.val ⦄ := by
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨i, hi'⟩
      have hstep : i.val = index.val + 1 := by scalar_tac
      refine WP.spec_mono (check_suffix_refines hnames hP flags hlen i) ?_
      intro checked htail htrue
      exact suffixValid_step head (hstep ▸ htail htrue)
    cases b with
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      exact rest (fun _ => hget.symm)
    | false =>
      rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
      have hdef := hP index.val
      rw [List.getElem?_eq_getElem hi] at hdef
      step with Slice.index_usize_spec defs index hi as ⟨e, he⟩
      subst e
      step with possible_refines hnames flags hdef as ⟨possible, hpossible⟩
      cases possible with
      | true => simp
      | false =>
        rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
        exact rest (fun hp => by simp [← hpossible] at hp)
termination_by defs.val.length - index.val
decreasing_by omega

/-- The extracted Rust checker accepts an empty query only if its
represented Lean program and query have no ground pair. -/
theorem certifies_empty_sound {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    {e : eval.Expr} {q : Rel} (hnames : Function.Injective names)
    (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q) (flags : Slice Bool) :
    productivity.certifies_empty defs flags e ⦃ checked => checked = true → P.pairs q = ∅ ⦄ := by
  rw [productivity.certifies_empty]
  step with possible_refines hnames flags hq as ⟨b, hb⟩
  cases b with
  | true => simp
  | false =>
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
    split
    · rename_i h
      have hlen : flags.val.length = defs.val.length := by scalar_tac
      refine WP.spec_mono (check_suffix_refines hnames hP flags hlen 0#usize) ?_
      intro checked hvalid htrue
      exact Productivity.empty_of_upper (upper_of_suffix hnames hP (hvalid htrue)) hb.symm
    · simp

end RwLogVerified
