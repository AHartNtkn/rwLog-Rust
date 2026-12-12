import RwLogVerified.SourceIndex

/-! Binary lookup in the checked, immutable source descriptor index. -/

namespace RwLogVerified.SourceIndex

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (TermRecord)
open Runtime.Term (slice_get_list)

/-- An inconclusive lookup depleted its fuel. Any decision identifies exactly
the unique matching handle if the descriptor occurs in the source. -/
def FindAt (terms : List TermRecord) (key : TermRecord) (fuel : Usize)
    (outcome : Option (Option Usize) × Usize) : Prop :=
  outcome.2.val ≤ fuel.val ∧
    match outcome.1 with
    | none => outcome.2.val = 0
    | some decision => ∀ i : Nat, decision.map UScalar.val = some i ↔ terms[i]? = some key

theorem FindAt.hit {terms : List TermRecord} {key : TermRecord} {fuel left handle : Usize}
    (checked : FindAt terms key fuel (some (some handle), left)) :
    terms[handle.val]? = some key :=
  (checked.2 handle.val).mp rfl

theorem FindAt.miss {terms : List TermRecord} {key : TermRecord} {fuel left : Usize}
    {decision : Option Usize} (checked : FindAt terms key fuel (some decision, left)) :
    decision = none ↔ key ∉ terms := by
  constructor
  · rintro rfl member
    obtain ⟨i, inside, row⟩ := List.mem_iff_getElem.mp member
    have read : terms[i]? = some key := by simp [List.getElem?_eq_getElem inside, row]
    simpa using (checked.2 i).mpr read
  · intro absent
    cases decision with
    | none => rfl
    | some handle =>
      exact (absent (List.mem_of_getElem? ((checked.2 handle.val).mp rfl))).elim

private abbrev IndexPerm (terms : Slice TermRecord) (order : Slice Usize) : Prop :=
  (order.val.map UScalar.val).Perm (List.range terms.val.length)

private abbrev IndexSorted (terms : Slice TermRecord) (order : Slice Usize) : Prop :=
  (order.val.filterMap (fun id => terms.val[id.val]?)).Pairwise Before

private theorem locate {terms : Slice TermRecord} {order : Slice Usize}
    (perm : IndexPerm terms order) {i : Nat} (inside : i < terms.val.length) :
    ∃ (position : Nat) (handle : Usize), order.val[position]? = some handle ∧ handle.val = i := by
  obtain ⟨handle, member, val⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr inside))
  obtain ⟨position, bound, atPosition⟩ := List.mem_iff_getElem.mp member
  exact ⟨position, handle, List.getElem?_eq_some_iff.mpr ⟨bound, atPosition⟩, val⟩

private theorem read_entry {terms : Slice TermRecord} {order : Slice Usize}
    (perm : IndexPerm terms order) {i : Nat} {handle : Usize}
    (indexed : order.val[i]? = some handle) : ∃ record, terms.val[handle.val]? = some record := by
  have inRange := perm.mem_iff.mp (List.mem_map.mpr ⟨handle, List.mem_of_getElem? indexed, rfl⟩)
  exact ⟨_, List.getElem?_eq_getElem (List.mem_range.mp inRange)⟩

private theorem keys_strict {terms : Slice TermRecord} {order : Slice Usize}
    (sorted : IndexSorted terms order) {i j : Nat} {a b : Usize} {x y : TermRecord}
    (earlier : i < j) (first : order.val[i]? = some a) (second : order.val[j]? = some b)
    (left : terms.val[a.val]? = some x) (right : terms.val[b.val]? = some y) : Before x y := by
  have ordered := List.pairwise_filterMap.mp sorted
  obtain ⟨iBound, iAt⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨jBound, jAt⟩ := List.getElem?_eq_some_iff.mp second
  have keys := List.pairwise_iff_getElem.mp ordered i j iBound jBound earlier
  rw [iAt, jAt] at keys
  exact keys x left y right

private theorem keys_mono {terms : Slice TermRecord} {order : Slice Usize}
    (sorted : IndexSorted terms order) {i j : Nat} {a b : Usize} {x y : TermRecord}
    (earlier : i ≤ j) (first : order.val[i]? = some a) (second : order.val[j]? = some b)
    (left : terms.val[a.val]? = some x) (right : terms.val[b.val]? = some y) :
    x = y ∨ Before x y := by
  rcases lt_or_eq_of_le earlier with strict | rfl
  · exact .inr (keys_strict sorted strict first second left right)
  · obtain rfl := Option.some.inj (first.symm.trans second)
    exact .inl (Option.some.inj (left.symm.trans right))

private theorem key_equal {a b : TermRecord} (forward : ¬ Before a b) (back : ¬ Before b a) :
    a = b := by
  obtain ⟨tag, al, ar⟩ := a
  obtain ⟨bt, bl, br⟩ := b
  simp only [Before] at forward back
  have equalTags : tag.val = bt.val := by omega
  have equalLeft : al.val = bl.val := by omega
  have equalRight : ar.val = br.val := by omega
  simp only [UScalar.eq_of_val_eq equalTags, UScalar.eq_of_val_eq equalLeft,
    UScalar.eq_of_val_eq equalRight]

private def Remaining (terms : Slice TermRecord) (order : Slice Usize)
    (key : TermRecord) (lo hi : Nat) : Prop :=
  ∀ (position : Nat) (handle : Usize), order.val[position]? = some handle →
    terms.val[handle.val]? = some key → lo ≤ position ∧ position < hi

private theorem find_loop_spec (terms : Slice TermRecord) (order : Slice Usize) (key : TermRecord)
    (fuel : Usize) (perm : IndexPerm terms order) (sorted : IndexSorted terms order)
    {first stop : Usize} (ordered : first.val ≤ stop.val) (inside : stop.val ≤ order.val.length)
    (remaining : Remaining terms order key first.val stop.val) :
    source_index.find_loop terms order key fuel first stop ⦃ result => FindAt terms.val key fuel result ⦄ := by
  unfold source_index.find_loop
  apply loop.spec_decr_nat
    (fun (state : Usize × Usize × Usize) => state.2.2.val - state.2.1.val)
    (fun state => state.1.val ≤ fuel.val ∧ state.2.1.val ≤ state.2.2.val ∧
      state.2.2.val ≤ order.val.length ∧ Remaining terms order key state.2.1.val state.2.2.val)
  · rintro ⟨credit, lo, hi⟩ ⟨creditBound, ordered, bounded, current⟩
    unfold source_index.find_loop.body
    dsimp only at creditBound ordered bounded current ⊢
    split
    · rename_i openRange
      have loLtHi : lo.val < hi.val := by scalar_tac
      split
      · rename_i exhausted
        exact (WP.spec_ok _).mpr ⟨creditBound, by simp [exhausted]⟩
      · rename_i available
        step with Usize.sub_spec (x := credit) (y := 1#usize) (by scalar_tac) as ⟨left, leftAt⟩
        have leftBound : left.val ≤ fuel.val := by omega
        step with Usize.sub_spec (x := hi) (y := lo) ordered as ⟨width, widthAt⟩
        step with Usize.div_spec width (y := 2#usize) (by decide) as ⟨half, halfAt⟩
        have halfVal : half.val = (hi.val - lo.val) / 2 := by simpa [widthAt] using halfAt
        have limited : lo.val + half.val < hi.val := by omega
        step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, midAt⟩
        have midIn : mid.val < order.val.length := by omega
        step with Slice.index_usize_spec order mid midIn as ⟨handle, atMid⟩
        have indexed : order.val[mid.val]? = some handle := by simp [atMid]
        obtain ⟨record, read⟩ := read_entry perm indexed
        rw [slice_get_list, bind_ok, read]
        simp only [less_eval, bind_ok]
        by_cases below : Before record key
        · simp only [below, decide_true, ite_true]
          step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
          refine ⟨leftBound, by omega, bounded, ?_, by omega⟩
          intro position other atPosition atOther
          obtain ⟨_, upper⟩ := current position other atPosition atOther
          have afterMid : mid.val < position := by
            by_contra! beforeMid
            rcases keys_mono sorted beforeMid atPosition indexed atOther read with equal | impossible
            · exact before_irrefl key (equal ▸ below)
            · exact before_irrefl key (before_trans impossible below)
          exact ⟨by omega, upper⟩
        · simp only [below, decide_false, Bool.false_eq_true, ite_false]
          by_cases above : Before key record
          · simp only [above, decide_true, ite_true]
            refine (WP.spec_ok _).mpr ?_
            dsimp only
            refine ⟨leftBound, by omega, by omega, ?_, by omega⟩
            intro position other atPosition atOther
            obtain ⟨lower, _⟩ := current position other atPosition atOther
            have beforeMid : position < mid.val := by
              by_contra! afterMid
              rcases keys_mono sorted afterMid indexed atPosition read atOther with equal | impossible
              · exact before_irrefl key (equal ▸ above)
              · exact before_irrefl key (before_trans above impossible)
            exact ⟨lower, beforeMid⟩
          · simp only [above, decide_false, Bool.false_eq_true, ite_false]
            have equal := key_equal below above
            subst record
            refine (WP.spec_ok _).mpr ⟨leftBound, ?_⟩
            intro i
            constructor
            · intro found
              obtain rfl : handle.val = i := Option.some.inj found
              exact read
            · intro stored
              have fits := (List.getElem?_eq_some_iff.mp stored).choose
              obtain ⟨position, other, positionAt, otherAt⟩ := locate perm fits
              rw [← otherAt] at stored
              rcases lt_trichotomy mid.val position with before | same | after
              · exact (before_irrefl key (keys_strict sorted before indexed positionAt read stored)).elim
              · rw [← same] at positionAt
                obtain rfl := Option.some.inj (indexed.symm.trans positionAt)
                exact congrArg some otherAt
              · exact (before_irrefl key (keys_strict sorted after positionAt indexed stored read)).elim
    · have closed : hi.val ≤ lo.val := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨creditBound, ?_⟩
      intro i
      constructor
      · intro impossible
        cases impossible
      · intro stored
        have fits := (List.getElem?_eq_some_iff.mp stored).choose
        obtain ⟨position, handle, positionAt, handleAt⟩ := locate perm fits
        rw [← handleAt] at stored
        obtain ⟨lower, upper⟩ := current position handle positionAt stored
        omega
  · exact ⟨le_rfl, ordered, inside, remaining⟩

/-- The actual extracted lookup consumes only available fuel and returns exact
descriptor membership whenever it makes a decision. -/
theorem find_spec (terms : Slice TermRecord) (order : Slice Usize) (key : TermRecord)
    (fuel : Usize) (perm : (order.val.map UScalar.val).Perm (List.range terms.val.length))
    (sorted : (order.val.filterMap (fun id => terms.val[id.val]?)).Pairwise Before) :
    source_index.find terms order key fuel ⦃ result => FindAt terms.val key fuel result ⦄ := by
  apply find_loop_spec terms order key fuel perm sorted (Nat.zero_le _) le_rfl
  intro position handle indexed _
  exact ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp indexed).choose⟩

theorem find_exact {terms : Slice TermRecord} {order : Slice Usize} {key : TermRecord}
    {fuel : Usize} {outcome : Option (Option Usize) × Usize}
    (perm : (order.val.map UScalar.val).Perm (List.range terms.val.length))
    (sorted : (order.val.filterMap (fun id => terms.val[id.val]?)).Pairwise Before)
    (executed : source_index.find terms order key fuel = .ok outcome) :
    FindAt terms.val key fuel outcome := by
  have checked := find_spec terms order key fuel perm sorted
  rw [executed, WP.spec_ok] at checked
  exact checked

end RwLogVerified.SourceIndex
