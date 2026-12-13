import RwLogVerified.SourceCertificate

/-! Exact ordered slot accounting for the extracted publication ledger. -/

namespace RwLogVerified.Publication

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)

/-- A slot observation uses a natural number for the native reference row index. -/
inductive Observed where
  | reference : Nat → Observed
  | family : publication.FamilyId → Observed

def observe : publication.Slot → Observed
  | .Reference row => .reference row.val
  | .Family id => .family id

theorem observe_injective : ∀ {a b : publication.Slot}, observe a = observe b → a = b := by
  intro a b equal
  cases a <;> cases b <;> simp only [observe, Observed.reference.injEq, Observed.family.injEq] at equal
  · exact congrArg publication.Slot.Reference (UScalar.eq_of_val_eq equal)
  · cases equal
  · cases equal
  · exact congrArg publication.Slot.Family equal

/-- The consecutive native row identifiers that one protected range publishes. -/
def referenceSlots (first stop : Usize) : List Observed :=
  (List.range (stop.val - first.val)).map fun offset => .reference (first.val + offset)

/-- Reference row indices in public publication order. -/
def references (slots : List Observed) : List Nat :=
  slots.filterMap fun
    | .reference row => some row
    | .family _ => none

/-- Family identifiers in public publication order. -/
def families (slots : List Observed) : List Nat :=
  slots.filterMap fun
    | .reference _ => none
    | .family id => some id.val

@[simp]
theorem references_append (before after : List Observed) :
    references (before ++ after) = references before ++ references after := by
  simp [references]

@[simp]
theorem families_append (before after : List Observed) :
    families (before ++ after) = families before ++ families after := by
  simp [families]

theorem projection_lengths (slots : List Observed) :
    (references slots).length + (families slots).length = slots.length := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    cases slot <;> simp [references, families] at ih ⊢ <;> omega

@[simp]
theorem references_referenceSlots (first stop : Usize) :
    references (referenceSlots first stop) = List.range' first.val (stop.val - first.val) := by
  rw [List.range'_eq_map_range]
  simp [references, referenceSlots, List.filterMap_map]

@[simp]
theorem families_referenceSlots (first stop : Usize) :
    families (referenceSlots first stop) = [] := by
  simp [families, referenceSlots, List.filterMap_map]

/-- Appending the next contiguous reference interval extends the prefix
of published reference row indices through the new endpoint. -/
theorem references_telescope {first stop : Usize} (ordered : first.val ≤ stop.val) :
    List.range first.val ++ references (referenceSlots first stop) = List.range stop.val := by
  rw [references_referenceSlots, List.range'_eq_map_range, ← List.range_add, Nat.add_sub_of_le ordered]

private def offsetView (origin : publication.Slot) (offset : Nat) : Observed :=
  match origin with
  | .Reference row => .reference (row.val + offset)
  | .Family id => .family id

private def InSegment (segment : publication.Segment) (index : Nat) : Prop :=
  segment.first.val ≤ index ∧ index < segment.end.val

private def OriginFits (origin : publication.Slot) (length : Nat) : Prop :=
  match origin with
  | .Reference row => row.val + length ≤ Usize.max
  | .Family _ => length = 1

/-- A native ledger realizes exactly an ordered public sequence. The segment
bounds partition the sequence and each segment reads through its admitted origin. -/
structure At (ledger : publication.Ledger) (slots : List Observed) : Prop where
  length : ledger.length.val = slots.length
  fits : ∀ (p : Nat) (segment : publication.Segment), ledger.segments.val[p]? = some segment →
    segment.first.val < segment.end.val ∧ segment.end.val ≤ ledger.length.val ∧
    OriginFits segment.origin (segment.end.val - segment.first.val)
  separated : ∀ (p q : Nat) (earlier later : publication.Segment), p < q →
    ledger.segments.val[p]? = some earlier → ledger.segments.val[q]? = some later →
    earlier.end.val ≤ later.first.val
  covered : ∀ (i : Nat), i < slots.length → ∃ (p : Nat) (segment : publication.Segment),
    ledger.segments.val[p]? = some segment ∧ InSegment segment i
  reads : ∀ (p : Nat) (segment : publication.Segment), ledger.segments.val[p]? = some segment → ∀ i,
    InSegment segment i →
    slots[i]? = some (offsetView segment.origin (i - segment.first.val))

theorem new_spec : publication.Ledger.new ⦃ ledger => At ledger [] ⦄ := by
  unfold publication.Ledger.new
  apply (WP.spec_ok _).mpr
  constructor
  · rfl
  · simp [alloc.vec.Vec.new]
  · simp [alloc.vec.Vec.new]
  · simp
  · simp [alloc.vec.Vec.new]

theorem len_spec (ledger : publication.Ledger) (slots : List Observed) (checked : At ledger slots) :
    ledger.len ⦃ length => length.val = slots.length ⦄ :=
  (WP.spec_ok _).mpr checked.length

private def Remaining (ledger : publication.Ledger) (index lo hi : Nat) : Prop :=
  ∀ (p : Nat) (segment : publication.Segment), ledger.segments.val[p]? = some segment → InSegment segment index → lo ≤ p ∧ p < hi

private theorem read_loop_spec (ledger : publication.Ledger) (slots : List Observed)
    (index : U128) (checked : At ledger slots) (indexed : index.val < slots.length)
    {first stop : Usize} (ordered : first.val ≤ stop.val) (inside : stop.val ≤ ledger.segments.val.length)
    (remaining : Remaining ledger index.val first.val stop.val) :
    publication.Ledger.read_loop ledger.segments index first stop ⦃ output =>
      output.map observe = slots[index.val]? ⦄ := by
  unfold publication.Ledger.read_loop
  apply loop.spec_decr_nat (fun (range : Usize × Usize) => range.2.val - range.1.val)
    (fun range => range.1.val ≤ range.2.val ∧ range.2.val ≤ ledger.segments.val.length ∧
      Remaining ledger index.val range.1.val range.2.val)
  · rintro ⟨lo, hi⟩ ⟨ordered, bounded, current⟩
    unfold publication.Ledger.read_loop.body
    dsimp only at ordered bounded current ⊢
    split
    · rename_i openRange
      have loLtHi : lo.val < hi.val := by scalar_tac
      step with Usize.sub_spec (x := hi) (y := lo) ordered as ⟨width, widthAt⟩
      step with Usize.div_spec width (y := 2#usize) (by decide) as ⟨half, halfAt⟩
      have halfVal : half.val = (hi.val - lo.val) / 2 := by simpa [widthAt] using halfAt
      have limited : lo.val + half.val < hi.val := by omega
      step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, midAt⟩
      have midIn : mid.val < ledger.segments.val.length := by omega
      step with alloc.vec.Vec.index_usize_spec ledger.segments mid midIn as ⟨segment, atMid⟩
      have read : ledger.segments.val[mid.val]? = some segment := by simp [atMid]
      split
      · rename_i before
        have beforeSegment : index.val < segment.first.val := by scalar_tac
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro p other stored contains
        obtain ⟨lower, _⟩ := current p other stored contains
        refine ⟨lower, ?_⟩
        rcases lt_trichotomy p mid.val with earlier | same | later
        · exact earlier
        · rw [same] at stored
          obtain rfl := Option.some.inj (read.symm.trans stored)
          exact (by have := contains.1; omega : False).elim
        · have laterStart := checked.separated _ _ _ _ later read stored
          have nonempty := (checked.fits _ _ read).1
          exact (by have := contains.1; omega : False).elim
      · rename_i notBefore
        split
        · rename_i after
          have afterSegment : segment.end.val ≤ index.val := by scalar_tac
          step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
          refine ⟨by omega, bounded, ?_, by omega⟩
          intro p other stored contains
          obtain ⟨_, upper⟩ := current p other stored contains
          refine ⟨?_, upper⟩
          have later : mid.val < p := by
            rcases lt_trichotomy p mid.val with earlier | same | later
            · have earlierEnd := checked.separated _ _ _ _ earlier stored read
              have nonempty := (checked.fits _ _ read).1
              exact (by have := contains.2; omega : False).elim
            · rw [same] at stored
              obtain rfl := Option.some.inj (read.symm.trans stored)
              exact (by have := contains.2; omega : False).elim
            · exact later
          omega
        · rename_i notAfter
          have contains : InSegment segment index.val := ⟨by scalar_tac, by scalar_tac⟩
          have observed := checked.reads _ _ read _ contains
          have fits := (checked.fits _ _ read).2.2
          cases origin : segment.origin with
          | Family id =>
            apply (WP.spec_ok _).mpr
            simpa [offsetView, observe, origin] using observed.symm
          | Reference row =>
            step with U128.sub_spec (x := index) (y := segment.first) contains.1 as ⟨distance, exactDistance⟩
            have localFits : row.val + (segment.end.val - segment.first.val) ≤ Usize.max := by
              simpa [OriginFits, origin] using fits
            have distanceBound : distance.val ≤ Usize.max := by
              obtain ⟨_, below⟩ := contains
              omega
            step with UScalar.cast_inBounds_spec .Usize distance (by simpa only [UScalar.max_USize_eq] using distanceBound) as ⟨offset, exactOffset⟩
            have safe : row.val + offset.val ≤ Usize.max := by
              obtain ⟨_, below⟩ := contains
              omega
            step with Usize.add_spec (x := row) (y := offset) safe as ⟨rowAt, exactRow⟩
            rw [observed]
            simp [observe, offsetView, origin, exactRow, exactOffset, exactDistance]
    · rename_i closed
      obtain ⟨p, segment, stored, contains⟩ := checked.covered index.val indexed
      obtain ⟨lower, upper⟩ := current p segment stored contains
      have noRange : hi.val ≤ lo.val := by scalar_tac
      omega
  · exact ⟨ordered, inside, remaining⟩

/-- Binary search reads precisely the stored slot at its public coordinate. -/
theorem read_spec (ledger : publication.Ledger) (slots : List Observed)
    (index : U128) (checked : At ledger slots) :
    ledger.read index ⦃ result => result.map observe = slots[index.val]? ⦄ := by
  unfold publication.Ledger.read
  dsimp only
  split
  · rename_i outside
    apply (WP.spec_ok _).mpr
    have bound : slots.length ≤ index.val := by have := checked.length; scalar_tac
    exact (List.getElem?_eq_none_iff.mpr bound).symm
  · rename_i within
    have indexed : index.val < slots.length := by have := checked.length; scalar_tac
    apply read_loop_spec ledger slots index checked indexed (Nat.zero_le _) le_rfl
    intro p segment stored _
    exact ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp stored).choose⟩

theorem read_of_ok {ledger : publication.Ledger} {slots : List Observed} {index : U128}
    {output : Option publication.Slot} (checked : At ledger slots)
    (executed : ledger.read index = .ok output) : output.map observe = slots[index.val]? := by
  have exactRead := read_spec ledger slots index checked
  rw [executed, WP.spec_ok] at exactRead
  exact exactRead

private theorem read_appended {α : Type} {old : List α} {last item : α} {i : Nat}
    (stored : (old ++ [last])[i]? = some item) :
    old[i]? = some item ∨ (i = old.length ∧ item = last) := by
  by_cases earlier : i < old.length
  · exact .inl (by simpa only [List.getElem?_append_left earlier] using stored)
  · have bound := (List.getElem?_eq_some_iff.mp stored).choose
    rw [List.length_append, List.length_singleton] at bound
    obtain rfl : i = old.length := by omega
    exact .inr ⟨rfl, by simpa [List.getElem?_append_right] using stored.symm⟩

private theorem extend_at {ledger after : publication.Ledger} {slots suffix : List Observed}
    {segment : publication.Segment} (checked : At ledger slots)
    (written : after.segments.val = ledger.segments.val ++ [segment])
    (first : segment.first = ledger.length) (endAt : segment.end.val = ledger.length.val + suffix.length)
    (afterLength : after.length = segment.end) (nonempty : 0 < suffix.length)
    (shape : OriginFits segment.origin suffix.length)
    (readSuffix : ∀ (i : Nat), i < suffix.length → suffix[i]? = some (offsetView segment.origin i)) :
    At after (slots ++ suffix) := by
  have newLength : after.length.val = slots.length + suffix.length := by
    rw [afterLength, endAt, checked.length]
  have firstAt : segment.first.val = slots.length := by rw [first, checked.length]
  have segmentEnd : segment.end.val = after.length.val := congrArg UScalar.val afterLength.symm
  have exactWidth : segment.end.val - segment.first.val = suffix.length := by omega
  refine ⟨by simp [newLength], ?_, ?_, ?_, ?_⟩
  · intro p known stored
    rw [written] at stored
    rcases read_appended stored with old | ⟨_, rfl⟩
    · obtain ⟨positive, bounded, fits⟩ := checked.fits p known old
      exact ⟨positive, by have := checked.length; omega, fits⟩
    · exact ⟨by omega, by omega, exactWidth ▸ shape⟩
  · intro p q earlier later before storedEarlier storedLater
    rw [written] at storedEarlier storedLater
    rcases read_appended storedEarlier with oldEarlier | ⟨atEnd, _⟩
    · rcases read_appended storedLater with oldLater | ⟨_, rfl⟩
      · exact checked.separated p q earlier later before oldEarlier oldLater
      · simpa only [first] using (checked.fits p earlier oldEarlier).2.1
    · have bound := (List.getElem?_eq_some_iff.mp storedLater).choose
      simp only [List.length_append, List.length_singleton] at bound
      omega
  · intro i inside
    by_cases old : i < slots.length
    · obtain ⟨p, known, read, inKnown⟩ := checked.covered i old
      have present := (List.getElem?_eq_some_iff.mp read).choose
      exact ⟨p, known, by rwa [written, List.getElem?_append_left present], inKnown⟩
    · have stored : after.segments.val[ledger.segments.val.length]? = some segment := by
        rw [written, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      apply Exists.intro ledger.segments.val.length
      apply Exists.intro segment
      refine ⟨stored, ?_⟩
      simp only [List.length_append] at inside
      exact ⟨by omega, by omega⟩
  · intro p known stored i within
    rw [written] at stored
    rcases read_appended stored with old | ⟨_, rfl⟩
    · have bounded := (checked.fits p known old).2.1
      rw [List.getElem?_append_left (by have := checked.length; have := within.2; omega)]
      exact checked.reads p known old i within
    · obtain ⟨lower, upper⟩ := within
      rw [List.getElem?_append_right (by omega), ← firstAt]
      exact readSuffix _ (by omega)

private theorem push_read {α : Type} {values updated : alloc.vec.Vec α} {item : α}
    (executed : values.push item = .ok updated) : updated.val = values.val ++ [item] := by
  unfold alloc.vec.Vec.push at executed
  dsimp only at executed
  split at executed
  · have same := Result.ok_injective executed
    rw [← same]
    simp
  · simp at executed

private theorem append_of_ok {ledger after : publication.Ledger} {slots suffix : List Observed}
    {origin : publication.Slot} {size : U128} (checked : At ledger slots)
    (width : size.val = suffix.length) (nonempty : 0 < suffix.length)
    (shape : OriginFits origin suffix.length)
    (readSuffix : ∀ (i : Nat), i < suffix.length → suffix[i]? = some (offsetView origin i))
    (executed : ledger.append origin size = .ok (some (), after)) :
    At after (slots ++ suffix) := by
  unfold publication.Ledger.append at executed
  cases added : U128.checked_add ledger.length size with
  | none => simp [added, lift, bind_ok] at executed
  | some last =>
    simp only [added, lift, bind_ok] at executed
    obtain ⟨segments, pushed, returned⟩ := returnedBind executed
    obtain ⟨_, rfl⟩ := Result.ok_injective returned
    have arithmetic := U128.checked_add_bv_spec ledger.length size
    rw [added] at arithmetic
    have endAt : last.val = ledger.length.val + suffix.length := by
      simpa only [width] using arithmetic.2.1
    exact extend_at checked (push_read pushed) rfl endAt rfl nonempty shape readSuffix

theorem reference_slots_length (first stop : Usize) :
    (referenceSlots first stop).length = stop.val - first.val := by simp [referenceSlots]

private theorem reference_slots_read (first stop : Usize) (i : Nat)
    (within : i < (referenceSlots first stop).length) :
    (referenceSlots first stop)[i]? = some (offsetView (.Reference first) i) := by
  rw [reference_slots_length] at within
  simp [referenceSlots, List.getElem?_range within, offsetView]

/-- The public count can accommodate three native-size count components and two slots. -/
theorem publication_capacity : 3 * Usize.max + 2 ≤ U128.max := by
  rcases Usize.bounds_eq with bound | bound <;>
    simp only [bound, U32.max_eq, U64.max_eq, U128.max_eq] <;> omega

private theorem usize_widens (value : Usize) : value.val ≤ UScalar.max .U128 := by
  have max128 : UScalar.max .U128 = U128.max := by simp [U128.max, U128.numBits]
  rw [max128]
  have room : Usize.max ≤ U128.max := by have := publication_capacity; omega
  exact (by scalar_tac : value.val ≤ Usize.max).trans room

private theorem reference_width {first stop distance : Usize} {size : U128}
    (subtracted : (stop - first : Result Usize) = .ok distance)
    (converted : lift (UScalar.cast .U128 distance) = .ok size) :
    size.val = stop.val - first.val := by
  have exactDifference := UScalar.sub_equiv stop first
  rw [subtracted] at exactDifference
  have distanceAt : distance.val = stop.val - first.val := by
    have sum := exactDifference.2.1
    omega
  have conversion := UScalar.cast_inBounds_spec .U128 distance (usize_widens distance)
  rw [converted, WP.spec_ok] at conversion
  exact conversion.trans distanceAt

/-- A successful reference append preserves every prior slot and appends
exactly the consecutive row identifiers from the supplied half-open range. -/
theorem record_reference_of_ok {ledger after : publication.Ledger} {slots : List Observed}
    {first stop : Usize} (checked : At ledger slots)
    (executed : ledger.record_reference first stop = .ok (some (), after)) :
    At after (slots ++ referenceSlots first stop) := by
  unfold publication.Ledger.record_reference at executed
  split at executed
  · simp at executed
  · rename_i forward
    split at executed
    · rename_i same
      obtain ⟨_, rfl⟩ := Result.ok_injective executed
      simpa [same, referenceSlots] using checked
    · rename_i nonempty
      have positive : first.val < stop.val := by scalar_tac
      obtain ⟨distance, subtracted, rest⟩ := returnedBind executed
      obtain ⟨size, converted, append⟩ := returnedBind rest
      have width := reference_width subtracted converted
      exact append_of_ok checked (by rw [width, reference_slots_length])
        (by rw [reference_slots_length]; omega)
        (by rw [reference_slots_length]; change first.val + (stop.val - first.val) ≤ Usize.max; scalar_tac)
        (reference_slots_read first stop) append

/-- Compact family publication appends one slot for its identity. -/
theorem record_family_of_ok {ledger after : publication.Ledger} {slots : List Observed}
    {id : publication.FamilyId} (checked : At ledger slots)
    (executed : ledger.record_family id = .ok (some (), after)) :
    At after (slots ++ [.family id]) := by
  apply append_of_ok checked (size := 1#u128) (origin := .Family id) (suffix := [.family id])
    rfl (by simp) rfl ?_ executed
  intro i within
  obtain rfl : i = 0 := by simpa using within
  rfl

private theorem append_declined {ledger after : publication.Ledger} {origin : publication.Slot} {size : U128}
    (executed : ledger.append origin size = .ok (none, after)) :
    after = ledger ∧ U128.max < ledger.length.val + size.val := by
  unfold publication.Ledger.append at executed
  cases added : U128.checked_add ledger.length size with
  | none =>
    simp only [added, lift, bind_ok] at executed
    have overflow := U128.checked_add_bv_spec ledger.length size
    rw [added] at overflow
    exact ⟨(congrArg Prod.snd (Result.ok_injective executed)).symm, overflow⟩
  | some last =>
    simp only [added, lift, bind_ok] at executed
    obtain ⟨_, _, returned⟩ := returnedBind executed
    have impossible := congrArg Prod.fst (Result.ok_injective returned)
    cases impossible

private theorem reference_declined {ledger after : publication.Ledger} {first stop : Usize}
    (executed : ledger.record_reference first stop = .ok (none, after)) :
    after = ledger ∧ (stop.val < first.val ∨ U128.max < ledger.length.val + (stop.val - first.val)) := by
  unfold publication.Ledger.record_reference at executed
  split at executed
  · exact ⟨(congrArg Prod.snd (Result.ok_injective executed)).symm, .inl (by scalar_tac)⟩
  · split at executed
    · have impossible := congrArg Prod.fst (Result.ok_injective executed)
      cases impossible
    · obtain ⟨_, subtracted, rest⟩ := returnedBind executed
      obtain ⟨_, converted, append⟩ := returnedBind rest
      obtain ⟨unchanged, overflow⟩ := append_declined append
      exact ⟨unchanged, .inr (by simpa only [reference_width subtracted converted] using overflow)⟩

theorem record_reference_declined {ledger after : publication.Ledger} {first stop : Usize}
    (executed : ledger.record_reference first stop = .ok (none, after)) : after = ledger :=
  (reference_declined executed).1

theorem record_family_declined {ledger after : publication.Ledger} {id : publication.FamilyId}
    (executed : ledger.record_family id = .ok (none, after)) : after = ledger :=
  (append_declined executed).1

/-- An observed native call with an ordered range and a representable total
must have appended exactly that range. -/
theorem record_reference_observed {ledger after : publication.Ledger} {slots : List Observed}
    {first stop : Usize} {result : Option Unit} (checked : At ledger slots)
    (ordered : first.val ≤ stop.val)
    (total : ledger.length.val + (stop.val - first.val) ≤ U128.max)
    (executed : ledger.record_reference first stop = .ok (result, after)) :
    result = some () ∧ At after (slots ++ referenceSlots first stop) := by
  cases result with
  | none =>
    obtain impossible | impossible := (reference_declined executed).2 <;> omega
  | some value =>
    cases value
    exact ⟨rfl, record_reference_of_ok checked executed⟩

/-- An observed native call with a representable total must have appended its family. -/
theorem record_family_observed {ledger after : publication.Ledger} {slots : List Observed}
    {id : publication.FamilyId} {result : Option Unit} (checked : At ledger slots)
    (total : ledger.length.val + 1 ≤ U128.max)
    (executed : ledger.record_family id = .ok (result, after)) :
    result = some () ∧ At after (slots ++ [.family id]) := by
  cases result with
  | none =>
    have overflow := (append_declined (size := 1#u128) (origin := .Family id) executed).2
    change U128.max < ledger.length.val + 1 at overflow
    omega
  | some value =>
    cases value
    exact ⟨rfl, record_family_of_ok checked executed⟩

theorem record_reference_empty (ledger : publication.Ledger) (first : Usize) :
    ledger.record_reference first first = .ok (some (), ledger) := by
  simp [publication.Ledger.record_reference]

private theorem append_succeeds (ledger : publication.Ledger) (origin : publication.Slot)
    (size : U128) (total : ledger.length.val + size.val ≤ U128.max)
    (room : ledger.segments.val.length < Usize.max) :
    ledger.append origin size ⦃ output _ => output = some () ⦄ := by
  unfold publication.Ledger.append
  simp only [lift, bind_ok]
  have arithmetic := U128.checked_add_bv_spec ledger.length size
  cases added : U128.checked_add ledger.length size with
  | none =>
    rw [added] at arithmetic
    omega
  | some last =>
    step with alloc.vec.Vec.push_spec _ _ room

theorem record_reference_succeeds (ledger : publication.Ledger) (first stop : Usize)
    (ordered : first.val ≤ stop.val)
    (total : ledger.length.val + (stop.val - first.val) ≤ U128.max)
    (room : ledger.segments.val.length < Usize.max) :
    ledger.record_reference first stop ⦃ output _ => output = some () ⦄ := by
  unfold publication.Ledger.record_reference
  split
  · exfalso
    scalar_tac
  · split
    · exact (WP.spec_ok _).mpr rfl
    · step with Usize.sub_spec (x := stop) (y := first) ordered as ⟨distance, difference⟩
      step with UScalar.cast_inBounds_spec .U128 distance (usize_widens distance) as ⟨size, width⟩
      exact append_succeeds _ _ _ (by simpa only [width, difference] using total) room

theorem record_family_succeeds (ledger : publication.Ledger) (id : publication.FamilyId)
    (total : ledger.length.val + 1 ≤ U128.max)
    (room : ledger.segments.val.length < Usize.max) :
    ledger.record_family id ⦃ output _ => output = some () ⦄ :=
  append_succeeds ledger (.Family id) 1#u128 total room

end RwLogVerified.Publication
