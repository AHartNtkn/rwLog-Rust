import RwLogVerified.FailureWatchIndex

/-!
# Bounded wakeup of source exclusions on narrowed demands

One free coordinate is bound at a fixed source grade. The matching
occurrence bucket is precisely the set of clauses that can become
newly applicable. A conflict refers to an admitted source certificate.
-/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureWatch

open FailureSession (Pins pins)
open RwLog.Optimized.FailureReplay (Mask)

private def Holds (actual need : Option U32) : Prop :=
  ∀ expected, need = some expected → actual = some expected

private theorem implies_iff (actual need : Pins) :
    Mask.Implies (pins actual) (pins need) ↔
      Holds (pin actual .Input) (pin need .Input) ∧ Holds (pin actual .Output) (pin need .Output) := by
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨left, right⟩ coord
    fin_cases coord
    · exact left
    · exact right

private theorem premise_holds_spec (actual need : Option U32) :
    failure_watch.premise_holds actual need ⦃ bit => bit = true ↔ Holds actual need ⦄ := by
  cases need <;> cases actual <;> simp [failure_watch.premise_holds, Holds]

private theorem fits_spec (entry : Evidence) (demand : Pins) (grade : Usize) :
    failure_watch.fits entry demand grade ⦃ bit => bit = true ↔ FailureStore.Fits demand grade entry ⦄ := by
  unfold failure_watch.fits
  step with array_input_spec demand as ⟨input, hi⟩
  step with array_output_spec demand as ⟨output, ho⟩
  step with array_input_spec entry.mask as ⟨needInput, hni⟩
  step with array_output_spec entry.mask as ⟨needOutput, hno⟩
  rw [hi, ho, hni, hno]
  split
  · rename_i hgrade
    have hg : grade.val ≤ entry.grade.val := hgrade
    step with premise_holds_spec (pin demand .Input) (pin entry.mask .Input) as ⟨bit, hb⟩
    cases bit with
    | true =>
      simp only [ite_true]
      refine WP.spec_mono (premise_holds_spec (pin demand .Output) (pin entry.mask .Output)) ?_
      intro result hr
      simpa only [FailureStore.Fits, implies_iff, hg, hb.mp rfl, true_and] using hr
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      simp only [Bool.false_eq_true, false_iff] at hb
      simp [FailureStore.Fits, implies_iff, hb]
  · rename_i hgrade
    have hg : ¬ grade.val ≤ entry.grade.val := hgrade
    simp [WP.spec_ok, FailureStore.Fits, hg]

def narrowedPins (previous : Pins) (side : Coordinate) (atom : U32) : Pins :=
  match side with
  | .Input => Array.make 2#usize [some atom, pin previous .Output]
  | .Output => Array.make 2#usize [pin previous .Input, some atom]

@[simp] theorem narrowed_pin_same (previous : Pins) (side : Coordinate) (atom : U32) :
    pin (narrowedPins previous side atom) side = some atom := by
  cases side <;> rfl

private theorem narrowed_pin_other (previous : Pins) (side other : Coordinate) (atom : U32)
    (hne : coordinateId other ≠ coordinateId side) :
    pin (narrowedPins previous side atom) other = pin previous other := by
  cases side <;> cases other <;> first | exact (hne rfl).elim | rfl

def NewlyEnabled (previous : Pins) (side : Coordinate) (atom : U32) (grade : Usize)
    (entry : Evidence) : Prop :=
  FailureStore.Fits (narrowedPins previous side atom) grade entry ∧
    ¬ FailureStore.Fits previous grade entry

/-- An exclusion becomes applicable precisely when its full mask fits and
one of its premises is the coordinate just bound by the demand. -/
theorem newlyEnabled_iff (previous : Pins) (side : Coordinate) (atom : U32) (grade : Usize)
    (entry : Evidence) (hfree : pin previous side = none) :
    NewlyEnabled previous side atom grade entry ↔
      pin entry.mask side = some atom ∧ FailureStore.Fits (narrowedPins previous side atom) grade entry := by
  constructor
  · rintro ⟨hfit, hno⟩
    refine ⟨?_, hfit⟩
    cases hcase : pin entry.mask side with
    | none =>
      exfalso
      apply hno
      refine ⟨hfit.1, ?_⟩
      intro coord wanted hp
      by_cases heq : coord = coordinateId side
      · subst coord
        change pin entry.mask side = some wanted at hp
        rw [hcase] at hp
        contradiction
      · have hother : pins (narrowedPins previous side atom) coord = pins previous coord := by
          fin_cases coord
          · exact narrowed_pin_other previous side .Input atom heq
          · exact narrowed_pin_other previous side .Output atom heq
        rw [← hother]
        exact hfit.2 _ _ hp
    | some wanted =>
      have he := hfit.2 _ _ hcase
      change pin (narrowedPins previous side atom) side = some wanted at he
      rw [narrowed_pin_same] at he
      exact he.symm
  · rintro ⟨hp, hfit⟩
    refine ⟨hfit, fun hprior => ?_⟩
    have he := hprior.2 _ _ hp
    change pin previous side = some atom at he
    rw [hfree] at he
    contradiction

private theorem premiseAt_of_lookup {entries : List Evidence} {side : Coordinate}
    {atom : U32} {slot : Nat} {entry : Evidence} (h : entries[slot]? = some entry) :
    premiseAt entries side slot = some atom.val ↔ pin entry.mask side = some atom := by
  simp only [premiseAt, h, Option.bind_some]
  cases he : pin entry.mask side with
  | none => simp
  | some word =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro heq
      scalar_tac
    · exact congrArg (fun (word : U32) => word.val)

def NoHitBefore (entries : Slice Evidence) (slots : Slice Usize) (demand : Pins)
    (grade : Usize) (count : Nat) : Prop :=
  ∀ i slot, i < count → slots.val[i]? = some slot →
    ∀ entry, entries.val[slot.val]? = some entry → ¬ FailureStore.Fits demand grade entry

structure ScanAt (entries : Slice Evidence) (slots : Slice Usize) (demand : Pins)
    (grade : Usize) (fuel examined : Nat) (out : failure_watch.Wake) : Prop where
  paid : examined ≤ fuel
  within : examined ≤ slots.val.length
  route : match out with
    | .Quiet narrowed => narrowed = demand ∧ examined = slots.val.length ∧
        NoHitBefore entries slots demand grade examined
    | .Conflict slot narrowed => narrowed = demand ∧ ∃ visited, examined = visited + 1 ∧
        slots.val[visited]? = some slot ∧ NoHitBefore entries slots demand grade visited ∧
        ∃ entry, entries.val[slot.val]? = some entry ∧ FailureStore.Fits demand grade entry
    | .WorkLimit => examined = fuel ∧ examined < slots.val.length ∧
        NoHitBefore entries slots demand grade examined
    | _ => False

private theorem NoHitBefore.next {entries : Slice Evidence} {slots : Slice Usize} {demand : Pins}
    {grade : Usize} {i : Nat} {slot : Usize} {entry : Evidence}
    (h : NoHitBefore entries slots demand grade i)
    (hs : slots.val[i]? = some slot) (he : entries.val[slot.val]? = some entry)
    (hn : ¬ FailureStore.Fits demand grade entry) :
    NoHitBefore entries slots demand grade (i + 1) := by
  intro j other hj hother compared hcomp
  by_cases hlt : j < i
  · exact h j other hlt hother compared hcomp
  · obtain rfl : j = i := by omega
    cases Option.some.inj (hother.symm.trans hs)
    cases Option.some.inj (hcomp.symm.trans he)
    exact hn

private theorem scan_spec (entries : Slice Evidence) (slots : Slice Usize) (demand : Pins)
    (grade fuel : Usize) (hbounded : ∀ slot ∈ slots.val, slot.val < entries.val.length) :
    failure_watch.check_slots entries slots demand grade fuel ⦃ out examined =>
      ScanAt entries slots demand grade fuel.val examined.val out ⦄ := by
  unfold failure_watch.check_slots failure_watch.check_slots_loop
  apply loop.spec_decr_nat (fun examined : Usize => slots.val.length - examined.val)
    (fun examined => examined.val ≤ slots.val.length ∧ examined.val ≤ fuel.val ∧
      NoHitBefore entries slots demand grade examined.val)
  · intro examined ⟨hin, hpaid, hnot⟩
    unfold failure_watch.check_slots_loop.body
    dsimp only
    split
    · rename_i hlt
      have hidx : examined.val < slots.val.length := by scalar_tac
      split
      · rename_i hspent
        exact (WP.spec_ok _).mpr ⟨hpaid, hin, by scalar_tac, hidx, hnot⟩
      · rename_i hcredit
        step with Slice.index_usize_spec slots examined hidx as ⟨slot, hslot⟩
        have hlook : slots.val[examined.val]? = some slot := by rw [hslot, List.getElem?_eq_getElem hidx]
        have hs := hbounded slot (List.mem_of_getElem? hlook)
        step with Usize.add_spec (x := examined) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        step with Slice.index_usize_spec entries slot hs as ⟨entry, he⟩
        have hentry : entries.val[slot.val]? = some entry := by rw [he, List.getElem?_eq_getElem hs]
        step with fits_spec entry demand grade as ⟨found, hf⟩
        have hm : next.val = examined.val + 1 := by scalar_tac
        have hp : next.val ≤ fuel.val := by scalar_tac
        have hi : next.val ≤ slots.val.length := by omega
        cases found with
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          simp only [Bool.false_eq_true, false_iff] at hf
          exact ⟨hi, hp, hm.symm ▸ hnot.next hlook hentry hf, by omega⟩
        | true =>
          simp only [ite_true, WP.spec_ok]
          exact ⟨hp, hi, rfl, examined.val, hm, hlook, hnot, entry, hentry, hf.mp rfl⟩
    · rename_i hge
      exact (WP.spec_ok _).mpr ⟨hpaid, hin, rfl, by scalar_tac, hnot⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [NoHitBefore]⟩

private theorem indexed_slots_valid {atoms : Vec Occurrences} {entries : List Evidence}
    (hindex : RowsAt atoms entries entries.length) {i : Nat} {row : Occurrences}
    (hrow : atoms.val[i]? = some row) (side : Coordinate) :
    ∀ slot ∈ (bucket row side).val, slot.val < entries.length := by
  intro slot hmem
  have hv : slot.val ∈ (bucket row side).val.map (·.val) := List.mem_map_of_mem hmem
  rw [hindex i row hrow] at hv
  exact mem_occurrenceSlots.mp hv |>.1

def ImmediateAt (width : Nat) (previous : Pins) (side : Coordinate) (atom : U32) (fuel : Usize)
    (out : failure_watch.Observation) : Prop :=
  out.examined.val = 0 ∧
    match out.wake with
    | .WorkLimit => fuel.val = 0 ∧ out.charged.val = 0
    | .OutsideIndex => 0 < fuel.val ∧ width ≤ atom.val ∧ out.charged.val = 1
    | .AlreadyPinned => 0 < fuel.val ∧ atom.val < width ∧ pin previous side ≠ none ∧ out.charged.val = 1
    | _ => False

structure NarrowAt (watches : failure_watch.Watches) (previous : Pins) (grade : Usize)
    (side : Coordinate) (atom : U32) (fuel : Usize) (out : failure_watch.Observation) : Prop where
  budget : out.charged.val ≤ fuel.val
  route :
    ImmediateAt watches.atoms.val.length previous side atom fuel out ∨
      ∃ row, watches.atoms.val[atom.val]? = some row ∧ pin previous side = none ∧
        out.charged.val = 1 + out.examined.val ∧
        ScanAt watches.source.lemmas.lemmas.deref (bucket row side).deref
          (narrowedPins previous side atom) grade (fuel.val - 1) out.examined.val out.wake

/-- The observation examines at most the actual occurrences for the
selected premise, independently of exclusions in other buckets. -/
theorem NarrowAt.examined_le_occurrences {watches : failure_watch.Watches} {previous : Pins}
    {grade : Usize} {side : Coordinate} {atom : U32} {fuel : Usize} {out : failure_watch.Observation}
    (h : NarrowAt watches previous grade side atom fuel out)
    (hrows : RowsAt watches.atoms watches.source.lemmas.lemmas.val watches.source.lemmas.lemmas.val.length) :
    out.examined.val ≤ (occurrenceSlots watches.source.lemmas.lemmas.val side atom.val
      watches.source.lemmas.lemmas.val.length).length := by
  rcases h.route with immediate | ⟨row, hrow, _, _, scan⟩
  · rw [immediate.1]
    exact Nat.zero_le _
  · rw [← hrows _ _ hrow side, List.length_map]
    simpa only [Vec.deref, Slice.from_val] using scan.within

private theorem ready_narrow (watches : failure_watch.Watches) (previous : Pins)
    (grade : Usize) (side : Coordinate) (atom : U32) (fuel index : Usize)
    (hindex : RowsAt watches.atoms watches.source.lemmas.lemmas.val watches.source.lemmas.lemmas.val.length)
    (hpaid : 0 < fuel.val) (hi : index.val < watches.atoms.val.length)
    (hkey : index.val = atom.val) (hfree : pin previous side = none) :
    (do
      let row ← watches.atoms.index_usize index
      let entries ← watches.source.watch_evidence
      let allowance ← fuel - 1#usize
      let (wake, examined) ← failure_watch.check_slots entries (bucket row side).deref
        (narrowedPins previous side atom) grade allowance
      let charged ← 1#usize + examined
      ok ({ wake, examined, charged } : failure_watch.Observation))
      ⦃ out => NarrowAt watches previous grade side atom fuel out ⦄ := by
  step with Vec.index_usize_spec watches.atoms index hi as ⟨row, hrow⟩
  have hget : watches.atoms.val[atom.val]? = some row := by
    rw [hrow, ← hkey, List.getElem?_eq_getElem hi]
  step with watch_evidence_spec watches.source as ⟨entries, hentries⟩
  step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨allowance, ha, _⟩
  have hlim : ∀ slot ∈ (bucket row side).deref.val, slot.val < entries.val.length := by
    simpa only [hentries, Vec.deref, Slice.from_val] using indexed_slots_valid hindex hget side
  step with scan_spec entries (bucket row side).deref (narrowedPins previous side atom) grade allowance hlim
    as ⟨wake, examined, hw⟩
  have hused := hw.paid
  step with Usize.add_spec (x := 1#usize) (y := examined) (by scalar_tac) as ⟨charged, hc⟩
  have hcount : charged.val = 1 + examined.val := by scalar_tac
  have hf : allowance.val = fuel.val - 1 := by scalar_tac
  exact ⟨by scalar_tac, Or.inr ⟨row, hget, hfree, hcount, hentries ▸ hf ▸ hw⟩⟩

set_option maxHeartbeats 600000 in
/-- Actual paid wakeups select a single exact bucket in the retained index.
The distinct refusal routes preserve all admitted evidence and the source. -/
theorem narrow_spec (watches : failure_watch.Watches) (previous : Pins) (grade : Usize)
    (side : Coordinate) (atom : U32) (fuel : Usize)
    (hindex : RowsAt watches.atoms watches.source.lemmas.lemmas.val watches.source.lemmas.lemmas.val.length) :
    watches.narrow previous grade side atom fuel ⦃ NarrowAt watches previous grade side atom fuel ⦄ := by
  unfold failure_watch.Watches.narrow
  split
  · rename_i hz
    rw [failure_watch.immediate, WP.spec_ok]
    exact ⟨Nat.zero_le _, Or.inl ⟨rfl, congrArg (fun (value : Usize) => value.val) hz, rfl⟩⟩
  · rename_i hpositive
    have hp : 0 < fuel.val := by scalar_tac
    step with UScalar.cast_inBounds_spec .Usize atom (u32_fits_usize atom) as ⟨index, hi⟩
    split
    · rename_i hge
      have hbound : watches.atoms.val.length ≤ atom.val := by scalar_tac
      rw [failure_watch.immediate, WP.spec_ok]
      exact ⟨hp, Or.inl ⟨rfl, hp, hbound, rfl⟩⟩
    · rename_i hin
      have hb : index.val < watches.atoms.val.length := by scalar_tac
      step with array_input_spec previous as ⟨input, hinput⟩
      step with array_output_spec previous as ⟨output, houtput⟩
      rw [hinput, houtput]
      have hatom : atom.val < watches.atoms.val.length := by omega
      cases side with
      | Input =>
        dsimp only
        split
        · rename_i hsome
          have he := Option.isSome_iff_ne_none.mp hsome
          rw [failure_watch.immediate, WP.spec_ok]
          exact ⟨hp, Or.inl ⟨rfl, hp, hatom, he, rfl⟩⟩
        · rename_i hsome
          have he := Option.not_isSome_iff_eq_none.mp hsome
          simpa only [bucket, narrowedPins] using
            ready_narrow watches previous grade .Input atom fuel index hindex hp hb hi he
      | Output =>
        dsimp only
        split
        · rename_i hsome
          have he := Option.isSome_iff_ne_none.mp hsome
          rw [failure_watch.immediate, WP.spec_ok]
          exact ⟨hp, Or.inl ⟨rfl, hp, hatom, he, rfl⟩⟩
        · rename_i hsome
          have he := Option.not_isSome_iff_eq_none.mp hsome
          simpa only [bucket, narrowedPins] using
            ready_narrow watches previous grade .Output atom fuel index hindex hp hb hi he

variable {nm : Option Nat → Sym} {names : Nat → Name}

def WakeSound (nm : Option Nat → Sym) (P : Program) (q : Rel) (source : source_failures.SourceFailures)
    (previous : Pins) (grade : Usize) (side : Coordinate) (atom : U32) : failure_watch.Wake → Prop
  | .Conflict slot narrowed => narrowed = narrowedPins previous side atom ∧
      (∃ entry, source.lemmas.lemmas.val[slot.val]? = some entry ∧ NewlyEnabled previous side atom grade entry) ∧
      SourceFailures.Excludes nm P q narrowed grade
  | .Quiet narrowed => narrowed = narrowedPins previous side atom ∧
      ∀ entry ∈ source.lemmas.lemmas.val, ¬ NewlyEnabled previous side atom grade entry
  | _ => True

private theorem scan_sound (hnm : Function.Injective nm) (P : Program) (q : Rel)
    {source : source_failures.SourceFailures} (hsource : SourceFailures.At nm names P q source)
    {slots : Slice Usize} {previous : Pins} {side : Coordinate} {atom : U32} {grade : Usize}
    {fuel examined : Nat} {wake : failure_watch.Wake}
    (hfree : pin previous side = none)
    (hslots : slots.val.map (·.val) =
      occurrenceSlots source.lemmas.lemmas.val side atom.val source.lemmas.lemmas.val.length)
    (hscan : ScanAt source.lemmas.lemmas.deref slots (narrowedPins previous side atom) grade
      fuel examined wake) : WakeSound nm P q source previous grade side atom wake := by
  cases wake with
  | Conflict slot narrowed =>
    obtain ⟨rfl, visited, _, hvisit, _, entry, hentry, hfit⟩ := hscan.route
    have hslot : slot.val ∈ slots.val.map (·.val) := List.mem_map_of_mem (List.mem_of_getElem? hvisit)
    rw [hslots] at hslot
    have he : source.lemmas.lemmas.val[slot.val]? = some entry := by
      simpa only [Vec.deref, Slice.from_val] using hentry
    have hpin := premiseAt_of_lookup he |>.mp (mem_occurrenceSlots.mp hslot).2
    exact ⟨rfl, ⟨entry, he, (newlyEnabled_iff _ _ _ _ _ hfree).mpr ⟨hpin, hfit⟩⟩,
      SourceFailures.applicable_excludes hnm hsource (List.mem_of_getElem? he) hfit⟩
  | Quiet narrowed =>
    obtain ⟨rfl, hlen, hn⟩ := hscan.route
    refine ⟨rfl, ?_⟩
    intro entry hm hnew
    obtain ⟨hpin, hfit⟩ := (newlyEnabled_iff _ _ _ _ _ hfree).mp hnew
    obtain ⟨slot, hslt, hsget⟩ := List.getElem_of_mem hm
    have he : source.lemmas.lemmas.val[slot]? = some entry := by
      rw [List.getElem?_eq_getElem hslt, hsget]
    have hocc : slot ∈ slots.val.map (·.val) := by
      rw [hslots, mem_occurrenceSlots]
      exact ⟨hslt, (premiseAt_of_lookup he).mpr hpin⟩
    obtain ⟨raw, hraw, hval⟩ := List.mem_map.mp hocc
    obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hraw
    have hr : slots.val[pos]? = some raw := by rw [List.getElem?_eq_getElem hpos, hget]
    have hrawEntry : source.lemmas.lemmas.deref.val[raw.val]? = some entry := by
      simpa only [Vec.deref, Slice.from_val, hval] using he
    exact hn pos raw (hlen.symm ▸ hpos) hr entry hrawEntry hfit
  | WorkLimit | OutsideIndex | AlreadyPinned => trivial

/-- An emitted conflict excludes exactly the grade-bounded source pairs
consistent with the narrowed demand. Quiet exhausts newly enabled
exclusions even when an older exclusion already applied. -/
theorem narrow_source_spec (hnm : Function.Injective nm) (P : Program) (q : Rel)
    (source : source_failures.SourceFailures) (width : Nat) (watches : failure_watch.Watches)
    (hindex : IndexAt source width watches) (hsource : SourceFailures.At nm names P q source)
    (previous : Pins) (grade : Usize) (side : Coordinate) (atom : U32) (fuel : Usize) :
    watches.narrow previous grade side atom fuel ⦃ out =>
      NarrowAt watches previous grade side atom fuel out ∧
      WakeSound nm P q source previous grade side atom out.wake ⦄ := by
  refine WP.spec_mono (narrow_spec watches previous grade side atom fuel
    (hindex.source_eq.symm ▸ hindex.exact)) ?_
  intro out h
  refine ⟨h, ?_⟩
  rcases h.route with immediate | ⟨row, hrow, hfree, _, scan⟩
  · cases he : out.wake <;> simp [WakeSound, ImmediateAt, he] at immediate ⊢
  · have hslots : (bucket row side).deref.val.map (·.val) =
        occurrenceSlots source.lemmas.lemmas.val side atom.val source.lemmas.lemmas.val.length := by
      simpa only [Vec.deref, Slice.from_val] using hindex.exact _ _ hrow side
    have hscan : ScanAt source.lemmas.lemmas.deref (bucket row side).deref
        (narrowedPins previous side atom) grade (fuel.val - 1) out.examined.val out.wake := by
      rw [← hindex.source_eq]
      exact scan
    exact scan_sound hnm P q hsource hfree hslots hscan

end RwLogVerified.FailureWatch
