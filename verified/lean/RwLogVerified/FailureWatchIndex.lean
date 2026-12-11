import RwLogVerified.SourceFailures
import RwLogVerified.ProducerStreamsInit

/-!
# Exact premise occurrences of immutable learned exclusions

Each bucket retains the admitted slots for one coordinate and one atom, in
slot order. The indexed count invariant establishes coverage and charges
setup by the actual number of initialized buckets and admitted lemmas.
-/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureWatch

open FailureSession (Pins pins)

abbrev Coordinate := failure_watch.Coordinate
abbrev Occurrences := failure_watch.Occurrences
abbrev Evidence := failure_session.Evidence

def coordinateId : Coordinate → Fin 2
  | .Input => 0
  | .Output => 1

def coordinateSlot : Coordinate → Usize
  | .Input => 0#usize
  | .Output => 1#usize

def bucket (row : Occurrences) : Coordinate → Vec Usize
  | .Input => row.input
  | .Output => row.output

abbrev pin (mask : Pins) (side : Coordinate) : Option U32 :=
  pins mask (coordinateId side)

theorem array_pin_spec (mask : Pins) (side : Coordinate) :
    Array.index_usize mask (coordinateSlot side) ⦃ out => out = pin mask side ⦄ := by
  have h : (coordinateSlot side).val < mask.val.length := by
    have hl := mask.property
    cases side <;> simp only [coordinateSlot] <;> scalar_tac
  refine WP.spec_mono (Array.index_usize_spec mask (coordinateSlot side) h) ?_
  intro out he
  cases side <;> exact he

theorem array_input_spec (mask : Pins) :
    Array.index_usize mask 0#usize ⦃ out => out = pin mask .Input ⦄ :=
  array_pin_spec mask .Input

theorem array_output_spec (mask : Pins) :
    Array.index_usize mask 1#usize ⦃ out => out = pin mask .Output ⦄ :=
  array_pin_spec mask .Output

theorem u32_fits_usize (word : U32) : word.val ≤ UScalar.max .Usize := by
  have hs := usize_max_ge
  scalar_tac

theorem watch_evidence_spec (source : source_failures.SourceFailures) :
    source.watch_evidence ⦃ out => out = source.lemmas.lemmas.deref ⦄ := by
  simp [source_failures.SourceFailures.watch_evidence, failure_store.FailureStore.watch_evidence]

def premiseAt (entries : List Evidence) (side : Coordinate) (slot : Nat) : Option Nat :=
  (entries[slot]?.bind (fun entry => pin entry.mask side)).map (·.val)

/-- The ordered positions in a count at which this premise occurs. -/
def occurrenceSlots (entries : List Evidence) (side : Coordinate) (key count : Nat) : List Nat :=
  (List.range count).filter (fun slot => decide (premiseAt entries side slot = some key))

theorem mem_occurrenceSlots {entries : List Evidence} {side : Coordinate} {key count slot : Nat} :
    slot ∈ occurrenceSlots entries side key count ↔
      slot < count ∧ premiseAt entries side slot = some key := by
  simp [occurrenceSlots]

private theorem occurrenceSlots_length (entries : List Evidence) (side : Coordinate) (key count : Nat) :
    (occurrenceSlots entries side key count).length ≤ count := by
  unfold occurrenceSlots
  exact (List.length_filter_le ..).trans (by simp)

private theorem occurrenceSlots_next (entries : List Evidence) (side : Coordinate) (key count : Nat) :
    occurrenceSlots entries side key (count + 1) = occurrenceSlots entries side key count ++
      (if premiseAt entries side count = some key then [count] else []) := by
  unfold occurrenceSlots
  rw [List.range_succ, List.filter_append]
  by_cases he : premiseAt entries side count = some key <;> simp [he]

/-- Each allocated row gives exact, ordered occurrences for the read count. -/
def RowsAt (atoms : Vec Occurrences) (entries : List Evidence) (count : Nat) : Prop :=
  ∀ index row, atoms.val[index]? = some row → ∀ side,
    (bucket row side).val.map (·.val) = occurrenceSlots entries side index count

abbrev emptyRow : Occurrences := ⟨Vec.new Usize, Vec.new Usize⟩

private theorem empty_atoms_spec (width : Usize) :
    failure_watch.empty_atoms width ⦃ atoms => atoms.val = List.replicate width.val emptyRow ⦄ := by
  unfold failure_watch.empty_atoms failure_watch.empty_atoms_loop
  apply loop.spec_decr_nat (fun v : Vec Occurrences => width.val - v.val.length)
    (fun v => v.val.length ≤ width.val ∧ v.val = List.replicate v.val.length emptyRow)
  · intro v ⟨hlen, hv⟩
    unfold failure_watch.empty_atoms_loop.body
    dsimp only
    split
    · rename_i hlt
      have hin : v.val.length < width.val := by
        have hr : v.len.val < width.val := hlt
        simpa only [Vec.len_val] using hr
      have hmax := width.hrBounds
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq] at hmax
      have hspace : v.val.length < Usize.max := by omega
      step with Vec.push_spec v emptyRow hspace as ⟨out, hout⟩
      have hlen' : out.val.length = v.val.length + 1 := by simp [hout]
      refine ⟨by omega, ?_, by omega⟩
      rw [hlen', List.replicate_succ', ← hv, hout]
    · rename_i hge
      have hge' : ¬ v.len.val < width.val := hge
      change ¬ v.val.length < width.val at hge'
      have heq : v.val.length = width.val := by omega
      rw [WP.spec_ok, ← heq]
      exact hv
  · simp [Vec.new]

private theorem empty_rows {atoms : Vec Occurrences} {width : Nat}
    (h : atoms.val = List.replicate width emptyRow) (entries : List Evidence) :
    RowsAt atoms entries 0 := by
  intro i row hrow side
  have hr : row = emptyRow := by
    rw [h] at hrow
    have hi := (List.getElem?_eq_some_iff.mp hrow).1
    rw [List.getElem?_eq_getElem hi, List.getElem_replicate] at hrow
    exact (Option.some.inj hrow).symm
  subst row
  cases side <;> rfl

private def setBucket (row : Occurrences) (side : Coordinate) (slots : Vec Usize) : Occurrences :=
  match side with
  | .Input => { row with input := slots }
  | .Output => { row with output := slots }

private structure Updated (atoms next : Vec Occurrences) (side : Coordinate)
    (key : Option U32) (slot : Usize) : Prop where
  length : next.val.length = atoms.val.length
  effect : ∀ i old new, atoms.val[i]? = some old → next.val[i]? = some new → ∀ query,
    (bucket new query).val.map (·.val) =
      (bucket old query).val.map (·.val) ++
        (if key.map (·.val) = some i ∧ coordinateId query = coordinateId side then [slot.val] else [])

private theorem Updated.no_change {atoms : Vec Occurrences} {key : Option U32} {slot : Usize}
    {side : Coordinate} (h : ∀ i, i < atoms.val.length → key.map (·.val) ≠ some i) :
    Updated atoms atoms side key slot := by
  refine ⟨rfl, ?_⟩
  intro i old new ho hn query
  have hi := (List.getElem?_eq_some_iff.mp ho).1
  cases Option.some.inj (ho.symm.trans hn)
  simp [h i hi]

private theorem update_at {atoms next : Vec Occurrences} {slot index : Usize} {atom : U32}
    {side : Coordinate} {old : Occurrences} {inserted : Vec Usize}
    (hindex : index.val = atom.val) (hold : atoms.val[index.val]? = some old)
    (hset : next.val = atoms.val.set index.val (setBucket old side inserted))
    (hpush : inserted.val = (bucket old side).val ++ [slot]) :
    Updated atoms next side (some atom) slot := by
  refine ⟨by simp [hset], ?_⟩
  intro i earlier later he hl query
  by_cases hsame : i = index.val
  · subst i
    have he' := Option.some.inj (he.symm.trans hold)
    subst earlier
    have hl' : later = setBucket old side inserted := by
      have hi := (List.getElem?_eq_some_iff.mp hold).1
      rw [hset, List.getElem?_set_self hi] at hl
      exact (Option.some.inj hl).symm
    subst later
    cases side <;> cases query <;> simp [setBucket, bucket, coordinateId, hindex, hpush]
  · have hnew : later = earlier := by
      rw [hset, List.getElem?_set_ne (Ne.symm hsame)] at hl
      exact Option.some.inj (hl.symm.trans he)
    subst later
    simp [← hindex, Ne.symm hsame]

private theorem add_occurrence_spec (atoms : Vec Occurrences) (target : Coordinate) (key : Option U32)
    (slot : Usize) (hroom : ∀ (i : Nat) (row : Occurrences), atoms.val[i]? = some row → (bucket row target).val.length < Usize.max) :
    failure_watch.add_occurrence atoms target key slot ⦃ next => Updated atoms next target key slot ⦄ := by
  unfold failure_watch.add_occurrence
  cases key with
  | none => exact (WP.spec_ok _).mpr (Updated.no_change (by simp))
  | some atom =>
    step with UScalar.cast_inBounds_spec .Usize atom (u32_fits_usize atom) as ⟨index, hindex⟩
    split
    · rename_i hb
      have hi : index.val < atoms.val.length := by scalar_tac
      cases target <;> dsimp only
      all_goals
        step with Vec.index_mut_usize_spec atoms index hi as ⟨old, write, hold, hwrite⟩
        have hlookup : atoms.val[index.val]? = some old := by rw [hold, List.getElem?_eq_getElem hi]
        first
        | step with Vec.push_spec old.input slot (hroom _ _ hlookup) as ⟨inserted, hpush⟩
          exact update_at hindex hlookup (by rw [hwrite, Vec.set_val_eq]; rfl) hpush
        | step with Vec.push_spec old.output slot (hroom _ _ hlookup) as ⟨inserted, hpush⟩
          exact update_at hindex hlookup (by rw [hwrite, Vec.set_val_eq]; rfl) hpush
    · rename_i hb
      refine (WP.spec_ok _).mpr (Updated.no_change ?_)
      intro i hi he
      simp only [Option.map_some, Option.some.injEq] at he
      scalar_tac

private theorem RowsAt.advance {atoms middle next : Vec Occurrences} {entries : List Evidence}
    {slot : Usize} {entry : Evidence} (h : RowsAt atoms entries slot.val)
    (he : entries[slot.val]? = some entry)
    (hinput : Updated atoms middle .Input (pin entry.mask .Input) slot)
    (houtput : Updated middle next .Output (pin entry.mask .Output) slot) :
    RowsAt next entries (slot.val + 1) := by
  intro i row hr side
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have hm : i < middle.val.length := houtput.length ▸ hi
  have ha : i < atoms.val.length := hinput.length ▸ hm
  have h₁ := hinput.effect i _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hm) side
  have h₂ := houtput.effect i _ _ (List.getElem?_eq_getElem hm) hr side
  rw [h₂, h₁, h _ _ (List.getElem?_eq_getElem ha), occurrenceSlots_next]
  cases side <;> simp [premiseAt, he, coordinateId]

private theorem index_entries_spec (atoms : Vec Occurrences) (entries : Slice Evidence)
    (hzero : RowsAt atoms entries.val 0) :
    failure_watch.index_entries atoms entries ⦃ next =>
      next.val.length = atoms.val.length ∧ RowsAt next entries.val entries.val.length ⦄ := by
  unfold failure_watch.index_entries failure_watch.index_entries_loop
  apply loop.spec_decr_nat (fun state : Vec Occurrences × Usize => entries.val.length - state.2.val)
    (fun state => state.2.val ≤ entries.val.length ∧ state.1.val.length = atoms.val.length ∧
      RowsAt state.1 entries.val state.2.val)
  · rintro ⟨v, slot⟩ ⟨hslot, hv, hrows⟩
    unfold failure_watch.index_entries_loop.body
    dsimp only at hslot hv hrows ⊢
    split
    · rename_i hlt
      have hin : slot.val < entries.val.length := by scalar_tac
      step with Slice.index_usize_spec entries slot hin as ⟨entry, hentry⟩
      have hlookup : entries.val[slot.val]? = some entry := by rw [hentry, List.getElem?_eq_getElem hin]
      step with array_input_spec entry.mask as ⟨input, hinput⟩
      step with array_output_spec entry.mask as ⟨output, houtput⟩
      have hroom : ∀ (i : Nat) (row : Occurrences) side, v.val[i]? = some row → (bucket row side).val.length < Usize.max := by
        intro i row side he
        have hc := occurrenceSlots_length entries.val side i slot.val
        rw [← hrows _ _ he side, List.length_map] at hc
        scalar_tac
      step with add_occurrence_spec v .Input input slot (fun i row he => hroom i row .Input he)
        as ⟨middle, hm⟩
      have hroom' : ∀ (i : Nat) (row : Occurrences), middle.val[i]? = some row → (bucket row .Output).val.length < Usize.max := by
        intro i row he
        have hi := (List.getElem?_eq_some_iff.mp he).1
        have hin' : i < v.val.length := hm.length ▸ hi
        have hlocal := hm.effect i _ row (List.getElem?_eq_getElem hin') he .Output
        simp [coordinateId] at hlocal
        have hs := congrArg List.length hlocal
        simp only [List.length_map] at hs
        exact hs ▸ hroom i _ .Output (List.getElem?_eq_getElem hin')
      step with add_occurrence_spec middle .Output output slot hroom' as ⟨next, hn⟩
      step with Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac) as ⟨done, hdone⟩
      have hstep := hrows.advance hlookup (hinput ▸ hm) (houtput ▸ hn)
      refine ⟨by scalar_tac, hn.length.trans (hm.length.trans hv), ?_, by scalar_tac⟩
      have hs : done.val = slot.val + 1 := by scalar_tac
      simpa [hs] using hstep
    · rename_i hge
      have he : slot.val = entries.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hv, he ▸ hrows⟩
  · exact ⟨Nat.zero_le _, rfl, hzero⟩

structure IndexAt (source : source_failures.SourceFailures) (width : Nat)
    (watches : failure_watch.Watches) : Prop where
  source_eq : watches.source = source
  width : watches.atoms.val.length = width
  exact : RowsAt watches.atoms source.lemmas.lemmas.val source.lemmas.lemmas.val.length

def BuildAt (source : source_failures.SourceFailures) (width fuel : Usize) :
    failure_watch.Build → Prop
  | .Ready watches charged => IndexAt source width.val watches ∧
      charged.val = width.val + 3 * source.lemmas.lemmas.val.length ∧ charged.val ≤ fuel.val
  | .CapacityLimit => ProducerStreams.maxSlots < width.val
  | .WorkLimit => fuel.val < width.val + 3 * source.lemmas.lemmas.val.length

theorem build_spec (source : source_failures.SourceFailures) (width fuel : Usize) :
    failure_watch.Watches.build source width fuel ⦃ out => BuildAt source width fuel out ⦄ := by
  unfold failure_watch.Watches.build
  step with ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr (by dsimp [BuildAt]; scalar_tac)
  · step with watch_evidence_spec source as ⟨entries, hent⟩
    split
    · exact (WP.spec_ok _).mpr (by dsimp [BuildAt]; scalar_tac)
    · step with Usize.sub_spec (x := fuel) (y := width) (by scalar_tac) as ⟨remaining, hremaining, _⟩
      step with Usize.div_spec (x := remaining) (y := 3#usize) (by simp) as ⟨maxLemmas, hmax⟩
      have hlen : entries.val.length = source.lemmas.lemmas.val.length := by simp [hent, Vec.deref, Slice.from_val]
      split
      · exact (WP.spec_ok _).mpr (by dsimp [BuildAt]; scalar_tac)
      · have hbudget : width.val + 3 * entries.val.length ≤ fuel.val := by scalar_tac
        step with empty_atoms_spec width as ⟨empty, hempty⟩
        step with index_entries_spec empty entries (empty_rows hempty entries.val) as ⟨buckets, hwidth, hb⟩
        step with Usize.mul_spec (x := 3#usize) (y := entries.len) (by scalar_tac) as ⟨cost, hcost⟩
        step with Usize.add_spec (x := width) (y := cost) (by scalar_tac) as ⟨charged, hcharged⟩
        refine ⟨⟨rfl, by simpa [hempty] using hwidth, ?_⟩, by scalar_tac, by scalar_tac⟩
        simpa only [hent, Vec.deref, Slice.from_val, hlen] using hb

end RwLogVerified.FailureWatch
