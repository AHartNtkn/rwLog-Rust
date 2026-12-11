import RwLogVerified.FiniteClosure
import RwLogVerified.ProducerStreamsInit
import RwLog.Optimized.IndexedJoins

/-!
# Native finite path projection

A published row records the possible endpoints for exactly one suffix and
separator value. The stages and variable restrictions stay fixed while
rows are built, published, and repeatedly observed.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.SeparatorPath

open RwLogVerified.FiniteClosure (Fact Within RowsAt rowAt rowAt_get bit valid_facts_spec
  fits_capacity_spec empty_membership_spec adjacency_spec)

abbrev Mask := Vec Bool
abbrev Layer := Vec Mask
abbrev NativeStage := separator_path.Stage

def enabled (stage : NativeStage) (source : Nat) : Bool := bit stage.allow.val source

def nextVertices (stage : NativeStage) (source : Nat) : List Usize := rowAt stage.rows.val source

structure StageAt (width : Nat) (stage : NativeStage) : Prop where
  allowSize : stage.allow.val.length = width
  rowsSize : stage.rows.val.length = width
  live : ∀ (source target : Usize), target ∈ nextVertices stage source.val → target.val < width

/-- This relational semantics expands each path edge existentially. Its
output records only the last coordinate, subject to its restriction. -/
def ReachIf (finish : Nat → Prop) : List NativeStage → Nat → Nat → Prop
  | [], x, z => x = z ∧ finish z
  | stage :: tail, x, z =>
    enabled stage x = true ∧ ∃ y ∈ nextVertices stage x, ReachIf finish tail y.val z

def Reach (finish : List Bool) := ReachIf (fun z => bit finish z = true)

def suffixAt (stages : List NativeStage) (suffix : Nat) : List NativeStage :=
  stages.drop (stages.length - suffix)

theorem ReachIf.append (finish : Nat → Prop) (first last : List NativeStage) (x z : Nat) :
    ReachIf finish (first ++ last) x z ↔
      ∃ separator, ReachIf (fun _ => True) first x separator ∧ ReachIf finish last separator z := by
  induction first generalizing x with
  | nil => simp [ReachIf]
  | cons stage first ih =>
    simp only [List.cons_append, ReachIf, ih]
    constructor
    · rintro ⟨ha, y, hy, z, hb, hz⟩
      exact ⟨z, ⟨ha, y, hy, hb⟩, hz⟩
    · rintro ⟨z, ⟨ha, y, hy, hb⟩, hz⟩
      exact ⟨ha, y, hy, z, hb, hz⟩

structure RowAt (width : Nat) (semantics : Nat → Prop) (row : Mask) : Prop where
  size : row.val.length = width
  exact : ∀ target, target < width → (bit row.val target = true ↔ semantics target)

structure RowsPrefix (width : Nat) (semantics : Nat → Nat → Prop) (rows : Layer) : Prop where
  length_le : rows.val.length ≤ width
  row : ∀ source row, rows.val[source]? = some row → RowAt width (semantics source) row

structure LayerAt (width : Nat) (semantics : Nat → Nat → Prop) (rows : Layer) : Prop extends
    RowsPrefix width semantics rows where
  size : rows.val.length = width

structure PathAt (path : separator_path.Path) : Prop where
  stages : ∀ stage ∈ path.stages.val, StageAt path.finish.val.length stage
  widthBound : path.finish.val.length ≤ RwLogVerified.ProducerStreams.maxSlots
  stagesBound : path.stages.val.length < RwLogVerified.ProducerStreams.maxSlots
  completedLength : path.completed.val.length ≤ path.stages.val.length + 1
  completed : ∀ suffix layer, path.completed.val[suffix]? = some layer →
    LayerAt path.finish.val.length (Reach path.finish.val (suffixAt path.stages.val suffix)) layer
  building : RowsPrefix path.finish.val.length
    (Reach path.finish.val (suffixAt path.stages.val path.completed.val.length)) path.building
  terminal : path.stages.val.length < path.completed.val.length → path.building.val = []

private theorem bit_get {row : List Bool} {i : Nat} (hi : i < row.length) :
    bit row i = row[i] := by
  simp only [bit, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem bit_set_eq {row : List Bool} {i : Nat} (hi : i < row.length) (b : Bool) :
    bit (row.set i b) i = b := by
  simp only [bit, List.getElem?_set_self hi, Option.getD_some]

private theorem bit_set_ne (row : List Bool) {i j : Nat} (hn : i ≠ j) (b : Bool) :
    bit (row.set i b) j = bit row j := by
  simp only [bit, List.getElem?_set_ne hn]

private theorem bit_empty (width : Nat) (z : Nat) : bit (List.replicate width false) z = false := by
  by_cases hz : z < width
  · have hn : z < (List.replicate width false).length := by simpa using hz
    rw [bit_get hn, List.getElem_replicate]
  · have hn : (List.replicate width false).length ≤ z := by simp; omega
    simp only [bit, List.getElem?_eq_none hn, Option.getD_none]

/-- A native checked factor owns the same restriction and exactly the
indexed input relation. Invalid coordinates cannot enter a live row. -/
theorem stage_check_spec (vertices : Usize) (edges : Slice Fact) (allow : Mask) (capacity : Usize) :
    separator_path.Stage.check vertices edges allow capacity ⦃ result =>
      match result with
      | .Ready stage => StageAt vertices.val stage ∧ stage.allow = allow ∧
          RowsAt vertices.val edges.val stage.rows.val
      | .Invalid => allow.val.length ≠ vertices.val ∨ ∃ pair ∈ edges.val, ¬ Within vertices.val pair
      | .CapacityLimit => RwLogVerified.ProducerStreams.maxSlots < vertices.val ∨
          RwLogVerified.ProducerStreams.maxSlots < capacity.val ∨ capacity.val < edges.val.length ⦄ := by
  unfold separator_path.Stage.check
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr (Or.inl (by scalar_tac))
  split
  · exact (WP.spec_ok _).mpr (Or.inr (Or.inl (by scalar_tac)))
  split
  · exact (WP.spec_ok _).mpr (Or.inr (Or.inr (by scalar_tac)))
  split
  · exact (WP.spec_ok _).mpr (Or.inl (by scalar_tac))
  rename_i hwidth
  step with valid_facts_spec edges vertices as ⟨valid, hv⟩
  cases valid with
  | false =>
    have hn : ¬ ∀ pair ∈ edges.val, Within vertices.val pair := fun hg => Bool.false_ne_true (hv.mpr hg)
    push Not at hn
    exact (WP.spec_ok _).mpr (Or.inr hn)
  | true =>
    simp only [ite_true]
    have hg := hv.mp rfl
    change WP.spec (Aeneas.Std.bind (finite_closure.adjacency vertices edges) _) _
    apply WP.spec_bind (adjacency_spec vertices edges hg)
    intro rows ha
    refine (WP.spec_ok _).mpr ⟨⟨by scalar_tac, ha.size, ?_⟩, rfl, ha⟩
    intro source target hm
    exact (hg _ ((ha.lookup source target).mp hm)).2

private theorem same_carrier_loop_spec (stages : Slice NativeStage) (vertices position : Usize)
    (hstart : position.val ≤ stages.val.length)
    (hmatched : ∀ stage ∈ stages.val.take position.val, stage.allow.val.length = vertices.val) :
    separator_path.same_carrier_loop stages vertices position ⦃ valid =>
      valid = true ↔ ∀ stage ∈ stages.val, stage.allow.val.length = vertices.val ⦄ := by
  unfold separator_path.same_carrier_loop
  apply loop.spec_decr_nat (fun p : Usize => stages.val.length - p.val)
    (fun p => p.val ≤ stages.val.length ∧
      ∀ stage ∈ stages.val.take p.val, stage.allow.val.length = vertices.val)
  · intro cursor ⟨hle, hm⟩
    unfold separator_path.same_carrier_loop.body
    dsimp only
    split
    · rename_i hd
      have hi : cursor.val < stages.val.length := by scalar_tac
      step with Slice.index_usize_spec stages cursor hi as ⟨stage, hs⟩
      split
      · have hne : stage.allow.val.length ≠ vertices.val := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨fun e => (Bool.false_ne_true e).elim,
          fun h => (hne (h stage (hs ▸ List.getElem_mem hi))).elim⟩
      · have he : stage.allow.val.length = vertices.val := by scalar_tac
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hs]
        intro other hother
        rcases List.mem_append.mp hother with h | h
        · exact hm other h
        · obtain rfl := List.mem_singleton.mp h
          exact he
    · have he : cursor.val = stages.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨fun _ => by simpa only [he, List.take_length] using hm, fun _ => rfl⟩
  · exact ⟨hstart, hmatched⟩

private theorem same_carrier_spec (stages : Slice NativeStage) (vertices : Usize) :
    separator_path.same_carrier stages vertices ⦃ valid =>
      valid = true ↔ ∀ stage ∈ stages.val, stage.allow.val.length = vertices.val ⦄ :=
  same_carrier_loop_spec stages vertices 0#usize (by simp) (by simp)

private def MergeAt (before other out : List Bool) (cursor : Nat) : Prop :=
  out.length = before.length ∧ cursor ≤ out.length ∧
    ∀ z < out.length, bit out z = if z < cursor then bit before z || bit other z else bit before z

private theorem merge_loop_spec (before : List Bool) (out other : Slice Bool) (cursor : Usize)
    (hs : other.val.length = before.length) (hm : MergeAt before other.val out.val cursor.val) :
    separator_path.merge_loop out other cursor ⦃ next => next.val.length = before.length ∧
      ∀ z < next.val.length, bit next.val z = (bit before z || bit other.val z) ⦄ := by
  unfold separator_path.merge_loop
  apply loop.spec_decr_nat (fun state : Slice Bool × Usize => before.length - state.2.val)
    (fun state => MergeAt before other.val state.1.val state.2.val)
  · rintro ⟨out, cursor⟩ ⟨hl, hp, hbits⟩
    change out.val.length = before.length at hl
    change cursor.val ≤ out.val.length at hp
    change ∀ z < out.val.length, bit out.val z =
      if z < cursor.val then bit before z || bit other.val z else bit before z at hbits
    unfold separator_path.merge_loop.body
    dsimp only
    split
    · have hi : cursor.val < out.val.length := by scalar_tac
      have hr : cursor.val < other.val.length := by omega
      step with Slice.index_usize_spec other cursor hr as ⟨b, hb⟩
      step with Slice.index_usize_spec out cursor hi as ⟨a, ha⟩
      step with Slice.update_spec out cursor (a || b) hi as ⟨updated, hu⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      have hlength : updated.val.length = out.val.length := by simp only [hu, Slice.set_val_eq, List.length_set]
      refine ⟨⟨hlength.trans hl, by omega, ?_⟩, by omega⟩
      intro z hz
      have hz' : z < out.val.length := by omega
      by_cases hzCur : z = cursor.val
      · subst z
        have ha' : bit out.val cursor.val = bit before cursor.val := by
          simpa only [lt_irrefl, ite_false] using hbits cursor.val hi
        rw [hu, Slice.set_val_eq, bit_set_eq hi, ← ha', bit_get hi, bit_get hr, ha, hb, ite_eq_left (by omega)]
      · rw [hu, Slice.set_val_eq, bit_set_ne _ (Ne.symm hzCur), hbits z hz']
        by_cases h : z < cursor.val
        · rw [ite_eq_left h, ite_eq_left (by omega : z < next.val)]
        · rw [ite_eq_right h, ite_eq_right (by omega : ¬ z < next.val)]
    · have he : cursor.val = out.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hl, fun z hz => by simpa only [he, ite_eq_left hz] using hbits z hz⟩
  · exact hm

theorem merge_spec (out other : Slice Bool) (hsize : other.val.length = out.val.length) :
    separator_path.merge out other ⦃ next => next.val.length = out.val.length ∧
      ∀ z < next.val.length, bit next.val z = (bit out.val z || bit other.val z) ⦄ :=
  merge_loop_spec out.val out other 0#usize hsize ⟨rfl, by simp, by simp⟩

private def TargetsAt (before : List Bool) (neighbors : List Usize) (meaning : Nat → Nat → Prop)
    (out : List Bool) (cursor : Nat) : Prop :=
  out.length = before.length ∧ cursor ≤ neighbors.length ∧
    ∀ z < out.length, bit out z = true ↔
      bit before z = true ∨ ∃ y ∈ neighbors.take cursor, meaning y.val z

private theorem merge_targets_loop_spec (before : List Bool) (out : Slice Bool)
    (earlier : Slice Mask) (neighbors : Slice Usize) (cursor : Usize) (meaning : Nat → Nat → Prop)
    (hlive : ∀ y ∈ neighbors.val, y.val < earlier.val.length)
    (hrows : ∀ i row, earlier.val[i]? = some row → RowAt before.length (meaning i) row)
    (hinit : TargetsAt before neighbors.val meaning out.val cursor.val) :
    separator_path.merge_targets_loop out earlier neighbors cursor ⦃ next =>
      next.val.length = before.length ∧ ∀ z < next.val.length, bit next.val z = true ↔
        bit before z = true ∨ ∃ y ∈ neighbors.val, meaning y.val z ⦄ := by
  unfold separator_path.merge_targets_loop
  apply loop.spec_decr_nat (fun state : Slice Bool × Usize => neighbors.val.length - state.2.val)
    (fun state => TargetsAt before neighbors.val meaning state.1.val state.2.val)
  · rintro ⟨out, cursor⟩ ⟨hwidth, hcursor, hbits⟩
    change out.val.length = before.length at hwidth
    change cursor.val ≤ neighbors.val.length at hcursor
    change ∀ z < out.val.length, bit out.val z = true ↔ _ at hbits
    unfold separator_path.merge_targets_loop.body
    dsimp only
    split
    · have hi : cursor.val < neighbors.val.length := by scalar_tac
      step with Slice.index_usize_spec neighbors cursor hi as ⟨y, hy⟩
      have hy' : y.val < earlier.val.length := hlive y (hy ▸ List.getElem_mem hi)
      step with Slice.index_usize_spec earlier y hy' as ⟨row, hrow⟩
      have hvalue := hrows y.val row (hrow ▸ List.getElem?_eq_getElem hy')
      have hr : row.deref.val.length = out.val.length := by
        rw [hwidth]
        simpa only [Vec.deref, Slice.from_val] using hvalue.size
      step with merge_spec out row.deref hr as ⟨merged, hlen, hmerged⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have he : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨⟨hlen.trans hwidth, by omega, ?_⟩, by omega⟩
      intro z hz
      have hz' : z < out.val.length := by omega
      have hz'' : z < before.length := by omega
      rw [hmerged z hz, Bool.or_eq_true, hbits z hz', he, List.take_succ_eq_append_getElem hi, ← hy]
      have hpoint : bit row.deref.val z = true ↔ meaning y.val z := by
        simpa only [Vec.deref, Slice.from_val] using hvalue.exact z hz''
      rw [hpoint]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | ⟨other, hm, hr⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨other, Or.inl hm, hr⟩
        · exact Or.inr ⟨y, Or.inr rfl, h⟩
      · rintro (h | ⟨other, hm | rfl, ht⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨other, hm, ht⟩)
        · exact Or.inr ht
    · have he : cursor.val = neighbors.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hwidth, by simpa only [he, List.take_length] using hbits⟩
  · exact hinit

theorem merge_targets_spec (out : Slice Bool) (earlier : Slice Mask) (neighbors : Slice Usize)
    (meaning : Nat → Nat → Prop) (hlive : ∀ y ∈ neighbors.val, y.val < earlier.val.length)
    (hrows : ∀ i row, earlier.val[i]? = some row → RowAt out.val.length (meaning i) row) :
    separator_path.merge_targets out earlier neighbors ⦃ next =>
      next.val.length = out.val.length ∧ ∀ z < next.val.length, bit next.val z = true ↔
        bit out.val z = true ∨ ∃ y ∈ neighbors.val, meaning y.val z ⦄ :=
  merge_targets_loop_spec out.val out earlier neighbors 0#usize meaning hlive hrows ⟨rfl, by simp, by simp⟩

theorem terminal_spec (width separator : Usize) (accept : Bool) (hsep : separator.val < width.val) :
    separator_path.terminal width separator accept ⦃ mask =>
      RowAt width.val (fun z => separator.val = z ∧ accept = true) mask ⦄ := by
  unfold separator_path.terminal
  step with empty_membership_spec width as ⟨empty, he⟩
  have hi : separator.val < empty.val.length := by simpa only [he, List.length_replicate] using hsep
  step with Vec.index_mut_usize_spec empty separator hi as ⟨_, write, _, hw⟩
  have hbits : (write accept).val = (List.replicate width.val false).set separator.val accept := by
    rw [hw, Vec.set_val_eq, he]
  refine ⟨by simp only [hbits, List.length_set, List.length_replicate], ?_⟩
  intro target _
  by_cases ht : target = separator.val
  · subst target
    rw [hbits, bit_set_eq (by simpa using hsep)]
    simp
  · simp only [hbits, bit_set_ne _ (Ne.symm ht), bit_empty, Bool.false_eq_true, Ne.symm ht, false_and]

theorem extend_spec (stage : NativeStage) (earlier : Slice Mask) (separator : Usize)
    (width : Nat) (meaning : Nat → Nat → Prop) (hstage : StageAt width stage)
    (hsep : separator.val < width) (hwidth : earlier.val.length = width)
    (hrows : ∀ i row, earlier.val[i]? = some row → RowAt width (meaning i) row) :
    separator_path.extend stage earlier separator ⦃ out count rejected =>
      RowAt width (fun z => enabled stage separator.val = true ∧
        ∃ y ∈ nextVertices stage separator.val, meaning y.val z) out ∧
      count.val = (if enabled stage separator.val then (nextVertices stage separator.val).length else 0) ∧
      rejected = !enabled stage separator.val ⦄ := by
  unfold separator_path.extend
  step with empty_membership_spec stage.allow.len as ⟨empty, he⟩
  have hallow : separator.val < stage.allow.val.length := hstage.allowSize.symm ▸ hsep
  step with Vec.index_usize_spec stage.allow separator hallow as ⟨accept, ha⟩
  have hbit : enabled stage separator.val = accept := by rw [enabled, bit_get hallow, ha]
  have he' : empty.val = List.replicate width false := by simpa only [Vec.len_val, hstage.allowSize] using he
  cases accept with
  | false =>
    refine (WP.spec_ok _).mpr ⟨⟨by simp only [he', List.length_replicate], ?_⟩, ?_, ?_⟩
    · intro z _
      simp only [hbit, he', bit_empty, Bool.false_eq_true, false_and]
    · simp [hbit]
    · simp [hbit]
  | true =>
    simp only [↓reduceIte]
    have hs : separator.val < stage.rows.val.length := hstage.rowsSize.symm ▸ hsep
    step with Vec.index_usize_spec stage.rows separator hs as ⟨neighbors, hn⟩
    have hneighbors : neighbors.deref.val = nextVertices stage separator.val := by
      rw [nextVertices, rowAt_get hs, ← hn]
      simp only [Vec.deref, Slice.from_val]
    simp only [Vec.deref_mut, lift, bind_ok]
    have hne (y : Usize) (hy : y ∈ neighbors.deref.val) : y.val < earlier.val.length := by
      rw [hwidth]
      exact hstage.live _ _ (hneighbors ▸ hy)
    have hw : empty.slice.val.length = width := by
      change empty.val.length = width
      simp only [he', List.length_replicate]
    step with merge_targets_spec empty.slice earlier neighbors.deref meaning hne
      (fun i row h => hw.symm ▸ hrows i row h) as ⟨merged, hsize, hmerged⟩
    refine ⟨⟨hsize.trans hw, ?_⟩, ?_, ?_⟩
    · intro z hz
      have hz' : z < merged.val.length := by omega
      have h := hmerged z hz'
      change bit merged.val z = true ↔ _
      rw [hneighbors] at h
      simpa only [show empty.slice.val = empty.val from rfl, he', bit_empty, Bool.false_eq_true,
        false_or, hbit, true_and] using h
    · simp only [hbit, ↓reduceIte, Vec.len_val]
      simpa only [Vec.deref, Slice.from_val] using congrArg List.length hneighbors
    · simp only [hbit, Bool.not_true]

private theorem suffix_zero (stages : List NativeStage) : suffixAt stages 0 = [] := by
  simp [suffixAt]

@[simp] theorem suffix_full (stages : List NativeStage) : suffixAt stages stages.length = stages := by
  simp [suffixAt]

private theorem suffix_cons (stages : List NativeStage) (suffix : Nat)
    (hn : 0 < suffix) (hl : suffix ≤ stages.length) :
    suffixAt stages suffix =
      stages[stages.length - suffix]'(by omega) :: suffixAt stages (suffix - 1) := by
  unfold suffixAt
  rw [List.drop_eq_getElem_cons (by omega : stages.length - suffix < stages.length)]
  congr 2
  omega

def mergedRows (stages : List NativeStage) (separator : Nat) : Nat :=
  match stages with
  | [] => 0
  | first :: _ => if enabled first separator then (nextVertices first separator).length else 0

def rejectedRow (finish : List Bool) (stages : List NativeStage) (separator : Nat) : Bool :=
  match stages with
  | [] => !bit finish separator
  | first :: _ => !enabled first separator

theorem build_row_spec (stages : Slice NativeStage) (finish : Slice Bool)
    (completed : Slice Layer) (suffix separator : Usize) (hle : suffix.val ≤ stages.val.length)
    (hsep : separator.val < finish.val.length) (havailable : suffix.val ≤ completed.val.length)
    (hstage : ∀ stage ∈ stages.val, StageAt finish.val.length stage)
    (hlayers : ∀ s cells, completed.val[s]? = some cells →
      LayerAt finish.val.length (Reach finish.val (suffixAt stages.val s)) cells) :
    separator_path.build_row stages finish completed suffix separator ⦃ mask count rejected =>
      RowAt finish.val.length (Reach finish.val (suffixAt stages.val suffix.val) separator.val) mask ∧
        count.val = mergedRows (suffixAt stages.val suffix.val) separator.val ∧
        rejected = rejectedRow finish.val (suffixAt stages.val suffix.val) separator.val ⦄ := by
  unfold separator_path.build_row
  split
  · have hz : suffix.val = 0 := by scalar_tac
    step with Slice.index_usize_spec finish separator hsep as ⟨accept, ha⟩
    have hbit : bit finish.val separator.val = accept := by rw [bit_get hsep, ha]
    step with terminal_spec finish.len separator accept (by scalar_tac) as ⟨row, hr⟩
    have hsize : row.val.length = finish.val.length := by
      have h := hr.size
      scalar_tac
    refine ⟨⟨hsize, ?_⟩, ?_, ?_⟩
    · intro z hz'
      have hz'' : z < finish.len.val := by scalar_tac
      rw [hr.exact z hz'', hz, suffix_zero, Reach, ReachIf]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, hbit.trans h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, hbit.symm.trans h⟩
    · simp [hz, suffix_zero, mergedRows]
    · rw [hz, suffix_zero, rejectedRow, hbit]
      cases accept <;> rfl
  · have hn : 0 < suffix.val := by scalar_tac
    step with Usize.sub_spec (x := stages.len) (y := suffix) (by scalar_tac) as ⟨head, hh, _⟩
    have hhead : head.val = stages.val.length - suffix.val := by scalar_tac
    have hi : head.val < stages.val.length := by omega
    step with Slice.index_usize_spec stages head hi as ⟨stage, hs⟩
    have hvalid := hstage stage (hs ▸ List.getElem_mem hi)
    step with Usize.sub_spec (x := suffix) (y := 1#usize) (by scalar_tac) as ⟨prior, hp, _⟩
    have hprior : prior.val = suffix.val - 1 := by scalar_tac
    have hj : prior.val < completed.val.length := by omega
    step with Slice.index_usize_spec completed prior hj as ⟨rows, hr⟩
    have hprev := hlayers prior.val rows (hr ▸ List.getElem?_eq_getElem hj)
    have hshape : suffixAt stages.val suffix.val = stage :: suffixAt stages.val prior.val := by
      rw [suffix_cons stages.val suffix.val hn hle, hprior]
      have he := congrArg (fun i => stages.val[i]?) hhead
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at he
      rw [hs, Option.some.inj he]
    have hwidth : rows.deref.val.length = finish.val.length := by
      simpa only [Vec.deref, Slice.from_val] using hprev.size
    have hrows (i : Nat) (row : Mask) (hraw : rows.deref.val[i]? = some row) :
        RowAt finish.val.length (Reach finish.val (suffixAt stages.val prior.val) i) row := by
      apply hprev.row i row
      simpa only [Vec.deref, Slice.from_val] using hraw
    refine WP.spec_mono (extend_spec stage rows.deref separator finish.val.length
      (Reach finish.val (suffixAt stages.val prior.val)) hvalid hsep hwidth hrows) ?_
    rintro ⟨row, count, reject⟩ h
    rw [hshape]
    exact h

/-- Includes the identity layer, each stage layer, and any layer currently
being assembled. This cap measures Boolean cells in the retained cache. -/
def cacheCells (stages width : Nat) : Nat := (stages + 1) * (width * width)

theorem start_spec (stages : Vec NativeStage) (finish : Mask) (capacity : Usize)
    (hs : ∀ stage ∈ stages.val, StageAt stage.allow.val.length stage) :
    separator_path.Path.start stages finish capacity ⦃ result =>
      match result with
      | .Ready path => PathAt path ∧ path.stages = stages ∧ path.finish = finish ∧
          path.completed.val = [] ∧ path.building.val = [] ∧
          cacheCells stages.val.length finish.val.length ≤ capacity.val
      | .Invalid => ∃ stage ∈ stages.val, stage.allow.val.length ≠ finish.val.length
      | .CapacityLimit => True ⦄ := by
  unfold separator_path.Path.start
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  split
  · exact (WP.spec_ok _).mpr trivial
  rename_i hbWidth
  split
  · exact (WP.spec_ok _).mpr trivial
  rename_i hbStages
  have hwidth : finish.val.length ≤ RwLogVerified.ProducerStreams.maxSlots := by scalar_tac
  have hstages : stages.val.length < RwLogVerified.ProducerStreams.maxSlots := by scalar_tac
  have checked (hcap : cacheCells stages.val.length finish.val.length ≤ capacity.val) :
      (do
        let valid ← separator_path.same_carrier stages.deref finish.len
        if valid then ok (.Ready ⟨stages, finish, Vec.new Layer, Vec.new Mask⟩)
        else ok .Invalid : Result separator_path.Start) ⦃ result =>
          match result with
          | .Ready path => PathAt path ∧ path.stages = stages ∧ path.finish = finish ∧
              path.completed.val = [] ∧ path.building.val = [] ∧
              cacheCells stages.val.length finish.val.length ≤ capacity.val
          | .Invalid => ∃ stage ∈ stages.val, stage.allow.val.length ≠ finish.val.length
          | .CapacityLimit => True ⦄ := by
    step with same_carrier_spec stages.deref finish.len as ⟨valid, hv⟩
    have hshape : valid = true ↔ ∀ stage ∈ stages.val, stage.allow.val.length = finish.val.length := by
      simpa only [Vec.deref, Vec.len_val, Slice.from_val] using hv
    cases valid with
    | false =>
      have hn : ¬ ∀ stage ∈ stages.val, stage.allow.val.length = finish.val.length :=
        fun h => Bool.false_ne_true (hshape.mpr h)
      push Not at hn
      exact (WP.spec_ok _).mpr hn
    | true =>
      have stageShape (stage : NativeStage) (h : stage ∈ stages.val) : StageAt finish.val.length stage :=
        (hshape.mp rfl stage h) ▸ hs stage h
      refine (WP.spec_ok _).mpr ⟨⟨stageShape, hwidth, hstages, by simp, ?_, ⟨by simp, ?_⟩, ?_⟩,
        rfl, rfl, rfl, rfl, hcap⟩
      · intro i row h
        simp at h
      · intro i row h
        simp at h
      · simp
  step with fits_capacity_spec finish.len capacity as ⟨fits, hf⟩
  split
  · rename_i hfit
    have hfit' := hf.mp hfit
    step with Usize.mul_spec (x := finish.len) (y := finish.len) (by scalar_tac) as ⟨slots, hslots⟩
    have hm : slots.val = finish.val.length * finish.val.length := by scalar_tac
    split
    · have hnonzero : slots.val ≠ 0 := by scalar_tac
      step with Usize.add_spec (x := stages.len) (y := 1#usize) (by scalar_tac) as ⟨layers, hlayers⟩
      step with Usize.div_spec capacity (y := slots) hnonzero as ⟨room, hdiv⟩
      split
      · exact (WP.spec_ok _).mpr trivial
      · apply checked
        unfold cacheCells
        rw [← hm, ← Nat.le_div_iff_mul_le (Nat.zero_lt_of_ne_zero hnonzero), ← hdiv]
        scalar_tac
    · have hz : slots.val = 0 := by scalar_tac
      apply checked
      simp only [cacheCells, ← hm, hz, Nat.mul_zero, Nat.zero_le]
  · exact (WP.spec_ok _).mpr trivial

private theorem max_slots_le : RwLogVerified.ProducerStreams.maxSlots ≤ Usize.max := by
  obtain ⟨bound, hb⟩ := WP.spec_exists RwLogVerified.ProducerStreams.max_slots_spec
  rw [← hb]
  scalar_tac

private theorem append_row {width : Nat} {meaning : Nat → Nat → Prop} {rows : Layer} {row : Mask}
    (old : RowsPrefix width meaning rows) (hroom : rows.val.length < width)
    (hrow : RowAt width (meaning rows.val.length) row)
    (next : Layer) (hnext : next.val = rows.val ++ [row]) : RowsPrefix width meaning next := by
  refine ⟨by simp only [hnext, List.length_append, List.length_singleton]; omega, ?_⟩
  intro source cell h
  rw [hnext] at h
  by_cases hlt : source < rows.val.length
  · rw [List.getElem?_append_left hlt] at h
    exact old.row source cell h
  · have hb := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_append, List.length_singleton] at hb
    have he : source = rows.val.length := by omega
    subst source
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at h
    subst cell
    exact hrow

private theorem append_layer {before : separator_path.Path} (h : PathAt before)
    (atWidth : before.building.val.length = before.finish.val.length)
    (next : Vec Layer) (hnext : next.val = before.completed.val ++ [before.building]) :
    ∀ suffix cells, next.val[suffix]? = some cells →
      LayerAt before.finish.val.length (Reach before.finish.val (suffixAt before.stages.val suffix)) cells := by
  intro suffix cells hf
  rw [hnext] at hf
  by_cases hlt : suffix < before.completed.val.length
  · rw [List.getElem?_append_left hlt] at hf
    exact h.completed suffix cells hf
  · have hf' := (List.getElem?_eq_some_iff.1 hf).1
    simp only [List.length_append, List.length_singleton] at hf'
    have he : suffix = before.completed.val.length := by omega
    subst suffix
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hf
    subst cells
    exact ⟨h.building, atWidth⟩

/-- Every tick preserves the immutable factors and the published cache.
The row event accounts for initialized cells, accepted adjacency entries,
and one width-sized Boolean merge for each such entry. -/
def TickAt (before : separator_path.Path) (event : separator_path.Tick)
    (after : separator_path.Path) : Prop :=
  PathAt after ∧ after.stages = before.stages ∧ after.finish = before.finish ∧
    before.completed.val <+: after.completed.val ∧
    match event with
    | .Complete => after = before ∧ before.completed.val.length = before.stages.val.length + 1
    | .Published suffix => suffix.val = before.completed.val.length ∧
        after.completed.val = before.completed.val ++ [before.building] ∧ after.building.val = [] ∧
        before.building.val.length = before.finish.val.length
    | .Row suffix separator initializedCells merged rejected =>
        suffix.val = before.completed.val.length ∧ separator.val = before.building.val.length ∧
        initializedCells.val = before.finish.val.length ∧
        merged.val = mergedRows (suffixAt before.stages.val suffix.val) separator.val ∧
        rejected = rejectedRow before.finish.val (suffixAt before.stages.val suffix.val) separator.val ∧
        after.completed = before.completed ∧
        ∃ row, after.building.val = before.building.val ++ [row]

theorem tick_spec (path : separator_path.Path) (h : PathAt path) :
    path.tick ⦃ event next => TickAt path event next ⦄ := by
  unfold separator_path.Path.tick
  dsimp only
  split
  · have he : path.completed.val.length = path.stages.val.length + 1 := by
      have hb := h.completedLength
      scalar_tac
    exact (WP.spec_ok _).mpr ⟨h, rfl, rfl, ⟨[], by simp⟩, rfl, he⟩
  · have hle : path.completed.val.length ≤ path.stages.val.length := by scalar_tac
    split
    · have hfull : path.building.val.length = path.finish.val.length := by scalar_tac
      have hc : path.completed.val.length < Usize.max :=
        hle.trans_lt (h.stagesBound.trans_le max_slots_le)
      step with Vec.push_spec path.completed path.building hc as ⟨completed, hnew⟩
      have hlen : completed.val.length = path.completed.val.length + 1 := by
        simp only [hnew, List.length_append, List.length_singleton]
      have hout : PathAt {path with completed, building := Vec.new Mask} := by
        refine ⟨h.stages, h.widthBound, h.stagesBound, by change completed.val.length ≤ path.stages.val.length + 1; omega,
          append_layer h hfull completed hnew, ⟨by simp, ?_⟩, ?_⟩
        · intro i row hi
          simp at hi
        · simp
      exact ⟨hout, rfl, rfl, ⟨_, hnew.symm⟩, by scalar_tac, hnew, rfl, hfull⟩
    · have hsep : path.building.val.length < path.finish.val.length := by
        have hle := h.building.length_le
        scalar_tac
      have hstage (stage : NativeStage) (hm : stage ∈ path.stages.deref.val) :
          StageAt path.finish.deref.val.length stage := by
        simpa only [Vec.deref, Slice.from_val] using
          h.stages stage (by simpa only [Vec.deref, Slice.from_val] using hm)
      have hread (suffix : Nat) (layer : Layer) (hr : path.completed.deref.val[suffix]? = some layer) :
          LayerAt path.finish.deref.val.length (Reach path.finish.deref.val
            (suffixAt path.stages.deref.val suffix)) layer := by
        simpa only [Vec.deref, Slice.from_val] using
          h.completed suffix layer (by simpa only [Vec.deref, Slice.from_val] using hr)
      step with build_row_spec path.stages.deref path.finish.deref path.completed.deref path.completed.len
        path.building.len (by simpa only [Vec.len_val, Vec.deref, Slice.from_val] using hle)
        (by simpa only [Vec.len_val, Vec.deref, Slice.from_val] using hsep)
        (by simp only [Vec.len_val, Vec.deref, Slice.from_val, Nat.le_refl]) hstage hread
        as ⟨row, count, reject, hrow, hcount, hreject⟩
      have hrow' : RowAt path.finish.val.length (Reach path.finish.val
          (suffixAt path.stages.val path.completed.val.length) path.building.val.length) row := by
        simpa only [Vec.deref, Slice.from_val, Vec.len_val] using hrow
      have hb : path.building.val.length < Usize.max := hsep.trans_le (h.widthBound.trans max_slots_le)
      step with Vec.push_spec path.building row hb as ⟨building, hnew⟩
      have hout : PathAt {path with building} := by
        refine ⟨h.stages, h.widthBound, h.stagesBound, h.completedLength, h.completed,
          append_row h.building hsep hrow' building hnew, ?_⟩
        intro he
        exact (Nat.not_lt_of_ge hle he).elim
      refine ⟨hout, rfl, rfl, ⟨[], by simp⟩, by scalar_tac, by scalar_tac, by scalar_tac,
        ?_, ?_, rfl, row, hnew⟩
      · simpa only [Vec.deref, Slice.from_val] using hcount
      · simpa only [Vec.deref, Slice.from_val] using hreject

def ValidKey (path : separator_path.Path) (suffix separator endpoint : Usize) : Prop :=
  suffix.val ≤ path.stages.val.length ∧ separator.val < path.finish.val.length ∧
    endpoint.val < path.finish.val.length

def LookupAt (path : separator_path.Path) (suffix separator endpoint : Usize) : separator_path.Lookup → Prop
  | .Invalid => ¬ ValidKey path suffix separator endpoint
  | .Pending => ValidKey path suffix separator endpoint ∧ path.completed.val.length ≤ suffix.val
  | .Known accepted => ValidKey path suffix separator endpoint ∧ suffix.val < path.completed.val.length ∧
      (accepted = true ↔ Reach path.finish.val (suffixAt path.stages.val suffix.val) separator.val endpoint.val)

theorem lookup_spec (path : separator_path.Path) (suffix separator endpoint : Usize) (h : PathAt path) :
    path.lookup suffix separator endpoint ⦃ value => LookupAt path suffix separator endpoint value ⦄ := by
  unfold separator_path.Path.lookup
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (fun h => by have := h.1; scalar_tac)
  have hs : suffix.val ≤ path.stages.val.length := by scalar_tac
  split
  · exact (WP.spec_ok _).mpr (fun h => by have := h.2.1; scalar_tac)
  have hsep : separator.val < path.finish.val.length := by scalar_tac
  split
  · exact (WP.spec_ok _).mpr (fun h => by have := h.2.2; scalar_tac)
  have hend : endpoint.val < path.finish.val.length := by scalar_tac
  split
  · exact (WP.spec_ok _).mpr ⟨⟨hs, hsep, hend⟩, by scalar_tac⟩
  have hsuffix : suffix.val < path.completed.val.length := by scalar_tac
  step with Vec.index_usize_spec path.completed suffix hsuffix as ⟨cells, hc⟩
  have hl := h.completed suffix.val cells (hc ▸ List.getElem?_eq_getElem hsuffix)
  have hi : separator.val < cells.val.length := hl.size.symm ▸ hsep
  step with Vec.index_usize_spec cells separator hi as ⟨row, hr⟩
  have hrow := hl.row separator.val row (hr ▸ List.getElem?_eq_getElem hi)
  have hj : endpoint.val < row.val.length := hrow.size.symm ▸ hend
  step with Vec.index_usize_spec row endpoint hj as ⟨found, hf⟩
  have he : bit row.val endpoint.val = found := by rw [bit_get hj, hf]
  exact ⟨⟨hs, hsep, hend⟩, hsuffix, he ▸ hrow.exact endpoint.val hend⟩

private theorem projected_push_spec (source target : Usize) (out : Vec Fact) (accept : Bool)
    (h : out.val.length < Usize.max) :
    (if accept then Vec.push out (source, target) else ok out) ⦃ emitted =>
      emitted.val = out.val ++ (if accept then [(source, target)] else []) ⦄ := by
  cases accept
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, WP.spec_ok]
  · exact Vec.push_spec out (source, target) h

private def ProjectAt (source : Usize) (mask : List Bool) (cursor : Nat) (out : List Fact) : Prop :=
  cursor ≤ mask.length ∧ out.length ≤ cursor ∧
    ∀ fact : Fact, fact ∈ out ↔ fact.1 = source ∧ fact.2.val < cursor ∧ bit mask fact.2.val = true

private theorem projected_loop_spec (source : Usize) (row : Slice Bool) (out : Vec Fact)
    (cursor : Usize) (h : ProjectAt source row.val cursor.val out.val) :
    separator_path.projected_loop source row out cursor ⦃ result =>
      result.val.length ≤ row.val.length ∧ ∀ fact : Fact, fact ∈ result.val ↔
        fact.1 = source ∧ fact.2.val < row.val.length ∧ bit row.val fact.2.val = true ⦄ := by
  unfold separator_path.projected_loop
  apply loop.spec_decr_nat (fun state : Vec Fact × Usize => row.val.length - state.2.val)
    (fun state => ProjectAt source row.val state.2.val state.1.val)
  · rintro ⟨out, cursor⟩ ⟨hc, ho, hp⟩
    change ∀ fact : Fact, fact ∈ out.val ↔
      fact.1 = source ∧ fact.2.val < cursor.val ∧ bit row.val fact.2.val = true at hp
    change out.val.length ≤ cursor.val at ho
    change cursor.val ≤ row.val.length at hc
    unfold separator_path.projected_loop.body
    dsimp only
    split
    · have hi : cursor.val < row.val.length := by scalar_tac
      have hroom := ho.trans_lt (hi.trans_le row.length_ineq)
      step with Slice.index_usize_spec row cursor hi as ⟨accept, ha⟩
      have hbit : bit row.val cursor.val = accept := by rw [bit_get hi, ha]
      step with projected_push_spec source cursor out accept hroom as ⟨emitted, he⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      have hlen : emitted.val.length ≤ next.val := by cases accept <;> simp [he] <;> omega
      refine ⟨⟨by omega, hlen, ?_⟩, by omega⟩
      intro fact
      rw [he, List.mem_append, hp, hnext]
      constructor
      · rintro (⟨hx, ht, hb⟩ | hnew)
        · exact ⟨hx, by omega, hb⟩
        · cases accept with
          | false => simp at hnew
          | true =>
            have hf : fact = (source, cursor) := by simpa using hnew
            subst fact
            exact ⟨rfl, Nat.lt_succ_self _, hbit⟩
      · rintro ⟨hx, hb, ht⟩
        by_cases hlt : fact.2.val < cursor.val
        · exact Or.inl ⟨hx, hlt, ht⟩
        · have hej : fact.2.val = cursor.val := by omega
          have heq : fact.2 = cursor := by scalar_tac
          have hf : fact = (source, cursor) := Prod.ext hx heq
          rw [hej, hbit] at ht
          exact Or.inr (by simp [ht, hf])
    · have he : cursor.val = row.val.length := by scalar_tac
      rw [WP.spec_ok]
      change out.val.length ≤ row.val.length ∧ _
      exact ⟨by omega, fun fact => he ▸ hp fact⟩
  · exact h

theorem projected_spec (source : Usize) (row : Slice Bool) :
    separator_path.projected source row ⦃ out =>
      out.val.length ≤ row.val.length ∧ ∀ fact : Fact, fact ∈ out.val ↔
        fact.1 = source ∧ fact.2.val < row.val.length ∧ bit row.val fact.2.val = true ⦄ :=
  projected_loop_spec source row (Vec.new Fact) 0#usize ⟨by simp, by simp, by simp⟩

def ProjectionAt (path : separator_path.Path) (source : Usize) : separator_path.Projection → Prop
  | .Invalid => path.finish.val.length ≤ source.val
  | .Pending => source.val < path.finish.val.length ∧ path.completed.val.length ≤ path.stages.val.length
  | .Complete facts => source.val < path.finish.val.length ∧ path.stages.val.length < path.completed.val.length ∧
      facts.val.length ≤ path.finish.val.length ∧
      ∀ fact : Fact, fact ∈ facts.val ↔ fact.1 = source ∧ fact.2.val < path.finish.val.length ∧
        Reach path.finish.val path.stages.val source.val fact.2.val

/-- Complete output is exact existential projection. An unpublished root
reports pending even when no accepted endpoint has yet been observed. -/
theorem project_spec (path : separator_path.Path) (source : Usize) (h : PathAt path) :
    path.project source ⦃ result => ProjectionAt path source result ⦄ := by
  unfold separator_path.Path.project
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (by change path.finish.val.length ≤ source.val; scalar_tac)
  have hsource : source.val < path.finish.val.length := by scalar_tac
  split
  · exact (WP.spec_ok _).mpr ⟨hsource, by scalar_tac⟩
  have hroot : path.stages.len.val < path.completed.val.length := by scalar_tac
  step with Vec.index_usize_spec path.completed path.stages.len hroot as ⟨layer, hl⟩
  have hfull := h.completed path.stages.len.val layer (hl ▸ List.getElem?_eq_getElem hroot)
  have hi : source.val < layer.val.length := hfull.size.symm ▸ hsource
  step with Vec.index_usize_spec layer source hi as ⟨row, hr⟩
  have hrow := hfull.row source.val row (hr ▸ List.getElem?_eq_getElem hi)
  have hrow' : RowAt path.finish.val.length (Reach path.finish.val path.stages.val source.val) row := by
    simpa only [Vec.len_val, suffix_full] using hrow
  step with projected_spec source row.deref as ⟨facts, hlen, hproj⟩
  have hw : row.deref.val.length = path.finish.val.length := by
    simpa only [Vec.deref, Slice.from_val] using hrow'.size
  refine ⟨hsource, by scalar_tac, hlen.trans_eq hw, ?_⟩
  intro fact
  rw [hproj fact, hw]
  have he (hz : fact.2.val < path.finish.val.length) : bit row.deref.val fact.2.val = true ↔
      Reach path.finish.val path.stages.val source.val fact.2.val := by
    simpa only [Vec.deref, Slice.from_val] using hrow'.exact fact.2.val hz
  exact ⟨fun ⟨hx, hz, hm⟩ => ⟨hx, hz, (he hz).mp hm⟩,
    fun ⟨hx, hz, hm⟩ => ⟨hx, hz, (he hz).mpr hm⟩⟩

private theorem spec_result {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem known_result {path : separator_path.Path} {suffix separator endpoint : Usize}
    (h : PathAt path) (hvalid : ValidKey path suffix separator endpoint)
    (hpub : suffix.val < path.completed.val.length) :
    ∃ bit, path.lookup suffix separator endpoint = ok (.Known bit) ∧
      (bit = true ↔ Reach path.finish.val (suffixAt path.stages.val suffix.val) separator.val endpoint.val) := by
  obtain ⟨result, he, hresult⟩ := spec_result (lookup_spec path suffix separator endpoint h)
  cases result with
  | Invalid => exact (hresult hvalid).elim
  | Pending => exact (Nat.not_lt_of_ge hresult.2 hpub).elim
  | Known b => exact ⟨b, he, hresult.2.2⟩

/-- Previously published lookups return the same bit after a native tick.
This is independent of any rows being assembled for a longer suffix. -/
theorem lookup_stable {before after : separator_path.Path} {event : separator_path.Tick}
    {suffix separator endpoint : Usize} (h : PathAt before) (ht : TickAt before event after)
    (hvalid : ValidKey before suffix separator endpoint) (hpub : suffix.val < before.completed.val.length) :
    after.lookup suffix separator endpoint = before.lookup suffix separator endpoint := by
  obtain ⟨hn, hstages, hfinish, ⟨extra, hextra⟩, _⟩ := ht
  have hvalid' : ValidKey after suffix separator endpoint := by
    simpa only [ValidKey, hstages, hfinish] using hvalid
  have hpub' : suffix.val < after.completed.val.length := by
    rw [← hextra, List.length_append]
    omega
  obtain ⟨old, ho, hold⟩ := known_result h hvalid hpub
  obtain ⟨new, hn', hnew⟩ := known_result hn hvalid' hpub'
  rw [hstages, hfinish] at hnew
  have hbits : (old = true) ↔ new = true := hold.trans hnew.symm
  have hb : old = new := by cases old <;> cases new <;> simp_all
  rw [ho, hn', hb]

/-- Different separator assignments with different reachable endpoints
produce different cached observations for that endpoint. -/
theorem distinct_separator {path : separator_path.Path} {suffix a b endpoint : Usize}
    (h : PathAt path) (ha : ValidKey path suffix a endpoint) (hb : ValidKey path suffix b endpoint)
    (hpub : suffix.val < path.completed.val.length)
    (hdiff : ¬ (Reach path.finish.val (suffixAt path.stages.val suffix.val) a.val endpoint.val ↔
      Reach path.finish.val (suffixAt path.stages.val suffix.val) b.val endpoint.val)) :
    ∃ left right, path.lookup suffix a endpoint = ok (.Known left) ∧
      path.lookup suffix b endpoint = ok (.Known right) ∧ left ≠ right := by
  obtain ⟨first, hfirst, hf⟩ := known_result h ha hpub
  obtain ⟨second, hsecond, hs⟩ := known_result h hb hpub
  refine ⟨first, second, hfirst, hsecond, ?_⟩
  rintro rfl
  exact hdiff (hf.symm.trans hs)

def retainedCells (path : separator_path.Path) : Nat :=
  path.completed.val.length * (path.finish.val.length * path.finish.val.length) +
    path.building.val.length * path.finish.val.length

theorem retainedCells_le (path : separator_path.Path) (h : PathAt path) :
    retainedCells path ≤ cacheCells path.stages.val.length path.finish.val.length := by
  unfold retainedCells cacheCells
  by_cases hc : path.stages.val.length < path.completed.val.length
  · have he : path.completed.val.length = path.stages.val.length + 1 := by
      have := h.completedLength
      omega
    simp only [he, h.terminal hc, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  · have hbuild := Nat.mul_le_mul_right path.finish.val.length h.building.length_le
    have hprev := Nat.mul_le_mul_right (path.finish.val.length * path.finish.val.length) (Nat.le_of_not_gt hc)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hprev hbuild

/-- Match the concrete sparse rows and variable restrictions with the pure
finite path interface. Carrier bounds keep every existential choice live. -/
structure StageBridge (width : Nat) (native : NativeStage)
    (logical : RwLog.Optimized.IndexedJoins.Step width) : Prop where
  restriction : ∀ source, enabled native source.val = logical.allow source
  live : ∀ (source : Fin width) next, next ∈ nextVertices native source.val → next.val < width
  edge : ∀ source target, logical.edges.has source target = true ↔
    ∃ next ∈ nextVertices native source.val, next.val = target.val

/-- The native row semantics agrees with the finite reference join on a
common carrier, including each stage restriction and the final filter. -/
theorem reach_indexed {width : Nat} (finish : List Bool) {native : List NativeStage}
    {logical : List (RwLog.Optimized.IndexedJoins.Step width)}
    (h : List.Forall₂ (StageBridge width) native logical) (source target : Fin width) :
    Reach finish native source.val target.val ↔
      RwLog.Optimized.IndexedJoins.Reach (fun x => bit finish x.val) logical source target := by
  induction h generalizing source with
  | nil =>
    change (source.val = target.val ∧ bit finish target.val = true) ↔
      (source = target ∧ bit finish target.val = true)
    exact ⟨fun ⟨he, ha⟩ => ⟨Fin.ext he, ha⟩, fun ⟨he, ha⟩ => ⟨congrArg Fin.val he, ha⟩⟩
  | @cons stage step native logical hstage _ ih =>
    change (enabled stage source.val = true ∧ ∃ next ∈ nextVertices stage source.val,
      Reach finish native next.val target.val) ↔
      (step.allow source = true ∧ ∃ next, step.edges.has source next = true ∧
        RwLog.Optimized.IndexedJoins.Reach (fun x => bit finish x.val) logical next target)
    rw [hstage.restriction]
    constructor
    · rintro ⟨hr, y, hy, htail⟩
      let middle : Fin width := ⟨y.val, hstage.live source y hy⟩
      exact ⟨hr, middle, (hstage.edge source middle).mpr ⟨y, hy, rfl⟩, (ih middle).mp htail⟩
    · rintro ⟨hr, y, hy, htail⟩
      obtain ⟨middle, hm, he⟩ := (hstage.edge source y).mp hy
      exact ⟨hr, middle, hm, he.symm ▸ (ih y).mpr htail⟩

/-- One computation per separator and one publication per layer. -/
def remainingTicks (path : separator_path.Path) : Nat :=
  (path.stages.val.length + 1 - path.completed.val.length) * (path.finish.val.length + 1) -
    path.building.val.length

theorem remaining_zero_iff (path : separator_path.Path) (h : PathAt path) :
    remainingTicks path = 0 ↔ path.completed.val.length = path.stages.val.length + 1 := by
  unfold remainingTicks
  constructor
  · intro hz
    by_contra hne
    have hcompleted := h.completedLength
    have hbound : 1 ≤ path.stages.val.length + 1 - path.completed.val.length := by omega
    have hsteps := Nat.mul_le_mul_right (path.finish.val.length + 1) hbound
    simp only [Nat.one_mul] at hsteps
    have hbuilding := h.building.length_le
    omega
  · intro he
    simp only [he, Nat.sub_self, Nat.zero_mul, Nat.zero_sub]

/-- A row computation or a publication consumes exactly one remaining
service tick. A terminal observation leaves the cursor unchanged. -/
theorem tick_progress {before after : separator_path.Path} {event : separator_path.Tick}
    (hp : PathAt before) (ht : TickAt before event after) :
    match event with
    | .Complete => remainingTicks before = 0
    | .Row _ _ _ _ _ | .Published _ => remainingTicks after + 1 = remainingTicks before := by
  obtain ⟨ha, hstages, hfinish, _, hevent⟩ := ht
  cases event with
  | Complete => exact (remaining_zero_iff before hp).mpr hevent.2
  | Published suffix =>
    change remainingTicks after + 1 = remainingTicks before
    obtain ⟨_, hnew, hb, hf⟩ := hevent
    have hlen : after.completed.val.length = before.completed.val.length + 1 := by
      simp only [hnew, List.length_append, List.length_singleton]
    have hbound := ha.completedLength
    rw [hstages, hlen] at hbound
    have hcount : before.stages.val.length + 1 - before.completed.val.length =
        (before.stages.val.length + 1 - (before.completed.val.length + 1)) + 1 := by omega
    unfold remainingTicks
    rw [hstages, hfinish, hlen, hb, List.length_nil, Nat.sub_zero, hf, hcount, Nat.add_mul, Nat.one_mul]
    omega
  | Row suffix separator width merged rejected =>
    change remainingTicks after + 1 = remainingTicks before
    obtain ⟨_, _, _, _, _, hc, row, hr⟩ := hevent
    have hb : after.building.val.length = before.building.val.length + 1 := by
      simp only [hr, List.length_append, List.length_singleton]
    have hcount : 1 ≤ before.stages.val.length + 1 - before.completed.val.length := by
      by_contra hn
      have hnext : after.stages.val.length < after.completed.val.length := by
        rw [hstages, hc]
        omega
      have hempty := congrArg List.length (ha.terminal hnext)
      simp only [List.length_nil] at hempty
      omega
    have hsteps := Nat.mul_le_mul_right (before.finish.val.length + 1) hcount
    simp only [Nat.one_mul] at hsteps
    have hpWidth := hp.building.length_le
    unfold remainingTicks
    rw [hstages, hfinish, hc, hb]
    omega

end RwLogVerified.SeparatorPath
