import RwLogVerified.RevisionClosureIndex
import RwLogVerified.RevisionClosureRoots
import RwLogVerified.RevisionClosureBoundary

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec
open RwLog.Optimized (SemiNaive Table)
open RwLog.Optimized.RevisionClosure (Snapshot Edit Fits identify maintain repairNext repairSeeds saturateCounted
  saturateCounted_facts)

namespace RwLogVerified.RevisionClosure

abbrev sourceIndex {source : Snapshot Usize} :=
  RwLog.Optimized.RevisionClosure.Index.ofEdges source.edges

abbrev emptySlice (α : Type) := (Std.Array.empty α).to_slice

structure PreparedAt (vertices : Nat) (state : revision_closure.Prepared) (source : Snapshot Usize) : Prop where
  index : IndexAt vertices state.index source
  queue : QueueAt vertices state.known
  facts : ∀ x, x ∈ state.known.facts.val ↔ SemiNaive.Reach
    (sourceIndex (source := source)).outgoing source.seeds x

def PrepareOutcome (vertices : Nat) (seeds : Slice Usize) (edges : Slice Edge)
    (limits : revision_closure.Limits)
    (out : core.result.Result revision_closure.Prepared revision_closure.Error) : Prop :=
  match out with
  | .Err .InsufficientCapacity => ¬HasCapacity vertices edges limits
  | .Err .InvalidVertex => HasCapacity vertices edges limits ∧ ¬ValidInput vertices seeds edges
  | .Ok state => HasCapacity vertices edges limits ∧ ValidInput vertices seeds edges ∧
      PreparedAt vertices state (encodeSnapshot seeds edges)

private theorem step_full {vertices : Nat} {index : revision_closure.Index} {source : Snapshot Usize}
    (h : IndexAt vertices index source) (x y : Usize) :
    Step index.outgoing.deref (emptySlice (Vec Usize)) (emptySlice Bool) x y ↔
      y ∈ (sourceIndex (source := source)).outgoing x := by
  have hr : rowAt (emptySlice (Vec Usize)) x = [] := by simp [rowAt, emptySlice, Array.to_slice, Std.Array.empty]
  have hm : (emptySlice Bool).val = [] := by simp [emptySlice, Array.to_slice, Std.Array.empty]
  rw [Step, hr]
  simp only [List.not_mem_nil, or_false, Allowed, hm, true_or, and_true]
  exact (h.outgoing_exact x y).trans ((sourceIndex (source := source)).outgoing_exact x y).symm

/-- Preparing a native snapshot validates its capacity and all endpoint indices,
then computes exactly the unary ground facts of that snapshot. -/
theorem prepare_spec (vertices : Usize) (seeds : Slice Usize) (edges : Slice Edge)
    (limits : revision_closure.Limits) :
    revision_closure.prepare vertices seeds edges limits ⦃ out =>
      PrepareOutcome vertices.val seeds edges limits out ⦄ := by
  unfold revision_closure.prepare
  step with make_index_spec vertices seeds edges limits as ⟨raw, hraw⟩
  cases raw with
  | Err error =>
    cases error <;>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, PrepareOutcome, IndexOutcome]
        using hraw
  | Ok index =>
    obtain ⟨hcap, hvalid, hindex⟩ := hraw
    have hspace := hcap.2.1.trans_lt max_slots_lt
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    step with seed_queue_spec vertices seeds hvalid.1 hspace as ⟨roots, hroots, hseed⟩
    step with saturate_indexed_spec vertices.val roots index.outgoing.deref
        (emptySlice (Vec Usize)) (emptySlice Bool) hindex.outgoing (Or.inl rfl) (Or.inl rfl) hroots hspace
      as ⟨known, hknown, hreach⟩
    refine ⟨hcap, hvalid, hindex, hknown, fun x => (hreach x).trans ?_⟩
    exact reach_equiv (fun y => (hseed y).trans List.mem_toFinset.symm) (step_full hindex) x

private theorem bits_differ {p q : Bool} :
    p ≠ q ↔ (p = true ∧ q ≠ true) ∨ (q = true ∧ p ≠ true) := by cases p <;> cases q <;> decide

private theorem seeds_differ {vertices : Nat} {old current : revision_closure.Index} {P Q : Snapshot Usize}
    (hold : IndexAt vertices old P) (hcurrent : IndexAt vertices current Q) (x : Usize) :
    ChangedSeed old.seeds current.seeds x ↔ x ∈ P.seeds ∧ x ∉ Q.seeds ∨ x ∈ Q.seeds ∧ x ∉ P.seeds := by
  rw [ChangedSeed, bits_differ]
  simp only [ne_eq, hold.seed_exact, hcurrent.seed_exact]

private theorem changed_target_exact {vertices : Nat} {old current : revision_closure.Index} {P Q : Snapshot Usize}
    (hold : IndexAt vertices old P) (hcurrent : IndexAt vertices current Q) (x : Usize) :
    ChangedTarget old.edges.val current.outgoing.deref x ↔ ∃ y, (y, x) ∈ P.edges ∧ (y, x) ∉ Q.edges := by
  simp only [ChangedTarget, hcurrent.outgoing_exact, ← hold.edge_exact, List.mem_toFinset]

private theorem roots_exact {vertices : Nat} {old current : revision_closure.Index}
    {P : Snapshot Usize} {edit : Edit Usize} (hold : IndexAt vertices old P)
    (hcurrent : IndexAt vertices current (P.apply edit)) (x : Usize) :
    (ChangedSeed old.seeds current.seeds x ∨
      ChangedTarget old.edges.val current.outgoing.deref x ∨ ChangedTarget current.edges.val old.outgoing.deref x) ↔
      x ∈ RwLog.Optimized.RevisionClosure.changedRoots P edit := by
  rw [RwLog.Optimized.RevisionClosure.changedRoots_eq, seeds_differ hold hcurrent,
    changed_target_exact hold hcurrent, changed_target_exact hcurrent hold]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact ⟨(y, x), Or.inl hy, rfl⟩
    · exact ⟨(y, x), Or.inr hy, rfl⟩
  · rintro ⟨⟨y, _⟩, h, rfl⟩
    exact h.elim (fun h => Or.inl ⟨y, h⟩) (fun h => Or.inr ⟨y, h⟩)

private theorem step_region {vertices : Nat} {old current : revision_closure.Index} {P Q : Snapshot Usize}
    (hold : IndexAt vertices old P) (hcurrent : IndexAt vertices current Q) (x y : Usize) :
    Step old.outgoing.deref current.outgoing.deref (emptySlice Bool) x y ↔
      y ∈ (sourceIndex (source := P)).outgoing x ∪ (sourceIndex (source := Q)).outgoing x := by
  have hempty : (emptySlice Bool).val = [] := rfl
  simp only [Step, Allowed, hempty, true_or, and_true, hold.outgoing_exact, hcurrent.outgoing_exact,
    Finset.mem_union, (sourceIndex (source := P)).outgoing_exact, (sourceIndex (source := Q)).outgoing_exact]

private theorem marked_deref (vec : Vec Bool) (key : Usize) :
    marked vec.deref.val key = marked vec.val key := by rw [deref_values]

private theorem unmarked_iff {bits : List Bool} {key : Usize} (P : Prop)
    (h : marked bits key = true ↔ P) : marked bits key = false ↔ ¬P := by
  cases hh : marked bits key <;> simp_all

private theorem support_exact {vertices : Nat} {current : revision_closure.Index} {Q : Snapshot Usize}
    {old region : revision_closure.Queue} (hic : IndexAt vertices current Q) (ho : QueueAt vertices old)
    (hr : QueueAt vertices region) (x : Usize) :
    (x ∈ region.facts.val ∧ Supported current.seeds current.incoming.deref old.seen.deref region.seen.deref x) ↔
      x ∈ repairSeeds (sourceIndex (source := Q)) (old.facts.val.toFinset \ region.facts.val.toFinset)
        region.facts.val.toFinset := by
  rw [repairSeeds, Finset.mem_union, RwLog.Optimized.RevisionClosure.boundary, Finset.mem_filter]
  simp only [Supported, Retained, marked_deref, ho.lookup, unmarked_iff _ (hr.lookup _), hic.incoming_exact,
    hic.seed_exact, Finset.mem_inter, Finset.Nonempty, Finset.mem_sdiff, List.mem_toFinset,
    (sourceIndex (source := Q)).incoming_exact]
  constructor
  · rintro ⟨hx, hb | hs⟩
    · exact Or.inr ⟨hx, hb⟩
    · exact Or.inl ⟨hs, hx⟩
  · rintro (⟨hs, hx⟩ | ⟨hx, hb⟩)
    · exact ⟨hx, Or.inr hs⟩
    · exact ⟨hx, Or.inl hb⟩

private theorem outgoing_bound {vertices : Nat} {rows : Slice (Vec Usize)} {x y : Usize}
    (h : RowsAt vertices rows) (hm : y ∈ rowAt rows x) : y.val < vertices := by
  by_cases hi : x.val < rows.val.length
  · rw [rowAt_get hi] at hm
    exact h.targets _ (List.getElem_mem hi) y hm
  · simp [rowAt, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hm

private theorem step_rebuild {vertices : Nat} {current : revision_closure.Index} {Q : Snapshot Usize}
    {region : revision_closure.Queue} (h : IndexAt vertices current Q) (hr : QueueAt vertices region)
    (x y : Usize) :
    Step current.outgoing.deref (emptySlice (Vec Usize)) region.seen.deref x y ↔
      y ∈ repairNext (sourceIndex (source := Q)) region.facts.val.toFinset x := by
  have hempty : rowAt (emptySlice (Vec Usize)) x = [] := by simp [rowAt, emptySlice, Array.to_slice, Std.Array.empty]
  simp only [Step, hempty, List.not_mem_nil, or_false, Allowed, marked_deref, hr.lookup, repairNext,
    Finset.mem_inter, List.mem_toFinset]
  have hs := (sourceIndex (source := Q)).outgoing_exact x y
  rw [hs, ← h.outgoing_exact]
  constructor
  · rintro ⟨hrow, he | hm⟩
    · have hl : region.seen.val.length = 0 := by
        simpa only [deref_values, List.length_nil] using (congrArg List.length he)
      have hb := hr.size
      have hv := outgoing_bound h.outgoing hrow
      omega
    · exact ⟨hrow, hm⟩
  · rintro ⟨hrow, hm⟩
    exact ⟨hrow, Or.inr hm⟩

private theorem repair_closed {Q : Snapshot Usize} (retained region : Finset Usize) :
    Table.Closed (SemiNaive.unary (repairNext (sourceIndex (source := Q)) region))
      (repairSeeds (sourceIndex (source := Q)) retained region) region := by
  refine ⟨Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _), ?_⟩
  intro x hx
  obtain ⟨source, _, hsource⟩ := Finset.mem_biUnion.1 hx
  exact (Finset.mem_inter.1 hsource).2

structure ReportAt (previous current : revision_closure.Index) (native : revision_closure.Report)
    (reference : RwLog.Optimized.RevisionClosure.Report Usize) : Prop where
  affected : native.affected.val.toFinset = reference.affected
  retained : native.retained.val.toFinset = reference.retained
  rebuilt : native.rebuilt.val.toFinset = reference.rebuilt
  compare_seeds : native.work.compare_seed_slots.val = current.seeds.val.length
  compare_previous_edges : native.work.compare_old_edges.val = previous.edges.val.length
  compare_current_edges : native.work.compare_current_edges.val = current.edges.val.length
  identify_previous : native.work.identify_old_rows.val = reference.work.identifyOldRows
  identify_current : native.work.identify_current_rows.val = reference.work.identifyCurrentRows
  boundary : native.work.repair_incoming_rows.val = reference.work.repairIncomingRows
  repair : native.work.repair_outgoing_rows.val = reference.work.repairOutgoingRows

def RepairOutcome (vertices : Nat) (previous : revision_closure.Prepared) (seeds : Slice Usize)
    (edges : Slice Edge) (limits : revision_closure.Limits) (carrier : Finset Usize)
    (P : Snapshot Usize) (edit : Edit Usize)
    (out : core.result.Result revision_closure.Update revision_closure.Error) : Prop :=
  match out with
  | .Err .InsufficientCapacity => ¬HasCapacity vertices edges limits
  | .Err .InvalidVertex => HasCapacity vertices edges limits ∧ ¬ValidInput vertices seeds edges
  | .Ok update => HasCapacity vertices edges limits ∧ ValidInput vertices seeds edges ∧
      PreparedAt vertices update.state (P.apply edit) ∧
      ReportAt previous.index update.state.index update.report
        (maintain carrier P edit sourceIndex sourceIndex previous.known.facts.val.toFinset)

/-- Repairs a prepared native revision on the same carrier, preserving exact
unaffected facts, rederiving the affected region, and reporting the separated
row counts of the finite unary maintenance algorithm. -/
theorem repair_spec (vertices : Nat) (previous : revision_closure.Prepared) (seeds : Slice Usize)
    (edges : Slice Edge) (limits : revision_closure.Limits) (carrier : Finset Usize)
    (P : Snapshot Usize) (edit : Edit Usize)
    (ready : PreparedAt vertices previous P)
    (hsource : encodeSnapshot seeds edges = P.apply edit)
    (hold : Fits carrier P) (hcurrent : Fits carrier (P.apply edit)) :
    revision_closure.repair previous seeds edges limits ⦃ out =>
      RepairOutcome vertices previous seeds edges limits carrier P edit out ⦄ := by
  unfold revision_closure.repair
  step with make_index_spec previous.index.seeds.len seeds edges limits as ⟨raw, hraw⟩
  change IndexOutcome previous.index.seeds.val.length seeds edges limits raw at hraw
  rw [ready.index.seed_size] at hraw
  cases raw with
  | Err error =>
    cases error <;>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, RepairOutcome, IndexOutcome]
        using hraw
  | Ok current =>
    obtain ⟨hcap, hvalid, hindex⟩ := hraw
    rw [hsource] at hindex
    have hspace := hcap.2.1.trans_lt max_slots_lt
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    step with changed_roots_spec vertices previous.index current ready.index.seed_size hindex.seed_size
        (by simpa only [deref_values] using ready.index.outgoing.size)
        (by simpa only [deref_values] using hindex.outgoing.size) ready.index.edge_bound hindex.edge_bound hspace
      as ⟨roots, hroots, hroot_mem⟩
    step with saturate_indexed_spec vertices roots previous.index.outgoing.deref current.outgoing.deref
        (emptySlice Bool) ready.index.outgoing (Or.inr hindex.outgoing) (Or.inl rfl) hroots hspace
      as ⟨region, hregion, hr_reach⟩
    let oldIndex := sourceIndex (source := P)
    let newIndex := sourceIndex (source := P.apply edit)
    let reference := maintain carrier P edit oldIndex newIndex previous.known.facts.val.toFinset
    have hrSet : region.facts.val.toFinset = reference.affected := by
      ext x
      rw [List.mem_toFinset, hr_reach]
      exact (reach_equiv (fun x => (hroot_mem x).trans (roots_exact ready.index hindex x)) (step_region ready.index hindex)
        x).trans (RwLog.Optimized.RevisionClosure.identify_exact hold hcurrent oldIndex newIndex x).symm
    step with repair_seeds_spec vertices current previous.known.seen.deref region hindex.seed_size
        hindex.incoming (by simpa only [deref_values] using ready.queue.size) hregion hspace
      as ⟨repairSeedsNative, hrs, hrs_mem⟩
    have hsSet (x : Usize) : x ∈ repairSeedsNative.facts.val ↔
        x ∈ repairSeeds newIndex reference.retained reference.affected := by
      rw [hrs_mem]
      have h := support_exact hindex ready.queue hregion x
      rw [hrSet] at h
      exact h
    have hmask : region.seen.deref.val.length = vertices := by simpa only [deref_values] using hregion.size
    have hstep (x y : Usize) : Step current.outgoing.deref (emptySlice (Vec Usize)) region.seen.deref x y ↔
        y ∈ repairNext newIndex reference.affected x := by
      have h := step_rebuild hindex hregion x y
      rwa [hrSet] at h
    step with saturate_table_spec vertices repairSeedsNative current.outgoing.deref (emptySlice (Vec Usize))
        region.seen.deref hindex.outgoing (Or.inl rfl) (Or.inr hmask) hrs hspace
        (repairNext newIndex reference.affected) (repairSeeds newIndex reference.retained reference.affected)
        reference.affected hsSet hstep (repair_closed reference.retained reference.affected)
      as ⟨rebuilt, hrebuilt, hb_set⟩
    have hrebuiltSet : rebuilt.facts.val.toFinset = reference.rebuilt := by
      rw [hb_set]
      exact (saturateCounted_facts _ _ _).symm
    step with queue_new_spec current.seeds.len as ⟨known, hknownRaw, hknownNil⟩
    have hknown : QueueAt vertices known := by simpa only [Vec.len_val, hindex.seed_size] using hknownRaw
    step with retain_spec vertices previous.known.facts.deref region.seen.deref known hknown hmask
        (by simpa only [deref_values] using ready.queue.within) hspace
       as ⟨retained, prior, hprior, hadded, hretained⟩
    have hretainedSet : retained.val.toFinset = reference.retained := by
      change retained.val.toFinset = previous.known.facts.val.toFinset \ reference.affected
      rw [← hrSet]
      ext x
      simp only [hretained, List.mem_toFinset, retainedList, deref_values, List.mem_filter, Bool.not_eq_true',
        unmarked_iff _ (hregion.lookup _), Finset.mem_sdiff]
    step with append_known_spec vertices prior rebuilt.facts.deref hprior
        (by simpa only [deref_values] using hrebuilt.within) hspace
      as ⟨latest, hlatest, hpublished⟩
    have hpublishedSet : latest.facts.val.toFinset = reference.known := by
      ext x
      change x ∈ latest.facts.val.toFinset ↔ x ∈ reference.retained ∪ reference.rebuilt
      rw [← hretainedSet, ← hrebuiltSet]
      simp only [List.mem_toFinset, Finset.mem_union, hpublished.exact_mem, hadded.exact_mem, hknownNil,
        List.not_mem_nil, false_or, deref_values]
    have hreach (x : Usize) : x ∈ latest.facts.val ↔ SemiNaive.Reach newIndex.outgoing (P.apply edit).seeds x := by
      rw [← List.mem_toFinset, hpublishedSet]
      exact RwLog.Optimized.RevisionClosure.maintain_reach oldIndex newIndex hold hcurrent
        (fun x => List.mem_toFinset.trans (ready.facts x)) x
    have hwork := RwLog.Optimized.RevisionClosure.maintain_work oldIndex newIndex hold hcurrent
      previous.known.facts.val.toFinset
    have hr_card : region.facts.val.length = reference.affected.card := by
      rw [← hrSet, List.toFinset_card_of_nodup hregion.unique]
    have hb_card : rebuilt.facts.val.length = reference.rebuilt.card := by
      rw [← hrebuiltSet, List.toFinset_card_of_nodup hrebuilt.unique]
    refine ⟨hcap, hvalid, ⟨hindex, hlatest, hreach⟩, ?_⟩
    refine ⟨hrSet, hretainedSet, hrebuiltSet, Vec.len_val _, Vec.len_val _, Vec.len_val _, ?_, ?_, ?_, ?_⟩
    · exact (Vec.len_val region.facts).trans (hr_card.trans hwork.1.symm)
    · exact (Vec.len_val region.facts).trans (hr_card.trans hwork.2.1.symm)
    · exact (Vec.len_val region.facts).trans (hr_card.trans hwork.2.2.1.symm)
    · exact (Vec.len_val rebuilt.facts).trans (hb_card.trans hwork.2.2.2.1.symm)


theorem prepared_known_eq_saturate {vertices : Nat} {state : revision_closure.Prepared} {P : Snapshot Usize}
    {carrier : Finset Usize} (h : PreparedAt vertices state P) (hfit : Fits carrier P) :
    state.known.facts.val.toFinset =
      (Table.saturate (SemiNaive.unary (sourceIndex (source := P)).outgoing) P.seeds carrier).known := by
  have hclosed : Table.Closed (SemiNaive.unary (sourceIndex (source := P)).outgoing) P.seeds carrier := by
    refine ⟨hfit.seeds, ?_⟩
    intro x hx
    obtain ⟨y, _, he⟩ := Finset.mem_biUnion.1 hx
    exact (hfit.edges (y, x) (((sourceIndex (source := P)).outgoing_exact y x).1 he)).2
  ext x
  exact List.mem_toFinset.trans ((h.facts x).trans (SemiNaive.unary_saturate_iff_reach hclosed x).symm)

theorem prepared_known_spec {vertices : Nat} {state : revision_closure.Prepared} {P : Snapshot Usize}
    {carrier : Finset Usize} (h : PreparedAt vertices state P) (hfit : Fits carrier P) :
    revision_closure.Prepared.impl.known state ⦃ answer => answer.val.toFinset =
      (Table.saturate (SemiNaive.unary (sourceIndex (source := P)).outgoing) P.seeds carrier).known ⦄ := by
  unfold revision_closure.Prepared.impl.known
  rw [WP.spec_ok, deref_values]
  exact prepared_known_eq_saturate h hfit


/-- The facts published by a successful native repair equal a fresh finite
saturation on the current snapshot. -/
theorem repair_recomputes (vertices : Nat) (previous : revision_closure.Prepared) (seeds : Slice Usize)
    (edges : Slice Edge) (limits : revision_closure.Limits) (carrier : Finset Usize)
    (P : Snapshot Usize) (edit : Edit Usize) (ready : PreparedAt vertices previous P)
    (hsource : encodeSnapshot seeds edges = P.apply edit)
    (hold : Fits carrier P) (hcurrent : Fits carrier (P.apply edit)) :
    revision_closure.repair previous seeds edges limits ⦃ out =>
      match out with
      | .Err _ => True
      | .Ok update => update.state.known.facts.val.toFinset =
        (Table.saturate (SemiNaive.unary (sourceIndex (source := P.apply edit)).outgoing)
          (P.apply edit).seeds carrier).known ⦄ := by
  step with repair_spec vertices previous seeds edges limits carrier P edit ready hsource hold hcurrent
    as ⟨out, hout⟩
  cases out with
  | Err _ => trivial
  | Ok _ => exact prepared_known_eq_saturate hout.2.2.1 hcurrent

end RwLogVerified.RevisionClosure
