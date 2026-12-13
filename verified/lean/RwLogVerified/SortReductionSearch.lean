import RwLogVerified.SortDiscovery

/-! Soundness of the bounded search over checked sort-state assignments. -/
namespace RwLogVerified.SortReductionSearch

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node slice_get_list)
open SourceCertificate (returnedBind)
open alloc.vec (Vec)
open sort_reduction (Anchor Projection RowSortReduction ReductionStep)
open SortReduction (FitsBelow AnchorAt AnchorsAt CacheAt)
open SortDiscovery (PendingColumnsAt)

private def Excluded (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (anchors : List Anchor) (candidates : List Usize) (depth : Nat) (state : Usize) : Prop :=
  ∀ {spell M stateAt span σ anchor}, TableScan.SortStatesAt scope spell M stateAt →
    TableScan.DisequalityAt scope spell M →
    DirectReference.RowSpanAt nodes.deref spell guards.val row span → (∀ guard ∈ span.c, guard.bind σ ∈ M) →
    anchors[depth]? = some anchor → FitsBelow anchors candidates depth stateAt σ →
    stateAt state (σ anchor.slot.val) → False

private def SearchAt (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (anchors : List Anchor) (candidates : List Usize) (depth : Nat) : Prop :=
  ∀ {i : Nat} {limit state : Usize}, i ≤ depth → candidates[i]? = some limit → state.val < limit.val →
    Excluded scope nodes guards row anchors candidates i state

private def Earlier (before after : List Usize) (depth : Nat) : Prop :=
  ∀ i < depth, after[i]? = before[i]?

private theorem fits_earlier {before after depth anchors stateAt σ}
    (same : Earlier before after depth) (fit : FitsBelow anchors after depth stateAt σ) :
    FitsBelow anchors before depth stateAt σ := by
  intro i anchor state inside anchorAt known
  exact fit inside anchorAt ((same i inside).trans known)

private theorem fits_extend {anchors candidates depth anchor state stateAt σ}
    (fit : FitsBelow anchors candidates depth stateAt σ)
    (anchorAt : anchors[depth]? = some anchor) (candidateAt : candidates[depth]? = some state)
    (stateAtSlot : stateAt state (σ anchor.slot.val)) : FitsBelow anchors candidates (depth + 1) stateAt σ := by
  intro i selected value inside anchorFound candidateFound
  by_cases before : i < depth
  · exact fit before anchorFound candidateFound
  · have equal : i = depth := by omega
    subst i
    obtain rfl := Option.some.inj (anchorAt.symm.trans anchorFound)
    obtain rfl := Option.some.inj (candidateAt.symm.trans candidateFound)
    exact stateAtSlot

private theorem excluded_earlier {scope nodes guards row anchors before after depth state}
    (same : Earlier before after depth)
    (excluded : Excluded scope nodes guards row anchors before depth state) :
    Excluded scope nodes guards row anchors after depth state := by
  intro spell M stateAt span σ anchor model disequality typed valid anchorAt fit semantic
  exact excluded model disequality typed valid anchorAt (fits_earlier same fit) semantic

private theorem excluded_current {scope nodes guards row anchors candidates depth state}
    (selected : candidates[depth]? = some state)
    (refute : ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
      TableScan.DisequalityAt scope spell M →
      DirectReference.RowSpanAt nodes.deref spell guards.val row span → (∀ guard ∈ span.c, guard.bind σ ∈ M) →
      FitsBelow anchors candidates (depth + 1) stateAt σ → False) :
    Excluded scope nodes guards row anchors candidates depth state := by
  intro spell M stateAt span σ anchor model disequality typed valid anchorAt fit semantic
  exact refute model disequality typed valid (fits_extend fit anchorAt selected semantic)

private theorem excluded_parent {scope nodes guards row anchors candidates depth state limit}
    (search : SearchAt scope nodes guards row anchors candidates (depth + 1))
    (selected : candidates[depth]? = some state)
    (child : candidates[depth + 1]? = some limit) {anchor : Anchor}
    (childAnchor : anchors[depth + 1]? = some anchor) (checked : AnchorAt scope nodes guards row anchor)
    (complete : scope.automaton.width.val ≤ limit.val) :
    Excluded scope nodes guards row anchors candidates depth state := by
  intro spell M stateAt span σ current model disequality typed valid anchorAt before semantic
  obtain ⟨_, column⟩ := checked.column
  obtain ⟨next, inside, actual⟩ := model.total column (σ anchor.slot.val)
  exact search (Nat.le_refl _) child (inside.trans_le complete) model disequality typed valid childAnchor
    (fits_extend before anchorAt selected semantic) actual

private theorem exhausted {scope nodes guards row anchors candidates limit anchor}
    (search : SearchAt scope nodes guards row anchors candidates 0)
    (selected : candidates[0]? = some limit) (anchorAt : anchors[0]? = some anchor)
    (checked : AnchorAt scope nodes guards row anchor) (complete : scope.automaton.width.val ≤ limit.val)
    {spell M rel} (automaton : TableScan.SortReductionAt scope spell M)
    (disequality : TableScan.DisequalityAt scope spell M)
    (typed : ScopedSpans.RowAt spell M nodes guards row rel) : rel = ∅ := by
  obtain ⟨_, model⟩ := automaton
  obtain ⟨_, rowAt, rfl⟩ := typed
  obtain ⟨_, column⟩ := checked.column
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨σ, _, _, valid⟩
  obtain ⟨state, inside, actual⟩ := model.total column (σ anchor.slot.val)
  exact search (Nat.le_refl _) selected (inside.trans_le complete) model disequality rowAt valid anchorAt
    (fun earlier => (Nat.not_lt_zero _ earlier).elim) actual

private theorem search_open {scope nodes guards row anchors before after depth}
    (search : ∀ {i : Nat} {limit state : Usize}, i < depth → before[i]? = some limit → state.val < limit.val →
      Excluded scope nodes guards row anchors before i state)
    (same : Earlier before after depth)
    (inserted : after[depth]? = some 0#usize) : SearchAt scope nodes guards row anchors after depth := by
  intro i limit state inside found lower
  by_cases earlier : i < depth
  · exact excluded_earlier (fun j hj => same j (hj.trans earlier))
      (search earlier ((same i earlier).symm.trans found) lower)
  · have equal : i = depth := by omega
    subst i
    obtain rfl := Option.some.inj (inserted.symm.trans found)
    exact (Nat.not_lt_zero _ lower).elim

private theorem search_advance {scope nodes guards row anchors before after depth oldState newState}
    (search : SearchAt scope nodes guards row anchors before depth)
    (same : Earlier before after depth) (old : before[depth]? = some oldState)
    (new : after[depth]? = some newState) (advanced : newState.val = oldState.val + 1)
    (exclude : Excluded scope nodes guards row anchors before depth oldState) :
    SearchAt scope nodes guards row anchors after depth := by
  intro i limit state inside found lower
  by_cases earlier : i < depth
  · exact excluded_earlier (fun j hj => same j (hj.trans earlier))
      (search inside ((same i earlier).symm.trans found) lower)
  · have equal : i = depth := by omega
    subst i
    obtain rfl := Option.some.inj (new.symm.trans found)
    apply excluded_earlier same
    by_cases previous : state.val < oldState.val
    · exact search inside old previous
    · obtain rfl : state = oldState := UScalar.eq_of_val_eq (by omega)
      exact exclude

private def Projected (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (work : RowSortReduction) (index : Usize) (projection : Projection)
    (column probe : Usize) : Prop :=
  row.first_guard.val ≤ index.val ∧ index.val < row.end_guard.val ∧
  (∃ handle, guards.val[index.val]? = some handle ∧
    work.project scope.automaton nodes.deref handle = .ok (some (projection, column))) ∧
  (∀ {candidate : Usize}, candidate.val < probe.val →
    projection.rejects scope.automaton column candidate = .ok true)

structure Invariant (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (work : RowSortReduction) : Prop where
  aligned : work.row = row
  anchors : AnchorsAt scope nodes guards row work.anchors.val
  sound : match work.phase with
    | .Anchors => row.first_guard.val ≤ work.anchor.val ∧ PendingColumnsAt scope work.pending
    | .Discover => PendingColumnsAt scope work.pending
    | .Start depth => SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val
    | .Nodes depth => SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val ∧
        CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states
    | .Guards depth index => SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val ∧
        CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states ∧
        row.first_guard.val ≤ index.val
    | .Project depth index projection column probe =>
        SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val ∧
        CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states ∧
        Projected scope nodes guards row work index projection column probe

private def Outcome (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) : ReductionStep × RowSortReduction → Prop
  | (.Pending, after) => Invariant scope nodes guards row after
  | (.Refuted, _) => ∀ {spell M rel}, TableScan.SortReductionAt scope spell M → TableScan.DisequalityAt scope spell M →
      ScopedSpans.RowAt spell M nodes guards row rel → rel = ∅
  | (.Possible, _) => True

private theorem possible {scope nodes guards row work ran}
    (returned : Result.ok (.Possible, work) = .ok ran) : Outcome scope nodes guards row ran := by
  obtain rfl := (Result.ok_injective returned).symm
  trivial

private theorem pending {scope nodes guards row work ran}
    (returned : Result.ok (.Pending, work) = .ok ran)
    (invariant : Invariant scope nodes guards row work) : Outcome scope nodes guards row ran := by
  obtain rfl := (Result.ok_injective returned).symm
  exact invariant

private structure CandidateWrite (work after : RowSortReduction) (depth value : Usize) : Prop where
  updated : after = { work with candidates := after.candidates, phase := .Start depth }
  stored : after.candidates.val[depth.val]? = some value
  prefix_eq : ∀ i, i < depth.val → after.candidates.val[i]? = work.candidates.val[i]?

private theorem candidate_append {work : RowSortReduction} {cells : Vec Usize} {depth value : Usize}
    (atEnd : depth.val = work.candidates.val.length)
    (pushed : work.candidates.push value = .ok cells) :
    CandidateWrite work { work with candidates := cells, phase := .Start depth } depth value := by
  have contents : cells.val = work.candidates.val ++ [value] := by
    unfold Vec.push at pushed
    dsimp only at pushed
    split at pushed
    · obtain rfl := (Result.ok_injective pushed).symm
      rw [Vec.from_val, List.concat_eq_append]
    · simp at pushed
  refine ⟨rfl, ?_, ?_⟩
  · change cells.val[depth.val]? = some value
    rw [contents, atEnd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · intro i earlier
    change cells.val[i]? = work.candidates.val[i]?
    rw [contents, List.getElem?_append_left (atEnd ▸ earlier)]

private theorem candidate_replace {work : RowSortReduction} {depth value old : Usize}
    {write : Usize → Vec Usize} (fits : depth.val < work.candidates.val.length)
    (accessed : Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) work.candidates depth =
      .ok (old, write)) :
    CandidateWrite work { work with candidates := write value, phase := .Start depth } depth value := by
  have spec := Vec.index_mut_usize_spec work.candidates depth fits
  rw [Vec.index_mut_slice_index] at accessed
  rw [accessed, WP.spec_ok] at spec
  obtain ⟨_, rfl⟩ := spec
  refine ⟨rfl, ?_, ?_⟩
  · change (work.candidates.set depth value).val[depth.val]? = some value
    rw [Vec.set_val_eq, List.getElem?_set_self fits]
  · intro i earlier
    change (work.candidates.set depth value).val[i]? = work.candidates.val[i]?
    rw [Vec.set_val_eq, List.getElem?_set_ne (Nat.ne_of_gt earlier)]

private theorem open_exact {work after : RowSortReduction} {depth : Usize} {status : ReductionStep}
    (ran : work.«open» depth = .ok (status, after)) :
    (status = .Possible ∧ after = work) ∨
      (status = .Pending ∧ CandidateWrite work after depth 0#usize) := by
  simp only [RowSortReduction.«open»] at ran
  split at ran
  · rename_i atEnd
    obtain ⟨cells, pushed, done⟩ := returnedBind ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
    exact .inr ⟨rfl, candidate_append (by scalar_tac) pushed⟩
  · split at ran
    · rename_i fits
      obtain ⟨⟨old, write⟩, accessed, done⟩ := returnedBind ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
      exact .inr ⟨rfl, candidate_replace (by scalar_tac) accessed⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
      exact .inl ⟨rfl, rfl⟩

private theorem advance_exact {work after : RowSortReduction} {depth : Usize} {status : ReductionStep}
    (ran : work.advance depth = .ok (status, after)) :
    (status = .Possible ∧ after = work) ∨
      (status = .Pending ∧ ∃ old next, work.candidates.val[depth.val]? = some old ∧
        next.val = old.val + 1 ∧ CandidateWrite work after depth next) := by
  simp only [RowSortReduction.advance, TableScan.read_vec, lift, bind_ok] at ran
  cases stored : work.candidates.val[depth.val]? with
  | none =>
    simp only [stored] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
    exact .inl ⟨rfl, rfl⟩
  | some old =>
    simp only [stored] at ran
    cases added : Usize.checked_add old 1#usize with
    | none =>
      simp only [added] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
      exact .inl ⟨rfl, rfl⟩
    | some next =>
      simp only [added] at ran
      obtain ⟨⟨_, _⟩, accessed, done⟩ := returnedBind ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
      have increment := Usize.checked_add_bv_spec old 1#usize
      rw [added] at increment
      refine .inr ⟨rfl, old, next, rfl, increment.2.1, ?_⟩
      exact candidate_replace (List.getElem?_eq_some_iff.mp stored).1 accessed

theorem initial {scope nodes guards row work first last}
    (ran : RowSortReduction.new row first last = .ok (some work)) : Invariant scope nodes guards row work := by
  simp only [RowSortReduction.new, lift, bind_ok] at ran
  cases subAt : row.end_guard.checked_sub row.first_guard with
  | none => simp [subAt] at ran
  | some count =>
    simp only [subAt] at ran
    split at ran
    · simp at ran
    · split at ran
      · simp at ran
      · obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        exact ⟨rfl, by intro _ _ stored; simp [Vec.new] at stored, Nat.le_refl _, SortDiscovery.pending_empty rfl⟩

private theorem opened {scope nodes guards row status after} {work : RowSortReduction} {depth : Usize}
    (aligned : work.row = row) (anchors : AnchorsAt scope nodes guards row work.anchors.val)
    (search : ∀ {i : Nat} {limit state : Usize}, i < depth.val → work.candidates.val[i]? = some limit →
      state.val < limit.val → Excluded scope nodes guards row work.anchors.val work.candidates.val i state)
    (ran : work.open depth = .ok (status, after)) : Outcome scope nodes guards row (status, after) := by
  rcases open_exact ran with ⟨rfl, rfl⟩ | ⟨rfl, write⟩
  · trivial
  · refine ⟨?_, ?_, ?_⟩
    · rw [write.updated]; exact aligned
    · rw [write.updated]; exact anchors
    · have checked : SearchAt scope nodes guards row work.anchors.val after.candidates.val depth.val :=
        search_open search write.prefix_eq write.stored
      rw [write.updated]
      intro i limit state inside saved lower
      exact checked inside saved lower

private theorem advanced {scope nodes guards row status after} {work : RowSortReduction} {depth : Usize}
    (aligned : work.row = row) (anchors : AnchorsAt scope nodes guards row work.anchors.val)
    (search : SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val)
    (exclude : ∀ {state}, work.candidates.val[depth.val]? = some state →
      Excluded scope nodes guards row work.anchors.val work.candidates.val depth.val state)
    (ran : work.advance depth = .ok (status, after)) : Outcome scope nodes guards row (status, after) := by
  rcases advance_exact ran with ⟨rfl, rfl⟩ | ⟨rfl, old, next, read, incremented, write⟩
  · trivial
  · refine ⟨?_, ?_, ?_⟩
    · rw [write.updated]; exact aligned
    · rw [write.updated]; exact anchors
    · have checked : SearchAt scope nodes guards row work.anchors.val after.candidates.val depth.val :=
        search_advance search write.prefix_eq read write.stored incremented (exclude read)
      rw [write.updated]
      intro i limit state inside saved lower
      exact checked inside saved lower

private theorem anchors_empty {anchors : Vec Anchor} (ran : anchors.is_empty = .ok true) :
    anchors.val = [] := by
  simpa [Vec.is_empty] using ran

private theorem reject_current {scope nodes guards row status after} {work : RowSortReduction} {depth : Usize}
    (aligned : work.row = row) (anchors : AnchorsAt scope nodes guards row work.anchors.val)
    (search : SearchAt scope nodes guards row work.anchors.val work.candidates.val depth.val)
    (refute : ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
      TableScan.DisequalityAt scope spell M →
      DirectReference.RowSpanAt nodes.deref spell guards.val row span → (∀ guard ∈ span.c, guard.bind σ ∈ M) →
      FitsBelow work.anchors.val work.candidates.val (depth.val + 1) stateAt σ → False)
    (ran : work.reject depth = .ok (status, after)) : Outcome scope nodes guards row (status, after) := by
  unfold RowSortReduction.reject at ran
  obtain ⟨empty, tested, ran⟩ := returnedBind ran
  cases empty with
  | false => exact advanced aligned anchors search (fun found => excluded_current found refute) ran
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
    intro spell M rel automaton disequality typed
    obtain ⟨_, model⟩ := automaton
    obtain ⟨_, rowAt, rfl⟩ := typed
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨σ, _, _, held⟩
    exact refute model disequality rowAt held (by simp [FitsBelow, anchors_empty tested])

private theorem successor {i next : Usize} (ran : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have spec := UScalar.add_equiv i 1#usize
  rw [ran] at spec
  exact spec.2.1

private theorem rephase_project (work : RowSortReduction) (phase : sort_reduction.Phase)
    (automaton : ground.Automaton) (nodes : Slice Node) (handle : Usize) :
    ({ work with phase } : RowSortReduction).project automaton nodes handle =
      work.project automaton nodes handle := rfl

private theorem reject_through {projection : Projection} {automaton : ground.Automaton}
    {column probe next : Usize}
    (prior : ∀ {candidate : Usize}, candidate.val < probe.val →
      projection.rejects automaton column candidate = .ok true)
    (refuted : projection.rejects automaton column probe = .ok true)
    (increased : (probe + 1#usize : Result Usize) = .ok next) :
    ∀ {candidate : Usize}, candidate.val < next.val → projection.rejects automaton column candidate = .ok true := by
  intro candidate inside
  by_cases earlier : candidate.val < probe.val
  · exact prior earlier
  · have advanced := successor increased
    obtain rfl : candidate = probe := UScalar.eq_of_val_eq (by omega)
    exact refuted

private theorem predecessor {i prior : Usize} (ran : (i - 1#usize : Result Usize) = .ok prior) : i.val = prior.val + 1 := by
  have spec := UScalar.sub_equiv i 1#usize
  rw [ran] at spec
  exact spec.2.1

private theorem begin_search {scope nodes guards row status after} {work : RowSortReduction}
    (aligned : work.row = row) (anchors : AnchorsAt scope nodes guards row work.anchors.val)
    (ran : work.begin_search = .ok (status, after)) : Outcome scope nodes guards row (status, after) := by
  unfold RowSortReduction.begin_search at ran
  obtain ⟨empty, tested, ran⟩ := returnedBind ran
  cases empty with
  | true =>
    refine pending ran ⟨aligned, anchors, ?_, ?_⟩
    · simp [SearchAt, Excluded, anchors_empty tested]
    · intro _ _ _ stored
      simp [Vec.new] at stored
  | false => exact opened aligned anchors (fun earlier => (Nat.not_lt_zero _ earlier).elim) ran

private theorem advance_anchor {scope nodes guards row status after} {work : RowSortReduction}
    (aligned : work.row = row) (checked : AnchorsAt scope nodes guards row work.anchors.val)
    (lower : row.first_guard.val ≤ work.anchor.val) (todo : PendingColumnsAt scope work.pending)
    (ran : (do
      let i ← work.anchor + 1#usize
      ok (ReductionStep.Pending, { work with anchor := i, phase := .Anchors })) = .ok (status, after)) :
    Outcome scope nodes guards row (status, after) := by
  obtain ⟨i, increased, ended⟩ := returnedBind ran
  exact pending ended ⟨aligned, checked,
    by simpa only [successor increased] using Nat.le_trans lower (Nat.le_succ _), todo⟩

private theorem step_checked {scope nodes guards row work status after}
    (prior : Invariant scope nodes guards row work)
    (ran : RowSortReduction.step work scope nodes.deref guards.deref = .ok (status, after)) :
    Outcome scope nodes guards row (status, after) := by
  obtain ⟨aligned, anchors, invariant⟩ := prior
  simp only [RowSortReduction.step, lift, slice_get_list, bind_ok] at ran
  cases phaseAt : work.phase with
  | Anchors =>
    simp only [phaseAt] at ran invariant
    obtain ⟨lower, todo⟩ := invariant
    split at ran
    · split at ran
      · exact begin_search aligned anchors ran
      · split at ran
        · exact begin_search aligned anchors ran
        · exact pending ran ⟨aligned, anchors, todo⟩
    · rename_i beforeEnd
      cases guardAt : guards.deref.val[work.anchor.val]? with
      | none => exact possible (by simpa only [guardAt] using ran)
      | some handle =>
        simp only [guardAt] at ran
        obtain ⟨found, classified, ran⟩ := returnedBind ran
        cases found with
        | none =>
          obtain ⟨needed, read, ran⟩ := returnedBind ran
          cases needed with
          | none =>
            simp only [bind_ok] at ran
            with_unfolding_all exact advance_anchor aligned anchors lower todo ran
          | some root =>
            obtain ⟨term, column⟩ := root
            change (do
              let nextPending ← rwlog_graph.lowering.stack_push work.pending (term, column)
              let next ← work.anchor + 1#usize
              ok (ReductionStep.Pending, { work with anchor := next, pending := nextPending, phase := .Anchors })) =
                .ok (status, after) at ran
            obtain ⟨pushed, write, ran⟩ := returnedBind ran
            have validColumn := SortReduction.sort_requirement_column read
            exact advance_anchor (work := { work with pending := pushed }) aligned anchors lower
              (SortDiscovery.pending_push todo validColumn write) ran
        | some anchor =>
          have upper : work.anchor.val < row.end_guard.val := by
            rw [← aligned]
            scalar_tac
          have stored : guards.val[work.anchor.val]? = some handle := by
            simpa only [Runtime.Term.deref_list] using guardAt
          have checked := SortReduction.anchor_at lower upper stored classified
          obtain ⟨⟨ready, registered⟩, written, ran⟩ := returnedBind ran
          obtain ⟨known, ranks, values, exactState⟩ := SortReduction.register_preserves anchors checked written
          subst registered
          cases ready with
          | false => exact pending ran ⟨aligned, known, by simpa only [phaseAt] using And.intro lower todo⟩
          | true =>
            simp only [phaseAt] at ran
            exact advance_anchor (work := { work with ranks, anchors := values }) aligned known lower todo ran
  | Discover =>
    simp only [phaseAt] at ran invariant
    rcases SortDiscovery.discover_exact aligned anchors invariant phaseAt ran with
      ⟨done, phase, sameRow, checked, todo⟩ | ⟨forwarded, sameRow, checked, resumed⟩
    · subst status
      exact ⟨sameRow, checked, by rw [phase]; exact todo⟩
    · exact begin_search (work := forwarded) sameRow checked resumed
  | Start depth =>
    simp only [phaseAt] at ran invariant
    cases selected : work.candidates.val[depth.val]? with
    | none => exact possible (by simpa only [Runtime.Term.deref_list, selected] using ran)
    | some state =>
      cases anchorAt : work.anchors.val[depth.val]? with
      | none => exact possible (by simpa only [Runtime.Term.deref_list, selected, anchorAt] using ran)
      | some anchor =>
        simp only [Runtime.Term.deref_list, selected, anchorAt] at ran
        have checked := anchors anchorAt
        split at ran
        · rename_i completed
          have width : scope.automaton.width.val ≤ state.val := by scalar_tac
          split at ran
          · rename_i zero
            subst depth
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
            intro spell M rel model disequality typed
            exact exhausted invariant selected anchorAt checked width model disequality typed
          · obtain ⟨parent, decreased, continued⟩ := returnedBind ran
            have depthAt := predecessor decreased
            refine advanced aligned anchors (fun inside => invariant (by omega : _ ≤ depth.val)) ?_ continued
            intro value stored
            rw [depthAt] at invariant selected anchorAt
            exact excluded_parent invariant stored selected anchorAt checked width
        · obtain ⟨reject, tested, ended⟩ := returnedBind ran
          cases reject with
          | false =>
            exact pending ended ⟨aligned, anchors, invariant, by intro _ _ _ found; simp [Vec.new] at found⟩
          | true =>
            refine advanced aligned anchors invariant ?_ ended
            intro value stored spell M stateAt span σ other model _ rowAt valid same _ actual
            obtain rfl := Option.some.inj (selected.symm.trans stored)
            obtain rfl := Option.some.inj (anchorAt.symm.trans same)
            obtain ⟨direct, column⟩ := SortReduction.anchor_rejects tested
            exact checked.reject direct model rowAt valid actual column
  | Nodes depth =>
    simp only [phaseAt] at ran invariant
    obtain ⟨search, cache⟩ := invariant
    cases address : work.first_node.checked_add work.states.len with
    | none => exact possible (by simpa only [address] using ran)
    | some index =>
      simp only [address] at ran
      split at ran
      · exact pending ran ⟨aligned, anchors, search, cache, by rw [aligned]⟩
      · cases loaded : nodes.deref.val[index.val]? with
        | none => exact possible (by simpa only [loaded] using ran)
        | some node =>
          simp only [loaded] at ran
          obtain ⟨value, read, ran⟩ := returnedBind ran
          obtain ⟨states, wrote, ran⟩ := returnedBind ran
          have exactIndex : index.val = work.first_node.val + work.states.val.length := SortReduction.checked_add address
          have extended : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node states :=
            SortReduction.cache_push (next := index) cache exactIndex wrote
              (fun same => SortReduction.node_state cache loaded (by rw [← same]; exact read))
          exact pending ran ⟨aligned, anchors, search, extended⟩
  | Guards depth index =>
    simp only [phaseAt] at ran invariant
    obtain ⟨search, cache, lower⟩ := invariant
    split at ran
    · obtain ⟨next, increased, ran⟩ := returnedBind ran
      split at ran
      · exact possible ran
      · have nextAt := successor increased
        exact opened aligned anchors (fun earlier => search (by omega : _ ≤ depth.val)) ran
    · rename_i within
      have upper : index.val < row.end_guard.val := by
        rw [← aligned]
        scalar_tac
      cases loaded : guards.deref.val[index.val]? with
      | none => exact possible (by simpa only [loaded] using ran)
      | some handle =>
        simp only [loaded] at ran
        obtain ⟨bad, checked, ran⟩ := returnedBind ran
        have stored : guards.val[index.val]? = some handle := by simpa only [Runtime.Term.deref_list] using loaded
        cases bad with
        | false =>
          obtain ⟨refuted, checkedDisequality, ran⟩ := returnedBind ran
          cases refuted with
          | false =>
            obtain ⟨plan, eligible, ran⟩ := returnedBind ran
            cases plan with
            | none =>
              obtain ⟨_, increased, ran⟩ := returnedBind ran
              exact pending ran ⟨aligned, anchors, search, cache,
                lower.trans (by rw [successor increased]; exact Nat.le_succ _)⟩
            | some plan =>
              obtain ⟨projection, column⟩ := plan
              refine pending ran ⟨aligned, anchors, search, cache, lower, upper, ⟨handle, stored, ?_⟩, ?_⟩
              · rwa [rephase_project]
              · intro _ inside
                exact (Nat.not_lt_zero _ inside).elim
          | true =>
            exact reject_current aligned anchors search
              (SortReduction.excludes_disequality_state cache lower upper stored checkedDisequality) ran
        | true =>
          exact reject_current aligned anchors search
            (fun model _ => SortReduction.excludes_state cache lower upper stored checked model) ran
  | Project depth index projection column probe =>
    simp only [phaseAt] at ran invariant
    obtain ⟨search, cache, lower, upper, ⟨handle, stored, eligible⟩, rejected⟩ := invariant
    split at ran
    · have complete : scope.automaton.width.val ≤ probe.val := by scalar_tac
      exact reject_current aligned anchors search
        (fun model _ => SortReduction.projected_guard_false cache lower upper stored eligible
          (fun inside => rejected (inside.trans_le complete)) model) ran
    · obtain ⟨bad, checked, ran⟩ := returnedBind ran
      cases bad with
      | false =>
        obtain ⟨_, increased, ran⟩ := returnedBind ran
        exact pending ran ⟨aligned, anchors, search, cache,
          lower.trans (by rw [successor increased]; exact Nat.le_succ _)⟩
      | true =>
        obtain ⟨_, increased, ran⟩ := returnedBind ran
        refine pending ran ⟨aligned, anchors, search, cache, lower, upper, ⟨handle, stored, ?_⟩, ?_⟩
        · rwa [rephase_project]
        · exact reject_through rejected checked increased

theorem step {scope nodes guards row work status after}
    (prior : Invariant scope nodes guards row work)
    (ran : RowSortReduction.step work scope nodes.deref guards.deref = .ok (status, after)) :
    match status with
    | .Pending => Invariant scope nodes guards row after
    | .Refuted => ∀ {spell M rel}, TableScan.SortReductionAt scope spell M → TableScan.DisequalityAt scope spell M →
      ScopedSpans.RowAt spell M nodes guards row rel → rel = ∅
    | .Possible => True := by
  cases status <;> exact step_checked prior ran

end RwLogVerified.SortReductionSearch
