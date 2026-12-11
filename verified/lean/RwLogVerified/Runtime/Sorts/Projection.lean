import RwLogVerified.Runtime.HiddenSorts
import RwLogVerified.Runtime.Sorts.Grouping

/-! The extracted row projection keeps its source constraints while scanning.
It either retains the whole row or finishes every grouped witness check. -/

namespace RwLogVerified.Runtime.Sorts.Projection

open Aeneas Aeneas.Std Result rwlog_sorts
open alloc.vec (Vec)
open RuntimeRegistry (At)
open RwLogVerified.Runtime.Term (slice_get_list deref_list)
open RwLogVerified.Runtime.HiddenSorts (Layout CursorAt Observation)

abbrev State := projection.Projection
abbrev Answer := core.result.Result projection.ProjectStep grouping.GroupingError

def Indexed {I : Type} (view : I → Usize → Option Usize) (state : State I) : Prop :=
  At (view state.index) (state.groups.val.map grouping.Group.slot)

def GroupsAt {I : Type} (view : I → Usize → Option Usize) (state : State I) :=
  Grouping.columnsAt (view state.index) state.groups.val

structure ScanAt {I : Type} (view : I → Usize → Option Usize)
    (before after : State I) (term slot column visible : Usize) : Prop where
  next : after.next.val = before.next.val + 1
  cursor : after.group = before.group ∧ after.state = before.state ∧ after.guard = before.guard ∧
    after.deferred = before.deferred
  kept : after.kept.val = before.kept.val ++ if slot.val < visible.val then [term] else []
  indexed : Indexed view after
  grouped : ∀ target, GroupsAt view after target = GroupsAt view before target ++
    if visible.val ≤ slot.val ∧ target = slot then [column] else []

def CheckAt {I : Type} (members : Slice (Vec Bool)) (states : Usize)
    (before : State I) (group : grouping.Group) (out : Answer × State I) : Prop :=
  ∃ observed, Observation members group.columns.deref states.val before.state.val before.guard.val observed ∧
    match observed with
    | .Continue state guard =>
      out.1 = .Ok .Pending ∧ out.2 = { before with state, guard }
    | .Witness => ∃ next : Usize, next.val = before.group.val + 1 ∧
      out.1 = .Ok .Pending ∧ out.2 = { before with group := next, state := 0#usize, guard := 0#usize }
    | .Empty => out.1 = .Ok .Empty ∧ out.2 = before
    | .Invalid => False

def StepAt {I : Type} (view : I → Usize → Option Usize) (decode : Usize → Option (Usize × Usize))
    (before : State I) (constraints : Slice Usize) (width visible : Usize) (members : Slice (Vec Bool))
    (states : Usize) (out : Answer × State I) : Prop :=
  match constraints.val[before.next.val]? with
  | none =>
    match before.groups.val[before.group.val]? with
    | none => out = (.Ok (if before.deferred then .KeepOriginal else .Projected), before)
    | some group => CheckAt members states before group out
  | some term =>
    match decode term with
    | none => ∃ next : Usize, next.val = before.next.val + 1 ∧
        out = (.Ok .Pending, { before with next, deferred := true })
    | some (slot, column) =>
      if width.val ≤ slot.val then out = (.Err .Invalid, before)
      else match out.1 with
        | .Err _ => out.2.next = before.next ∧ out.2.kept.val = before.kept.val ∧
            out.2.groups.val = before.groups.val ∧ view out.2.index = view before.index
        | .Ok result => result = .Pending ∧ ScanAt view before out.2 term slot column visible

theorem begin_spec {I : Type} (view : I → Usize → Option Usize) (index : I)
    (empty : ∀ slot, view index slot = none) :
    projection.begin index ⦃ state =>
      state.next = 0#usize ∧ state.groups.val = [] ∧ state.kept.val = [] ∧
      state.group = 0#usize ∧ state.state = 0#usize ∧ state.guard = 0#usize ∧
      state.deferred = false ∧ Indexed view state ∧ ∀ slot, GroupsAt view state slot = [] ⦄ := by
  unfold projection.begin
  rw [WP.spec_ok]
  simp [Indexed, At, GroupsAt, Grouping.columnsAt, empty, Vec.new]

/-- The Rust projection step advances exactly one scan or one membership
check. An unsupported guard preserves the original constraints and lets the
remaining recognized groups report an empty intersection. -/
theorem step_spec {I D : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (native : Grouping.IndexLaws storage view) (recognize : projection.UnaryGuard D) (decoder : D)
    (decode : Usize → Option (Usize × Usize))
    (recognition : ∀ term, recognize.decode decoder term ⦃ found => found = decode term ⦄)
    (before : State I) (constraints : Slice Usize) (width visible : Usize) (members : Slice (Vec Bool))
    (states : Usize) (indexed : Indexed view before)
    (healthy : constraints.val[before.next.val]? = none →
      ∀ group, before.groups.val[before.group.val]? = some group →
        Layout members group.columns.deref states.val ∧
        CursorAt members group.columns.deref states.val before.state.val before.guard.val) :
    projection.step storage recognize before decoder constraints width visible members states ⦃ out =>
      StepAt view decode before constraints width visible members states out ⦄ := by
  unfold projection.step
  simp only [slice_get_list, bind_ok]
  cases scanned : constraints.val[before.next.val]? with
  | none =>
    simp only [deref_list]
    cases grouped : before.groups.val[before.group.val]? with
    | none =>
      simp only [StepAt, scanned, grouped]
      cases before.deferred <;> simp [WP.spec_ok]
    | some group =>
      obtain ⟨layout, cursor⟩ := healthy scanned group grouped
      have check := RwLogVerified.Runtime.HiddenSorts.step_spec members group.columns.deref states before.state before.guard layout cursor
      simp only [StepAt, scanned, grouped]
      refine WP.spec_bind check ?_
      intro observed proof
      cases observed with
      | Continue state guard =>
        exact (WP.spec_ok _).mpr ⟨.Continue state guard, proof, rfl, rfl⟩
      | Witness =>
        have room := (List.getElem?_eq_some_iff.mp grouped).1
        step with Usize.add_spec (x := before.group) (y := 1#usize) (by scalar_tac) as ⟨next, increased⟩
        exact ⟨.Witness, proof, next, increased, rfl, rfl⟩
      | Empty => exact (WP.spec_ok _).mpr ⟨.Empty, proof, rfl, rfl⟩
      | Invalid => exact False.elim proof
  | some term =>
    have room := (List.getElem?_eq_some_iff.mp scanned).1
    refine WP.spec_bind (recognition term) ?_
    intro observed equal
    change observed = decode term at equal
    subst observed
    simp only [StepAt, scanned]
    cases recognized : decode term with
    | none =>
      step with Usize.add_spec (x := before.next) (y := 1#usize) (by scalar_tac) as ⟨after, next⟩
      exact ⟨after, next, rfl⟩
    | some pair =>
      obtain ⟨slot, column⟩ := pair
      change (if slot ≥ width then _ else _) ⦃ _ => _ ⦄
      by_cases invalid : slot ≥ width
      · have beyond : width.val ≤ slot.val := by scalar_tac
        simp [invalid, beyond, WP.spec_ok]
      · have inside : ¬width.val ≤ slot.val := by scalar_tac
        simp only [invalid, inside, ite_false]
        by_cases visibleSlot : slot < visible
        · simp only [visibleSlot, ite_true]
          have visibleBound : slot.val < visible.val := by scalar_tac
          split
          · simp [WP.spec_ok]
          · rename_i notFull
            refine WP.spec_bind (native.reserve_column before.kept) ?_
            rintro ⟨reserved, kept⟩ eq
            change kept = before.kept at eq
            subst kept
            change (if reserved = true then _ else _) ⦃ _ => _ ⦄
            split
            · have remains : before.kept.val.length < Usize.max := by
                have different : before.kept.len.val ≠ core.num.Usize.MAX.val := fun same =>
                  notFull (UScalar.val_eq_imp _ _ same)
                scalar_tac
              step with Vec.push_spec before.kept term remains as ⟨kept, append⟩
              step with Usize.add_spec (x := before.next) (y := 1#usize) (by scalar_tac) as ⟨after, next⟩
              refine ⟨next, ⟨rfl, rfl, rfl, rfl⟩, by simpa [visibleBound] using append, indexed, ?_⟩
              intro target
              simp [GroupsAt, Nat.not_le_of_gt visibleBound]
            · simp [WP.spec_ok]
        · simp only [visibleSlot, ite_false]
          have hidden : visible.val ≤ slot.val := by scalar_tac
          have exactIndex := Grouping.record_indexed_spec storage view native before.groups before.index slot column indexed
          have exactColumns := Grouping.record_columns_spec storage view native before.groups before.index slot column indexed
          have effects := Grouping.record_spec storage view native before.groups before.index slot column
          refine WP.spec_bind (WP.spec_and (WP.spec_and exactIndex exactColumns) effects) ?_
          rintro ⟨outcome, groups, directory⟩ ⟨⟨directoryAt, columnsAt⟩, receipt⟩
          cases outcome with
          | Err error =>
            have unchanged : groups.val = before.groups.val := receipt.1
            have sameDirectory : view directory = view before.index := receipt.2
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              WP.spec_ok, unchanged, sameDirectory]
          | Ok ok =>
            cases ok
            simp only [core.result.Result.Insts.CoreOpsTry.branch]
            step with Usize.add_spec (x := before.next) (y := 1#usize) (by scalar_tac) as ⟨after, next⟩
            refine ⟨next, ⟨rfl, rfl, rfl, rfl⟩, by simp [Nat.not_lt_of_ge hidden], directoryAt, ?_⟩
            intro target
            simpa [GroupsAt, hidden] using columnsAt rfl target

def visibleTerms (decode : Usize → Option (Usize × Usize)) (visible : Nat) (terms : List Usize) :=
  terms.filter fun term => (decode term).any fun pair => decide (pair.1.val < visible)

def hiddenColumns (decode : Usize → Option (Usize × Usize)) (visible : Nat)
    (terms : List Usize) (slot : Usize) : List Usize :=
  terms.filterMap fun term => do
    let (localSlot, column) ← decode term
    if visible ≤ localSlot.val ∧ slot = localSlot then some column else none

structure PrefixAt {I : Type} (view : I → Usize → Option Usize) (decode : Usize → Option (Usize × Usize))
    (constraints : List Usize) (visible : Nat) (state : State I) : Prop where
  bounded : state.next.val ≤ constraints.length
  indexed : Indexed view state
  kept : state.kept.val = visibleTerms decode visible (constraints.take state.next.val)
  grouped : ∀ slot, GroupsAt view state slot = hiddenColumns decode visible (constraints.take state.next.val) slot
  decoded : state.deferred = false → ∀ term ∈ constraints.take state.next.val, (decode term).isSome

theorem initial_prefix {I : Type} (view : I → Usize → Option Usize) (index : I)
    (empty : ∀ slot, view index slot = none) (decode : Usize → Option (Usize × Usize))
    (constraints : List Usize) (visible : Nat) :
    projection.begin index ⦃ state =>
      PrefixAt view decode constraints visible state ∧ state.group = 0#usize ⦄ := by
  apply WP.spec_mono (begin_spec view index empty)
  rintro state ⟨zero, _, kept, start, _, _, _, indexed, allEmpty⟩
  refine ⟨⟨by simp [zero], indexed, by simp [kept, zero, visibleTerms], ?_, by simp [zero]⟩, start⟩
  intro slot
  simp [zero, hiddenColumns, allEmpty]

theorem ScanAt.preserves_prefix {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {constraints : List Usize}
    {before after : State I} {term slot column visible : Usize}
    (old : PrefixAt view decode constraints visible.val before)
    (selected : constraints[before.next.val]? = some term) (guard : decode term = some (slot, column))
    (actual : ScanAt view before after term slot column visible) :
    PrefixAt view decode constraints visible.val after := by
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp selected
  have consumed : constraints.take after.next.val = constraints.take before.next.val ++ [term] := by
    rw [actual.next, List.take_succ_eq_append_getElem inside, read]
  refine ⟨by rw [actual.next]; omega, actual.indexed, ?_, ?_, ?_⟩
  · rw [actual.kept, consumed, visibleTerms, List.filter_append]
    by_cases active : slot.val < visible.val <;> simp [guard, active, old.kept, visibleTerms]
  · intro target
    rw [actual.grouped, consumed, hiddenColumns, List.filterMap_append]
    by_cases add : visible.val ≤ slot.val ∧ target = slot <;>
      simp [guard, add, old.grouped, hiddenColumns]
  · intro completed scanned present
    rw [actual.cursor.2.2.2] at completed
    rw [consumed, List.mem_append, List.mem_singleton] at present
    rcases present with prior | rfl
    · exact old.decoded completed scanned prior
    · simp [guard]

theorem PrefixAt.defers {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {constraints : List Usize} {before : State I}
    {term next : Usize} {visible : Nat} (old : PrefixAt view decode constraints visible before)
    (selected : constraints[before.next.val]? = some term) (unsupported : decode term = none)
    (advanced : next.val = before.next.val + 1) :
    PrefixAt view decode constraints visible { before with next, deferred := true } := by
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp selected
  have consumed : constraints.take next.val = constraints.take before.next.val ++ [term] := by
    rw [advanced, List.take_succ_eq_append_getElem inside, read]
  refine ⟨by simp [advanced]; omega, old.indexed, ?_, ?_, by simp⟩
  · simpa [visibleTerms, consumed, List.filter_append, unsupported] using old.kept
  · intro slot
    simpa [GroupsAt, hiddenColumns, consumed, List.filterMap_append, unsupported] using old.grouped slot

def Satisfied (members : Slice (Vec Bool)) (states : Nat) (group : grouping.Group) : Prop :=
  ∃ candidate < states, HiddenSorts.Accepts members group.columns.deref candidate

def Served {I : Type} (members : Slice (Vec Bool)) (states : Nat) (state : State I) : Prop :=
  ∀ i < state.group.val, ∀ group, state.groups.val[i]? = some group → Satisfied members states group

theorem CheckAt.preserves_served {I : Type} {members : Slice (Vec Bool)} {states : Usize}
    {before after : State I} {result : Answer} {group : grouping.Group}
    (stored : before.groups.val[before.group.val]? = some group)
    (prior : Served members states.val before)
    (checked : CheckAt members states before group (result, after)) :
    Served members states.val after ∧ after.next = before.next ∧ after.kept = before.kept ∧
      after.groups = before.groups ∧ after.index = before.index ∧ after.deferred = before.deferred := by
  obtain ⟨event, observation, transition⟩ := checked
  cases event with
  | Invalid => exact False.elim observation
  | Empty =>
    have same : after = before := transition.2
    subst after
    exact ⟨prior, rfl, rfl, rfl, rfl, rfl⟩
  | Continue state guard =>
    have same : after = { before with state, guard } := transition.2
    subst after
    exact ⟨prior, rfl, rfl, rfl, rfl, rfl⟩
  | Witness =>
    obtain ⟨next, increment, _, same⟩ := transition
    change after = { before with group := next, state := 0#usize, guard := 0#usize } at same
    subst after
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    intro i earlier checked storedBefore
    change i < next.val at earlier
    change before.groups.val[i]? = some checked at storedBefore
    by_cases done : i < before.group.val
    · exact prior i done checked storedBefore
    · have equal : i = before.group.val := by omega
      subst i
      have sameGroup := Option.some.inj (storedBefore.symm.trans stored)
      subst checked
      exact ⟨before.state.val, observation.1, observation.2⟩

theorem all_groups_served {I : Type} {members : Slice (Vec Bool)} {states : Nat} {state : State I}
    (past : state.groups.val[state.group.val]? = none)
    (served : Served members states state) :
    ∀ (i : Nat) group, state.groups.val[i]? = some group → Satisfied members states group := by
  intro i group found
  have full := List.getElem?_eq_none_iff.mp past
  have here := (List.getElem?_eq_some_iff.mp found).1
  exact served i (by omega) group found

private theorem columns_at_group {I : Type} {view : I → Usize → Option Usize} {state : State I}
    (indexed : Indexed view state) (i : Usize) (group : grouping.Group)
    (h : state.groups.val[i.val]? = some group) :
    GroupsAt view state group.slot = group.columns.val := by
  have mapped : (state.groups.val.map grouping.Group.slot)[i.val]? = some group.slot := by simp [List.getElem?_map, h]
  have locate := (indexed group.slot i).mpr mapped
  simp [GroupsAt, Grouping.columnsAt, locate, h]

open RwLog RwLogAnswers
open SortProjection (Guard)

def namedGuards (decode : Usize → Option (Usize × Usize)) (sortName : Usize → Name)
    (terms : List Usize) : List Guard :=
  (terms.filterMap decode).map fun (slot, column) => (slot.val, sortName column)

private theorem mem_named {decode : Usize → Option (Usize × Usize)} {sortName : Usize → Name}
    {terms : List Usize} {slot : Nat} {sort : Name} :
    (slot, sort) ∈ namedGuards decode sortName terms ↔
      ∃ term ∈ terms, ∃ raw column, decode term = some (raw, column) ∧ raw.val = slot ∧ sortName column = sort := by
  constructor
  · intro present
    obtain ⟨⟨raw, column⟩, fromDecode, equal⟩ := List.mem_map.mp present
    obtain ⟨term, input, read⟩ := List.mem_filterMap.mp fromDecode
    exact ⟨term, input, raw, column, read, (Prod.mk.inj equal).1, (Prod.mk.inj equal).2⟩
  · rintro ⟨term, input, raw, column, read, rfl, rfl⟩
    exact List.mem_map.mpr ⟨(raw, column), List.mem_filterMap.mpr ⟨term, input, read⟩, rfl⟩

private theorem mem_hidden {decode : Usize → Option (Usize × Usize)} {visible : Nat}
    {terms : List Usize} {slot column : Usize} :
    column ∈ hiddenColumns decode visible terms slot ↔
      visible ≤ slot.val ∧ ∃ term ∈ terms, decode term = some (slot, column) := by
  constructor
  · intro present
    obtain ⟨term, input, atColumn⟩ := List.mem_filterMap.mp present
    cases found : decode term with
    | none => simp [found] at atColumn
    | some pair =>
      obtain ⟨localSlot, localColumn⟩ := pair
      by_cases fires : visible ≤ localSlot.val ∧ slot = localSlot
      · have equal : localColumn = column := by simpa [found, fires] using atColumn
        obtain ⟨hidden, rfl⟩ := fires
        exact ⟨hidden, term, input, equal ▸ found⟩
      · simp [found, fires] at atColumn
  · rintro ⟨hidden, term, input, read⟩
    exact List.mem_filterMap.mpr ⟨term, input, by simp [read, hidden]⟩

private theorem visible_named (decode : Usize → Option (Usize × Usize)) (sortName : Usize → Name)
    (visible : Nat) (terms : List Usize) :
    namedGuards decode sortName (visibleTerms decode visible terms) =
      (namedGuards decode sortName terms).filter (fun guard => SortProjection.visible guard visible) := by
  induction terms with
  | nil => rfl
  | cons term tail ih =>
    cases read : decode term with
    | none => simpa [visibleTerms, namedGuards, read] using ih
    | some pair =>
      obtain ⟨slot, column⟩ := pair
      by_cases keep : slot.val < visible
      · simpa [visibleTerms, namedGuards, SortProjection.visible, read, keep] using
          congrArg (List.cons (slot.val, sortName column)) ih
      · simpa [visibleTerms, namedGuards, SortProjection.visible, read, keep] using ih

structure MembershipAt (sorts : Sorts) (sortName : Usize → Name) (members : Slice (Vec Bool))
    (states : Nat) where
  run : GTerm → Nat
  bounded : ∀ value, run value < states
  reachable : ∀ state < states, ∃ value, run value = state
  selected : Usize → Prop
  exactBit : ∀ column : Usize, selected column → ∀ value,
    (members.val[column.val]?.bind (fun row => row.val[run value]?)) = some true ↔ sorts.Mem (sortName column) value

private theorem accepts_exact {sorts : Sorts} {sortName : Usize → Name} {members : Slice (Vec Bool)}
    {states : Nat} (model : MembershipAt sorts sortName members states) (columns : Slice Usize)
    (known : ∀ column ∈ columns.val, model.selected column) (value : GTerm) :
    HiddenSorts.Accepts members columns (model.run value) ↔
      ∀ column ∈ columns.val, sorts.Mem (sortName column) value := by
  constructor
  · intro accepts column present
    obtain ⟨i, inside, atColumn⟩ := List.getElem_of_mem present
    have exactRead : columns.val[i]? = some column := List.getElem?_eq_some_iff.mpr ⟨inside, atColumn⟩
    apply (model.exactBit column (known column present) value).mp
    simpa [HiddenSorts.bitAt, exactRead] using accepts i inside
  · intro accepts i inside
    let column := columns.val[i]
    have exactRead : columns.val[i]? = some column := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
    have present : column ∈ columns.val := List.getElem_mem inside
    have bit := (model.exactBit column (known column present) value).mpr (accepts column present)
    simpa [HiddenSorts.bitAt, exactRead] using bit

private theorem current_columns_known {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {before : State I} {terms : List Usize} {visible : Nat}
    {selected : Usize → Prop} (scanned : PrefixAt view decode terms visible before)
    (all : terms.length ≤ before.next.val)
    (known : ∀ term ∈ terms, ∀ slot column, decode term = some (slot, column) → selected column)
    (i : Usize) (group : grouping.Group) (atGroup : before.groups.val[i.val]? = some group) :
    group.columns.val = hiddenColumns decode visible terms group.slot ∧
      ∀ column ∈ group.columns.val, selected column := by
  have columns := (columns_at_group scanned.indexed i group atGroup).symm.trans (scanned.grouped group.slot)
  rw [List.take_of_length_le all] at columns
  refine ⟨columns, ?_⟩
  intro column present
  rw [columns] at present
  obtain ⟨_, term, input, h⟩ := mem_hidden.mp present
  exact known term input group.slot column h

private theorem witness_for_slot {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {before : State I} {terms : List Usize} {visible : Nat}
    {sorts : Sorts} {sortName : Usize → Name} {members : Slice (Vec Bool)} {states : Nat}
    (model : MembershipAt sorts sortName members states) (scanned : PrefixAt view decode terms visible before)
    (all : terms.length ≤ before.next.val) (done : before.groups.val[before.group.val]? = none)
    (served : Served members states before)
    (known : ∀ term ∈ terms, ∀ slot column, decode term = some (slot, column) → model.selected column)
    (slot : Nat) (hidden : visible ≤ slot) :
    ∃ value : GTerm, ∀ sort, (slot, sort) ∈ namedGuards decode sortName terms → sorts.Mem sort value := by
  by_cases guarded : ∃ sort, (slot, sort) ∈ namedGuards decode sortName terms
  · obtain ⟨sort, guard⟩ := guarded
    obtain ⟨term, input, raw, column, read, atSlot, _⟩ := mem_named.mp guard
    have hiddenSlot : visible ≤ raw.val := atSlot.symm ▸ hidden
    have present : column ∈ hiddenColumns decode visible terms raw :=
      mem_hidden.mpr ⟨hiddenSlot, term, input, read⟩
    have columns := scanned.grouped raw
    rw [List.take_of_length_le all] at columns
    rw [← columns] at present
    unfold GroupsAt Grouping.columnsAt at present
    cases address : view before.index raw with
    | none => simp [address] at present
    | some i =>
      cases loaded : before.groups.val[i.val]? with
      | none => simp [address, loaded] at present
      | some group =>
        have indexed := (scanned.indexed raw i).mp address
        have groupSlot : group.slot = raw := by simpa [List.getElem?_map, loaded] using indexed
        obtain ⟨accepted, bounded, checks⟩ := all_groups_served done served i.val group loaded
        obtain ⟨value, runs⟩ := model.reachable accepted bounded
        obtain ⟨hiddenColumnsAt, validColumns⟩ := current_columns_known scanned all known i group loaded
        have actual : HiddenSorts.Accepts members group.columns.deref (model.run value) := by
          simpa [runs] using checks
        have speaks := (accepts_exact model group.columns.deref (by simpa [deref_list] using validColumns) value).mp actual
        refine ⟨value, fun another membership => ?_⟩
        obtain ⟨nextTerm, nextInput, localSlot, nextColumn, stored, nextSlot, nameAt⟩ := mem_named.mp membership
        have sameSlot : localSlot = raw := UScalar.val_eq_imp _ _ (nextSlot.trans atSlot.symm)
        subst localSlot
        rw [← nameAt]
        apply speaks
        rw [deref_list, hiddenColumnsAt, groupSlot]
        exact mem_hidden.mpr ⟨hiddenSlot, nextTerm, nextInput, stored⟩
  · exact ⟨.sym "", fun sort found => (guarded ⟨sort, found⟩).elim⟩

/-- Once the actual projection has scanned every guard and checked all
groups, its retained visible guards denote precisely the original row. -/
theorem projected_exact {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {before : State I} {terms : List Usize} {visible : Nat}
    {sorts : Sorts} {sortName : Usize → Name} {members : Slice (Vec Bool)} {states : Nat}
    (model : MembershipAt sorts sortName members states) (scanned : PrefixAt view decode terms visible before)
    (all : terms.length ≤ before.next.val) (done : before.groups.val[before.group.val]? = none)
    (served : Served members states before)
    (known : ∀ term ∈ terms, ∀ slot column, decode term = some (slot, column) → model.selected column)
    (columns : List Column) (external : Assignment)
    (columnVars : ∀ column ∈ columns, ∀ slot ∈ column.2.vars, slot < visible) :
    (⟨columns, (namedGuards decode sortName before.kept.val).map SortProjection.term⟩ : Row).Valid sorts external ↔
      (⟨columns, (namedGuards decode sortName terms).map SortProjection.term⟩ : Row).Valid sorts external := by
  rw [scanned.kept, List.take_of_length_le all, visible_named]
  exact SortProjection.project_exact sorts visible columns (namedGuards decode sortName terms) external columnVars
    (witness_for_slot model scanned all done served known)

/-- Exhausting the membership states of any hidden slot refutes the
original row, regardless of its chosen output tuple. -/
theorem empty_refutes {I : Type} {view : I → Usize → Option Usize}
    {decode : Usize → Option (Usize × Usize)} {before : State I} {terms : List Usize} {visible : Nat}
    {sorts : Sorts} {sortName : Usize → Name} {members : Slice (Vec Bool)} {states : Nat}
    (model : MembershipAt sorts sortName members states) (scanned : PrefixAt view decode terms visible before)
    (all : terms.length ≤ before.next.val)
    (known : ∀ term ∈ terms, ∀ slot column, decode term = some (slot, column) → model.selected column)
    (group : grouping.Group) (found : before.groups.val[before.group.val]? = some group)
    (empty : ∀ candidate < states, ¬ HiddenSorts.Accepts members group.columns.deref candidate)
    (columns : List Column) (external : Assignment) :
    ¬(⟨columns, (namedGuards decode sortName terms).map SortProjection.term⟩ : Row).Valid sorts external := by
  apply SortProjection.empty_group_refutes sorts columns (namedGuards decode sortName terms) external group.slot.val
  rintro ⟨value, witnesses⟩
  apply empty (model.run value) (model.bounded value)
  obtain ⟨theseColumns, knownColumns⟩ := current_columns_known scanned all known _ group found
  apply (accepts_exact model group.columns.deref (by simpa [deref_list] using knownColumns) value).mpr
  intro column present
  rw [deref_list, theseColumns] at present
  obtain ⟨_, term, input, read⟩ := mem_hidden.mp present
  exact witnesses (sortName column) (mem_named.mpr ⟨term, input, group.slot, column, read, rfl, rfl⟩)

structure Running {I : Type} (view : I → Usize → Option Usize) (decode : Usize → Option (Usize × Usize))
    (terms : List Usize) (visible : Nat) (members : Slice (Vec Bool)) (states : Nat) (before : State I) : Prop where
  scanned : PrefixAt view decode terms visible before
  served : Served members states before
  scanFirst : before.next.val < terms.length → before.group.val = 0

theorem begin_running {I : Type} (view : I → Usize → Option Usize) (index : I)
    (empty : ∀ slot, view index slot = none) (decode : Usize → Option (Usize × Usize))
    (terms : List Usize) (visible : Nat) (members : Slice (Vec Bool)) (states : Nat) :
    projection.begin index ⦃ state => Running view decode terms visible members states state ⦄ := by
  apply WP.spec_mono (initial_prefix view index empty decode terms visible)
  rintro state ⟨scanned, first⟩
  refine ⟨scanned, ?_, ?_⟩
  · intro i less
    simp [first] at less
  · simp [first]

def ResultAt {I : Type} (view : I → Usize → Option Usize) (decode : Usize → Option (Usize × Usize))
    (terms : List Usize) (visible : Nat) (members : Slice (Vec Bool)) (states : Nat) (before : State I)
    (sorts : Sorts) (sortName : Usize → Name) (columns : List Column) (out : Answer × State I) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok .Pending => Running view decode terms visible members states out.2
  | .Ok .KeepOriginal => out.2 = before
  | .Ok .Projected => (∀ term ∈ terms, (decode term).isSome) ∧ ∀ external,
      (⟨columns, (namedGuards decode sortName out.2.kept.val).map SortProjection.term⟩ : Row).Valid sorts external ↔
        (⟨columns, (namedGuards decode sortName terms).map SortProjection.term⟩ : Row).Valid sorts external
  | .Ok .Empty => ∀ external,
      ¬(⟨columns, (namedGuards decode sortName terms).map SortProjection.term⟩ : Row).Valid sorts external

/-- The production projection preserves its cursor invariant on a pause,
retains the source row when recognition declines, and has an exact
source-sort interpretation for either definitive result. -/
theorem step_correct {I D : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (native : Grouping.IndexLaws storage view) (recognize : projection.UnaryGuard D) (decoder : D)
    (decode : Usize → Option (Usize × Usize))
    (recognition : ∀ term, recognize.decode decoder term ⦃ found => found = decode term ⦄)
    (before : State I) (constraints : Slice Usize) (width visible : Usize)
    (members : Slice (Vec Bool)) (states : Usize) (sorts : Sorts) (sortName : Usize → Name)
    (model : MembershipAt sorts sortName members states.val)
    (running : Running view decode constraints.val visible.val members states.val before)
    (healthy : constraints.val[before.next.val]? = none →
      ∀ group, before.groups.val[before.group.val]? = some group →
        Layout members group.columns.deref states.val ∧
        CursorAt members group.columns.deref states.val before.state.val before.guard.val)
    (known : ∀ term ∈ constraints.val, ∀ slot column,
      decode term = some (slot, column) → model.selected column)
    (columns : List Column) (columnVars : ∀ column ∈ columns, ∀ slot ∈ column.2.vars, slot < visible.val) :
    projection.step storage recognize before decoder constraints width visible members states ⦃ out =>
      ResultAt view decode constraints.val visible.val members states.val before sorts sortName columns out ⦄ := by
  apply WP.spec_mono
    (step_spec storage view native recognize decoder decode recognition before constraints width visible
      members states running.scanned.indexed healthy)
  rintro ⟨result, after⟩ actual
  unfold StepAt at actual
  cases nextRead : constraints.val[before.next.val]? with
  | none =>
    have all := List.getElem?_eq_none_iff.mp nextRead
    simp only [nextRead] at actual
    cases groupRead : before.groups.val[before.group.val]? with
    | none =>
      simp only [groupRead] at actual
      cases deferred : before.deferred with
      | true =>
        simp only [deferred, ite_true] at actual
        cases actual
        rfl
      | false =>
        simp only [deferred, Bool.false_eq_true, ite_false] at actual
        cases actual
        refine ⟨?_, fun external => projected_exact model running.scanned all groupRead running.served known
          columns external columnVars⟩
        have decoded := running.scanned.decoded deferred
        rwa [List.take_of_length_le all] at decoded
    | some group =>
      simp only [groupRead] at actual
      have frame := CheckAt.preserves_served groupRead running.served actual
      obtain ⟨event, observed, checked⟩ := actual
      have pending : Running view decode constraints.val visible.val members states.val after := by
        obtain ⟨served, sameNext, sameKept, sameGroups, sameIndex, deferred⟩ := frame
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, served, ?_⟩
        · simpa [sameNext] using running.scanned.bounded
        · simpa [Indexed, sameGroups, sameIndex] using running.scanned.indexed
        · simpa [sameNext, sameKept] using running.scanned.kept
        · simpa [GroupsAt, sameNext, sameGroups, sameIndex] using running.scanned.grouped
        · simpa [sameNext, deferred] using running.scanned.decoded
        · intro stillScanning
          rw [sameNext] at stillScanning
          omega
      cases event with
      | Invalid => exact False.elim observed
      | Continue state guard =>
        have produced : result = .Ok .Pending := checked.1
        subst result
        exact pending
      | Witness =>
        obtain ⟨_, _, produced, _⟩ := checked
        change result = .Ok .Pending at produced
        subst result
        exact pending
      | Empty =>
        have produced : result = .Ok .Empty := checked.1
        subst result
        exact fun external =>
          empty_refutes model running.scanned all known group groupRead observed columns external
  | some term =>
    simp only [nextRead] at actual
    cases guardRead : decode term with
    | none =>
      simp only [guardRead] at actual
      obtain ⟨advanced, increased, effects⟩ := actual
      cases effects
      have start := running.scanFirst (List.getElem?_eq_some_iff.mp nextRead).1
      exact ⟨running.scanned.defers nextRead guardRead increased, running.served, fun _ => start⟩
    | some candidate =>
      obtain ⟨slot, column⟩ := candidate
      by_cases outside : width.val ≤ slot.val
      · simp only [guardRead, outside, ite_true] at actual
        cases actual
        trivial
      · simp only [guardRead, outside, ite_false] at actual
        cases result with
        | Err error => trivial
        | Ok step =>
          obtain ⟨pending, scanned⟩ := actual
          change step = .Pending at pending
          subst step
          have start := running.scanFirst (List.getElem?_eq_some_iff.mp nextRead).1
          have groupStart : after.group.val = 0 := by rw [scanned.cursor.1, start]
          refine ⟨scanned.preserves_prefix running.scanned nextRead guardRead, ?_, fun _ => groupStart⟩
          intro i inside
          rw [groupStart] at inside
          omega

/-- An empty recognized group refutes the full decoded row, including
arbitrary residual constraints outside the unary sort fragment. -/
theorem step_mixed_refutes {I D : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (native : Grouping.IndexLaws storage view) (recognize : projection.UnaryGuard D) (decoder : D)
    (decode : Usize → Option (Usize × Usize))
    (recognition : ∀ term, recognize.decode decoder term ⦃ found => found = decode term ⦄)
    (before : State I) (constraints : Slice Usize) (width visible : Usize)
    (members : Slice (Vec Bool)) (states : Usize) (sorts : Sorts) (sortName : Usize → Name)
    (model : MembershipAt sorts sortName members states.val)
    (running : Running view decode constraints.val visible.val members states.val before)
    (healthy : constraints.val[before.next.val]? = none →
      ∀ group, before.groups.val[before.group.val]? = some group →
        Layout members group.columns.deref states.val ∧
        CursorAt members group.columns.deref states.val before.state.val before.guard.val)
    (known : ∀ term ∈ constraints.val, ∀ slot column,
      decode term = some (slot, column) → model.selected column)
    (columns : List Column) (columnVars : ∀ column ∈ columns, ∀ slot ∈ column.2.vars, slot < visible.val)
    (termAt : Usize → Pat)
    (sound : ∀ term ∈ constraints.val, ∀ slot column, decode term = some (slot, column) →
      termAt term = SortProjection.term (slot.val, sortName column)) :
    projection.step storage recognize before decoder constraints width visible members states ⦃ out =>
      out.1 = .Ok .Empty → ∀ external,
        ¬(⟨columns, constraints.val.map termAt⟩ : Row).Valid sorts external ⦄ := by
  apply WP.spec_mono (step_correct storage view native recognize decoder decode recognition before constraints
    width visible members states sorts sortName model running healthy known columns columnVars)
  rintro ⟨answer, after⟩ checked empty external ⟨witness, columnValues, guards⟩
  change answer = .Ok .Empty at empty
  subst answer
  have refuted : ∀ external,
      ¬(⟨columns, (namedGuards decode sortName constraints.val).map SortProjection.term⟩ : Row).Valid sorts external :=
    checked
  apply refuted external
  refine ⟨witness, columnValues, ?_⟩
  intro guard member
  obtain ⟨⟨slot, sort⟩, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨term, input, raw, column, read, atSlot, atSort⟩ := mem_named.mp present
  rw [← atSlot, ← atSort, ← sound term input raw column read]
  exact guards _ (List.mem_map.mpr ⟨term, input, rfl⟩)

end RwLogVerified.Runtime.Sorts.Projection
