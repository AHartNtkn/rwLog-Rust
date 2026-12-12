import RwlogGraph.Funs

/-! Refinements of the ground-key operations called by the Rust demand scheduler. -/

open Aeneas Aeneas.Std Result rwlog_graph

namespace RwLogVerified.RuntimeDemand

abbrev Key := demand.GroundKey
abbrev Cell := Usize × Usize

def cells (key : Key) : List Cell := key.first.toList ++ key.second.toList

def Normal (key : Key) : Prop :=
  match key.first, key.second with
  | none, some _ => False
  | some a, some b => a.1 < b.1
  | _, _ => True

private def findCell (cell : Option Cell) (slot : Usize) : Option Usize :=
  match cell with
  | none => none
  | some (i, t) => if slot = i then some t else none

private def valueAt (key : Key) (slot : Usize) : Option Usize :=
  (findCell key.first slot).or (findCell key.second slot)

private theorem get_eq (key : Key) (slot : Usize) :
    demand.GroundKey.get key slot = ok (valueAt key slot) := by
  rcases key with ⟨first, second⟩
  rcases first with _ | ⟨i, t⟩ <;> rcases second with _ | ⟨j, u⟩ <;>
    simp only [demand.GroundKey.get, valueAt, findCell, Option.or] <;>
    repeat' split <;> simp_all

theorem valueAt_some (key : Key) (normal : Normal key) (slot term : Usize) :
    valueAt key slot = some term ↔ (slot, term) ∈ cells key := by
  rcases key with ⟨first, second⟩
  rcases first with _ | ⟨i, t⟩ <;> rcases second with _ | ⟨j, u⟩ <;>
    simp [Normal, valueAt, findCell, cells, Option.or] at *
  all_goals
    repeat' split
    all_goals try simp_all
  all_goals scalar_tac

/-- On capacity, optional bindings may be omitted. A clash is always witnessed
by two different interned ground terms on the same slot. -/
def NarrowAt (key facts : Key) : Option Key → Prop
  | some next => Normal next ∧ cells key ⊆ cells next ∧ cells next ⊆ cells key ++ cells facts
  | none => ∃ slot first second, (slot, first) ∈ cells key ∧
      (slot, second) ∈ cells facts ∧ first ≠ second

private def AddAt (key : Key) (fact : Option Cell) : Option Key → Prop
  | some next => Normal next ∧ cells key ⊆ cells next ∧ cells next ⊆ cells key ++ fact.toList ∧
      (key.second = none → fact.toList ⊆ cells next)
  | none => ∃ slot first second, (slot, first) ∈ cells key ∧ fact = some (slot, second) ∧ first ≠ second

private theorem add_spec (key : Key) (fact : Option Cell) (normal : Normal key) :
    demand.GroundKey.add key fact ⦃ out => AddAt key fact out ⦄ := by
  rcases fact with _ | ⟨slot, term⟩
  · simp [demand.GroundKey.add, AddAt, normal]
  · change (do
      let chosen ← demand.GroundKey.get key slot
      match chosen with
      | none =>
        match key.first with
        | none => do
          let single ← demand.GroundKey.one slot term
          ok (some single)
        | some previous =>
          match key.second with
          | none =>
            if slot < previous.1 then ok (some ⟨some (slot, term), key.first⟩)
            else ok (some ⟨key.first, some (slot, term)⟩)
          | some _ => ok (some key)
      | some current => if current = term then ok (some key) else ok none) ⦃
      out => AddAt key (some (slot, term)) out ⦄
    rw [get_eq]
    simp only [Std.bind_ok]
    generalize lookup : valueAt key slot = chosen
    cases chosen with
    | some current =>
      change (if current = term then ok (some key) else ok none) ⦃
        out => AddAt key (some (slot, term)) out ⦄
      by_cases same : current = term
      · subst current
        have stored := (valueAt_some key normal slot term).mp lookup
        simp [AddAt, normal, stored]
      · rw [ite_eq_right same, WP.spec_ok]
        exact ⟨slot, current, term, (valueAt_some key normal slot current).mp lookup, rfl, same⟩
    | none =>
      rcases key with ⟨first, second⟩
      rcases first with _ | ⟨i, t⟩ <;> rcases second with _ | ⟨j, u⟩
      · simp [Normal, AddAt, demand.GroundKey.one, cells]
      · simp [Normal] at normal
      · have different : slot ≠ i := by
          intro same
          subst slot
          simp [valueAt, findCell] at lookup
        by_cases before : slot < i
        · simp [Normal, AddAt, cells, before, List.cons_subset]
          exact before
        · have after : i < slot := by scalar_tac
          simp [Normal, AddAt, cells, before, List.cons_subset]
          exact after
      · simp [Normal, AddAt, cells, List.cons_subset] at normal ⊢
        exact normal

private theorem value_unique (key : Key) (normal : Normal key) (slot a b : Usize)
    (ha : (slot, a) ∈ cells key) (hb : (slot, b) ∈ cells key) : a = b :=
  Option.some.inj <| ((valueAt_some key normal slot a).mpr ha).symm.trans
    ((valueAt_some key normal slot b).mpr hb)

theorem narrow_spec (key facts : Key) (keyNormal : Normal key) (factsNormal : Normal facts) :
    demand.narrow key facts ⦃ result => NarrowAt key facts result ⦄ := by
  unfold demand.narrow
  step with add_spec key facts.first keyNormal as ⟨intermediate, hInitial⟩
  rcases intermediate with _ | intermediate
  · obtain ⟨slot, first, second, incoming, fromFirst, different⟩ := hInitial
    exact (WP.spec_ok _).mpr
      ⟨slot, first, second, incoming, List.mem_append.mpr (Or.inl (by simp [fromFirst])), different⟩
  · obtain ⟨partialNormal, kept, source, _⟩ := hInitial
    step with add_spec intermediate facts.second partialNormal as ⟨result, final⟩
    rcases result with _ | result
    · obtain ⟨slot, first, second, fromPartial, fromSecond, different⟩ := final
      have inSecond : (slot, second) ∈ cells facts := List.mem_append.mpr (Or.inr (by simp [fromSecond]))
      rcases List.mem_append.mp (source fromPartial) with incoming | inFirst
      · exact ⟨slot, first, second, incoming, inSecond, different⟩
      · have inFacts : (slot, first) ∈ cells facts := List.mem_append.mpr (Or.inl inFirst)
        exact False.elim (different (value_unique facts factsNormal slot first second inFacts inSecond))
    · obtain ⟨resultNormal, preserved, sources, _⟩ := final
      refine ⟨resultNormal, fun _ present => preserved (kept present), ?_⟩
      intro binding present
      rcases List.mem_append.mp (sources present) with fromPartial | fromSecond
      · rcases List.mem_append.mp (source fromPartial) with incoming | inFirst
        · exact List.mem_append.mpr (Or.inl incoming)
        · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl inFirst)))
      · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr fromSecond)))

private def compact (first second : Option Cell) : Key :=
  match first with
  | none => ⟨second, none⟩
  | some _ => ⟨first, second⟩

private theorem compact_eq (first second : Option Cell) :
    demand.GroundKey.compact first second = ok (compact first second) := by
  cases first <;> rfl

private theorem cells_compact (first second : Option Cell) :
    cells (compact first second) = first.toList ++ second.toList := by
  cases first <;> simp [cells, compact]

private theorem at_port_eq (key : Key) (slot port : Usize) :
    demand.GroundKey.at_port key slot port = ok ((valueAt key slot).map (port, ·)) := by
  simp only [demand.GroundKey.at_port, get_eq, Std.bind_ok]
  cases valueAt key slot <;> rfl

private theorem mem_port (value : Option Usize) (port slot term : Usize) :
    (slot, term) ∈ (value.map (port, ·)).toList ↔ slot = port ∧ value = some term := by
  cases value with
  | none => simp
  | some stored => simp [eq_comm (a := stored)]

/-- Project caller restrictions to ports zero and one. Distinct callee
ports are still retained when both refer to one caller slot. -/
theorem into_call_spec (key : Key) (left right : Usize) (normal : Normal key) :
    demand.into_call key left right ⦃ out =>
      Normal out ∧ ∀ (slot term : Usize), (slot, term) ∈ cells out ↔
        (slot.val = 0 ∧ (left, term) ∈ cells key) ∨
        (slot.val = 1 ∧ (right, term) ∈ cells key) ⦄ := by
  simp only [demand.into_call, at_port_eq, Std.bind_ok, compact_eq, WP.spec_ok]
  refine ⟨?_, ?_⟩
  · cases valueAt key left <;> cases valueAt key right <;> simp [compact, Normal]
  · intro slot term
    rw [cells_compact, List.mem_append, mem_port, mem_port]
    rw [valueAt_some key normal left term, valueAt_some key normal right term]
    have zero : slot = 0#usize ↔ slot.val = 0 := by scalar_tac
    have one : slot = 1#usize ↔ slot.val = 1 := by scalar_tac
    rw [zero, one]

private def shifted (cell : Option Cell) (count : Usize) : Option (Option Cell) :=
  match cell with
  | none => some none
  | some (slot, term) => (slot.checked_add count).map fun outer => some (outer, term)

private theorem shifted_eq (cell : Option Cell) (count : Usize) :
    demand.GroundKey.shifted cell count = ok (shifted cell count) := by
  rcases cell with _ | ⟨slot, term⟩
  · rfl
  · change (do
      let next ← lift (slot.checked_add count)
      match next with
      | none => ok none
      | some outer => ok (some (some (outer, term)))) =
      ok ((slot.checked_add count).map fun outer => some (outer, term))
    cases slot.checked_add count <;> simp [lift, Std.bind_ok]

private theorem shifted_some (cell : Option Cell) (count : Usize) (result : Option Cell)
    (success : shifted cell count = some result) :
    (∀ slot term, (slot, term) ∈ result.toList ↔
      ∃ parent, (parent, term) ∈ cell.toList ∧ slot.val = parent.val + count.val) ∧
    (∀ old new, cell = some old → result = some new → new.1.val = old.1.val + count.val) ∧
    (cell = none ↔ result = none) := by
  rcases cell with _ | ⟨slot, term⟩
  · simp [shifted] at success
    subst result
    simp
  · have checked := Usize.checked_add_bv_spec slot count
    cases addition : slot.checked_add count with
    | none => simp [shifted, addition] at success
    | some outer =>
      simp [shifted, addition] at success
      subst result
      simp [addition] at checked
      have works : outer.val = slot.val + count.val := by scalar_tac
      refine ⟨?_, ?_, by simp⟩
      · intro actual value
        simp only [Option.toList_some, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨slot, ⟨rfl, rfl⟩, works⟩
        · rintro ⟨parent, ⟨rfl, rfl⟩, value⟩
          exact ⟨by scalar_tac, rfl⟩
      · intro old new hOld hNew
        obtain rfl := Option.some.inj hOld.symm
        obtain rfl := Option.some.inj hNew.symm
        exact works

private theorem shift_present (cell : Option Cell) (count : Usize) (result : Option Cell)
    (success : shifted cell count = some result) (outer term : Usize)
    (member : (outer, term) ∈ cell.toList) :
    ∃ body, (body, term) ∈ result.toList ∧ body.val = outer.val + count.val := by
  rcases cell with _ | ⟨slot, value⟩
  · simp at member
  · simp only [Option.toList_some, List.mem_singleton, Prod.mk.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    have checked := Usize.checked_add_bv_spec outer count
    cases added : outer.checked_add count with
    | none => simp [shifted, added] at success
    | some body =>
      simp [shifted, added] at success
      subst result
      rw [added] at checked
      exact ⟨body, by simp, checked.2.1⟩

private theorem shifted_failed (cell : Option Cell) (count : Usize)
    (failure : shifted cell count = none) :
    ∃ slot term, cell = some (slot, term) ∧ Usize.max < slot.val + count.val := by
  rcases cell with _ | ⟨slot, term⟩
  · simp [shifted] at failure
  · have checked := Usize.checked_add_bv_spec slot count
    cases addition : slot.checked_add count <;> simp [shifted, addition] at failure checked
    exact ⟨slot, term, rfl, by scalar_tac⟩

/-- Shift both cells past the hidden prefix. The absent result is an
arithmetic overflow, independent of whether the denoted demand is empty. -/
theorem into_hidden_body_records_spec (key : Key) (count : Usize) (normal : Normal key) :
    demand.into_hidden_body key count ⦃ out =>
      match out with
      | none => ∃ slot term, (slot, term) ∈ cells key ∧ Usize.max < slot.val + count.val
      | some body => Normal body ∧
          (∀ slot term, (slot, term) ∈ cells body →
            ∃ parent, (parent, term) ∈ cells key ∧ slot.val = parent.val + count.val) ∧
          (∀ parent term, (parent, term) ∈ cells key →
            ∃ slot, (slot, term) ∈ cells body ∧ slot.val = parent.val + count.val) ⦄ := by
  simp only [demand.into_hidden_body, shifted_eq, Std.bind_ok]
  cases first : shifted key.first count with
  | none =>
    simp only [WP.spec_ok]
    obtain ⟨slot, term, atFirst, overflow⟩ := shifted_failed key.first count first
    exact ⟨slot, term, List.mem_append.mpr (Or.inl (by simp [atFirst])), overflow⟩
  | some firstCell =>
    cases second : shifted key.second count with
    | none =>
      simp only [WP.spec_ok]
      obtain ⟨slot, term, atSecond, overflow⟩ := shifted_failed key.second count second
      exact ⟨slot, term, List.mem_append.mpr (Or.inr (by simp [atSecond])), overflow⟩
    | some secondCell =>
      simp only [WP.spec_ok]
      obtain ⟨specFirst, shFirst, noneFirst⟩ := shifted_some key.first count firstCell first
      obtain ⟨specSecond, shSecond, noneSecond⟩ := shifted_some key.second count secondCell second
      refine ⟨?_, ?_, ?_⟩
      · rcases key with ⟨beforeFirst, beforeSecond⟩
        cases beforeFirst <;> cases beforeSecond <;> cases firstCell <;> cases secondCell <;>
          simp_all [Normal]
      · intro slot term membership
        rcases List.mem_append.mp membership with fromFirst | fromSecond
        · obtain ⟨parent, inside, eq⟩ := (specFirst slot term).mp fromFirst
          exact ⟨parent, List.mem_append.mpr (Or.inl inside), eq⟩
        · obtain ⟨parent, inside, eq⟩ := (specSecond slot term).mp fromSecond
          exact ⟨parent, List.mem_append.mpr (Or.inr inside), eq⟩
      · intro parent term membership
        rcases List.mem_append.mp membership with inFirst | inSecond
        · obtain ⟨slot, inside, eq⟩ := shift_present key.first count firstCell first parent term inFirst
          exact ⟨slot, List.mem_append.mpr (Or.inl inside), eq⟩
        · obtain ⟨slot, inside, eq⟩ := shift_present key.second count secondCell second parent term inSecond
          exact ⟨slot, List.mem_append.mpr (Or.inr inside), eq⟩

theorem into_hidden_body_spec (key : Key) (count : Usize) (normal : Normal key) :
    demand.into_hidden_body key count ⦃ out =>
      match out with
      | none => ∃ slot term, (slot, term) ∈ cells key ∧ Usize.max < slot.val + count.val
      | some body => Normal body ∧ ∀ slot term, (slot, term) ∈ cells body ↔
          ∃ parent, (parent, term) ∈ cells key ∧ slot.val = parent.val + count.val ⦄ := by
  step with into_hidden_body_records_spec key count normal as ⟨out, record⟩
  cases out with
  | none => exact record
  | some body =>
    refine ⟨record.1, fun slot term => ⟨record.2.1 slot term, ?_⟩⟩
    rintro ⟨parent, present, eq⟩
    obtain ⟨inserted, inside, exactSlot⟩ := record.2.2 parent term present
    have same : inserted = slot := UScalar.val_eq_imp _ _ (exactSlot.trans eq.symm)
    exact same ▸ inside

private def sharedCell (key : Key) (cell : Option Cell) : Option Cell :=
  match cell with
  | none => none
  | some (slot, term) => if valueAt key slot = some term then cell else none

private theorem shared_at_eq (key : Key) (cell : Option Cell) :
    demand.GroundKey.shared_at key cell = ok (sharedCell key cell) := by
  rcases cell with _ | ⟨slot, term⟩
  · rfl
  · change (do
      let found ← demand.GroundKey.get key slot
      match found with
      | none => ok none
      | some existing => if existing = term then ok (some (slot, term)) else ok none) =
        ok (sharedCell key (some (slot, term)))
    simp only [get_eq, Std.bind_ok, sharedCell]
    cases valueAt key slot <;> simp
    split <;> simp_all

private theorem mem_shared (key : Key) (normal : Normal key) (cell : Option Cell) (b : Cell) :
    b ∈ (sharedCell key cell).toList ↔ b ∈ cell.toList ∧ b ∈ cells key := by
  rcases cell with _ | ⟨slot, term⟩
  · simp [sharedCell]
  · by_cases found : valueAt key slot = some term
    · simp only [sharedCell, found, ite_true, Option.toList_some, List.mem_singleton,
        iff_self_and]
      intro eq
      subst b
      exact (valueAt_some key normal slot term).mp found
    · simp only [sharedCell, found, ite_false, Option.toList_none, List.not_mem_nil,
        Option.toList_some, List.mem_singleton, false_iff]
      rintro ⟨rfl, witness⟩
      exact found ((valueAt_some key normal slot term).mpr witness)

private theorem compact_normal (key : Key) (normal : Normal key) (a b : Option Cell)
    (ha : a = none ∨ a = key.first) (hb : b = none ∨ b = key.second) :
    Normal (compact a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · trivial
  · cases key.second <;> trivial
  · cases key.first <;> trivial
  · rcases key with ⟨first, second⟩
    cases first <;> cases second <;> simp_all [Normal, compact]

/-- A Choice can export exactly the represented facts common to its
two live operands. -/
theorem common_spec (key other : Key) (keyNormal : Normal key) (otherNormal : Normal other) :
    demand.common key other ⦃ out =>
      Normal out ∧ ∀ b, b ∈ cells out ↔ b ∈ cells key ∧ b ∈ cells other ⦄ := by
  simp only [demand.common, shared_at_eq, Std.bind_ok, compact_eq, WP.spec_ok]
  constructor
  · apply compact_normal key keyNormal
    · cases key.first with
      | none => exact Or.inl rfl
      | some value =>
        rcases value with ⟨slot, term⟩
        simp only [sharedCell]
        split <;> simp
    · cases key.second with
      | none => exact Or.inl rfl
      | some value =>
        rcases value with ⟨slot, term⟩
        simp only [sharedCell]
        split <;> simp
  · intro b
    rw [cells_compact, List.mem_append, mem_shared other otherNormal,
      mem_shared other otherNormal]
    simp only [cells, List.mem_append]
    tauto

private def unshifted (cell : Option Cell) (count : Usize) : Option Cell :=
  match cell with
  | none => none
  | some (slot, term) => (slot.checked_sub count).map (·, term)

private theorem unshifted_eq (cell : Option Cell) (count : Usize) :
    demand.GroundKey.unshifted cell count = ok (unshifted cell count) := by
  rcases cell with _ | ⟨slot, term⟩
  · rfl
  · change (do
      let next ← lift (slot.checked_sub count)
      match next with
      | none => ok none
      | some outer => ok (some (outer, term))) =
      ok ((slot.checked_sub count).map (·, term))
    cases slot.checked_sub count <;> simp [lift, Std.bind_ok]

private theorem unshifted_mem (cell : Option Cell) (count : Usize) (slot term : Usize) :
    (slot, term) ∈ (unshifted cell count).toList ↔
      ∃ body, (body, term) ∈ cell.toList ∧ body.val = slot.val + count.val := by
  rcases cell with _ | ⟨body, value⟩
  · simp [unshifted]
  · have checked := Usize.checked_sub_bv_spec body count
    cases removed : body.checked_sub count with
    | none =>
      simp [unshifted, removed] at checked ⊢
      omega
    | some outer =>
      simp only [unshifted, removed, Option.map_some, Option.toList_some, List.mem_singleton,
        Prod.mk.injEq]
      rw [removed] at checked
      have enough : count.val ≤ body.val := checked.1
      have difference : outer.val = body.val - count.val := checked.2.1
      have works : body.val = outer.val + count.val := by omega
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨body, ⟨rfl, rfl⟩, works⟩
      · rintro ⟨previous, ⟨rfl, rfl⟩, value⟩
        exact ⟨UScalar.val_eq_imp slot outer (by omega), rfl⟩

/-- Export only the body facts on the retained side of the hidden prefix. -/
theorem out_of_hidden_body_spec (key : Key) (count : Usize) (normal : Normal key) :
    demand.out_of_hidden_body key count ⦃ out =>
      Normal out ∧ ∀ slot term, (slot, term) ∈ cells out ↔
        ∃ body, (body, term) ∈ cells key ∧ body.val = slot.val + count.val ⦄ := by
  simp only [demand.out_of_hidden_body, unshifted_eq, Std.bind_ok, compact_eq, WP.spec_ok]
  constructor
  · generalize x : unshifted key.first count = first
    generalize y : unshifted key.second count = second
    rcases first with _ | ⟨firstSlot, firstTerm⟩ <;>
      rcases second with _ | ⟨secondSlot, secondTerm⟩
    · trivial
    · trivial
    · trivial
    · have firstMem : (firstSlot, firstTerm) ∈ (unshifted key.first count).toList := by simp [x]
      have secondMem : (secondSlot, secondTerm) ∈ (unshifted key.second count).toList := by simp [y]
      obtain ⟨i, hFirst, firstShift⟩ := (unshifted_mem key.first count firstSlot firstTerm).mp firstMem
      obtain ⟨j, hSecond, secondShift⟩ := (unshifted_mem key.second count secondSlot secondTerm).mp secondMem
      have hi : key.first = some (i, firstTerm) := by simpa using hFirst
      have hj : key.second = some (j, secondTerm) := by simpa using hSecond
      simp only [Normal, hi, hj] at normal
      simp only [Normal, compact]
      scalar_tac
  · intro slot term
    rw [cells_compact, List.mem_append, unshifted_mem, unshifted_mem]
    simp only [cells, List.mem_append]
    constructor
    · rintro (⟨body, hFirst, eq⟩ | ⟨body, hSecond, eq⟩)
      · exact ⟨body, Or.inl hFirst, eq⟩
      · exact ⟨body, Or.inr hSecond, eq⟩
    · rintro ⟨body, (hFirst | hSecond), eq⟩
      · exact Or.inl ⟨body, hFirst, eq⟩
      · exact Or.inr ⟨body, hSecond, eq⟩

/-- Export the two formal port facts through a call. A refusal certifies
an aliased caller slot with incompatible ground facts. -/
theorem out_of_call_spec (key : Key) (left right : Usize) (normal : Normal key) :
    demand.out_of_call key left right ⦃ out =>
      match out with
      | none => left = right ∧ ∃ first second,
          (0#usize, first) ∈ cells key ∧ (1#usize, second) ∈ cells key ∧ first ≠ second
      | some caller => Normal caller ∧ ∀ slot term, (slot, term) ∈ cells caller ↔
          (slot = left ∧ (0#usize, term) ∈ cells key) ∨
          (slot = right ∧ (1#usize, term) ∈ cells key) ⦄ := by
  simp only [demand.out_of_call, at_port_eq, Std.bind_ok]
  let first := (valueAt key 0#usize).map (left, ·)
  let second := (valueAt key 1#usize).map (right, ·)
  let initial : Key := ⟨first, none⟩
  have initialNormal : Normal initial := by
    unfold initial
    cases first <;> trivial
  have firstPort (slot term : Usize) :
      (slot, term) ∈ cells initial ↔ slot = left ∧ (0#usize, term) ∈ cells key := by
    simp only [cells, initial, Option.toList_none, List.append_nil, first, mem_port]
    rw [← cells, valueAt_some key normal 0#usize term]
  have secondPort (slot term : Usize) :
      (slot, term) ∈ second.toList ↔ slot = right ∧ (1#usize, term) ∈ cells key := by
    simp only [second, mem_port, valueAt_some key normal]
  step with add_spec initial second initialNormal as ⟨out, post⟩
  rcases out with _ | out
  · obtain ⟨slot, a, b, one, two, clash⟩ := post
    change second = some (slot, b) at two
    have secondMem : (slot, b) ∈ second.toList := by simp [two]
    obtain ⟨haSlot, ha⟩ := (firstPort slot a).mp one
    obtain ⟨hbSlot, hb⟩ := (secondPort slot b).mp secondMem
    exact ⟨haSlot.symm.trans hbSlot, a, b, ha, hb, clash⟩
  · obtain ⟨outNormal, keep, sources, room⟩ := post
    refine ⟨outNormal, ?_⟩
    intro slot term
    rw [← firstPort, ← secondPort]
    constructor
    · intro member
      exact List.mem_append.mp (sources member)
    · rintro (inFirst | inSecond)
      · exact keep inFirst
      · exact room rfl inSecond

end RwLogVerified.RuntimeDemand
