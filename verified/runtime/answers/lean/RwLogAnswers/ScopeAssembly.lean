import RwLogAnswers.JoinAssembly

open Aeneas Aeneas.Std Result alloc.vec rwlog_answers

namespace RwLogAnswers.ScopeAssembly

open JoinAssembly (NativeView NativeDraft NativeAnswer Reserves push_spec)

abbrev Column := Usize × NativeView
abbrev Equation := NativeView × NativeView
abbrev Position := assemble.MapPosition

abbrev localView (term : Usize) : NativeView := ⟨term, 0#usize⟩

local instance : Inhabited NativeView := ⟨localView 0#usize⟩

/-- At a call boundary there are at most two source ports. The destination
columns can be reversed or coincident. A coincident column becomes an
equation in the same local scope. -/
inductive Inserted (column : Column) :
    List Column → List Equation → List Column → List Equation → Prop where
  | append (before : List Column) (eqs : List Equation) :
      Inserted column before eqs (before ++ [column]) eqs
  | front (previous : Column) (eqs : List Equation) :
      Inserted column [previous] eqs [column, previous] eqs
  | alias (previous : Column) (eqs : List Equation) (same : previous.1 = column.1) :
      Inserted column [previous] eqs [previous] (eqs ++ [(previous.2, column.2)])

def Preserved (before after : NativeDraft) : Prop :=
  after.width = before.width ∧ after.terms.constraints = before.terms.constraints

def Transported (before after : NativeDraft) (column : Column) : Prop :=
  Preserved before after ∧ Inserted column before.terms.columns.val before.equations.val
    after.terms.columns.val after.equations.val

private theorem short_zero {A : Type} {xs : List A} (empty : xs[0]? = none) : xs = [] :=
  List.length_eq_zero_iff.mp (by have := List.getElem?_eq_none_iff.mp empty; omega)

private theorem short_one {A : Type} {xs : List A} {x : A} (bound : xs.length ≤ 1)
    (first : xs[0]? = some x) : xs = [x] := by
  cases xs with
  | nil => simp at first
  | cons h t =>
    simp at first
    have emp : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
    simp [first, emp]

private theorem swapped_pair (columns : Vec Column) (a b : Column) (pair : columns.val = [a, b]) :
    core.slice.Slice.swap (Vec.deref_mut columns).1 0#usize 1#usize ⦃ swapped =>
      ((Vec.deref_mut columns).2 swapped).val = [b, a] ⦄ := by
  have h0 : (0#usize).val < (Vec.deref_mut columns).1.length := by
    change 0 < columns.val.length
    simp [pair]
  have h1 : (1#usize).val < (Vec.deref_mut columns).1.length := by
    change 1 < columns.val.length
    simp [pair]
  refine WP.spec_mono (core.slice.Slice.swap_spec _ _ _ h0 h1) ?_
  intro swapped ⟨size, zero, one, _⟩
  change swapped.val = [b, a]
  change swapped.val.length = columns.val.length at size
  change swapped.val[0]! = columns.val[1]! at zero
  change swapped.val[1]! = columns.val[0]! at one
  rw [pair] at size zero one
  have length : swapped.val.length = 2 := size
  rcases valAt : swapped.val with _ | ⟨first, ⟨⟩ | ⟨second, tail⟩⟩
  · simp [valAt] at length
  · simp [valAt] at length
  · have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      rw [valAt] at length
      simp only [List.length_cons] at length
      omega
    have hfirst : first = b := by simpa [valAt] using zero
    have hsecond : second = a := by simpa [valAt] using one
    simp [empty, hfirst, hsecond]

def TransportPost (before : NativeDraft) (destination term : Usize)
    (out : core.result.Result Unit AnswerError × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok _ => Transported before out.2 (destination, localView term)

theorem transport_column_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (destination term : Usize) :
    assemble.transport_column native draft destination term ⦃ out =>
      TransportPost draft destination term out ⦄ := by
  unfold assemble.transport_column
  simp only [rwlog_answers.«at», Std.bind_ok]
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i short
    have bound : draft.terms.columns.val.length ≤ 1 := by scalar_tac
    step with JoinSelect.read_at_spec _ draft.terms.columns.deref 0#usize as ⟨found, read⟩
    simp [Vec.deref] at read
    cases found with
    | none =>
      step with push_spec native law draft.terms.columns (destination, localView term)
        as ⟨result, columns, written⟩
      cases result with
      | Err => simp [TransportPost]
      | Ok =>
        simp only [TransportPost]
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        change Inserted _ draft.terms.columns.val draft.equations.val columns.val draft.equations.val
        rw [written]
        exact Inserted.append _ _
    | some column =>
      obtain ⟨previous, view⟩ := column
      have initial : draft.terms.columns.val = [(previous, view)] := short_one bound read.symm
      change (if destination = previous then _ else _) ⦃ out => TransportPost draft destination term out ⦄
      split
      · rename_i same
        step with push_spec native law draft.equations (view, localView term)
          as ⟨result, equations, written⟩
        cases result with
        | Err => simp [TransportPost]
        | Ok =>
          simp only [TransportPost]
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          change Inserted _ draft.terms.columns.val draft.equations.val
            draft.terms.columns.val equations.val
          rw [initial, written]
          exact Inserted.alias _ _ same.symm
      · split
        · step with push_spec native law draft.terms.columns (destination, localView term)
            as ⟨result, columns, written⟩
          cases result with
          | Err =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              TransportPost, WP.spec_ok]
          | Ok =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, Std.bind_ok]
            have pair : columns.val = [(previous, view), (destination, localView term)] := by
              rw [written, initial]; rfl
            change (do
              let swapped ← core.slice.Slice.swap (Vec.deref_mut columns).1 0#usize 1#usize
              ok ((.Ok () : core.result.Result Unit AnswerError),
                { draft with terms := { draft.terms with columns := (Vec.deref_mut columns).2 swapped } }))
                  ⦃ out => TransportPost draft destination term out ⦄
            step with swapped_pair columns (previous, view) (destination, localView term)
              pair as ⟨swapped, ordered⟩
            simp only [TransportPost]
            refine ⟨⟨rfl, rfl⟩, ?_⟩
            change Inserted _ draft.terms.columns.val draft.equations.val
              (((Vec.deref_mut columns).2 swapped).val) draft.equations.val
            rw [initial, ordered]
            exact Inserted.front _ _
        · step with push_spec native law draft.terms.columns (destination, localView term)
            as ⟨result, columns, written⟩
          cases result with
          | Err => simp [TransportPost]
          | Ok =>
            simp only [TransportPost]
            refine ⟨⟨rfl, rfl⟩, ?_⟩
            change Inserted _ draft.terms.columns.val draft.equations.val columns.val draft.equations.val
            rw [written]
            exact Inserted.append _ _

def destination (route : assemble.PortMap) (slot : Nat) : Option Nat :=
  match route with
  | .Hide count => projectedSlot slot count.val
  | .Transport left right => routing slot left.val right.val

def ColumnTransfer (route : assemble.PortMap) (slot term : Usize)
    (before after : NativeDraft) : Prop :=
  match destination route slot.val with
  | none => after = before
  | some target => ∃ kept : Usize, kept.val = target ∧
    match route with
    | .Hide _ => Preserved before after ∧ after.equations = before.equations ∧
        after.terms.columns.val = before.terms.columns.val ++ [(kept, localView term)]
    | .Transport _ _ => Transported before after (kept, localView term)

inductive Mapped (row : NativeAnswer) (route : assemble.PortMap) (before : Position)
    (draft : NativeDraft) : Bool → Position → NativeDraft → Prop where
  | column (slot term : Usize) (after : Position) (updated : NativeDraft)
      (read : row.columns.val[before.column.val]? = some (slot, term))
      (next : after.column.val = before.column.val + 1)
      (retained : after.constraint = before.constraint)
      (written : ColumnTransfer route slot term draft updated) :
      Mapped row route before draft false after updated
  | constraint (term : Usize) (after : Position) (updated : NativeDraft)
      (exhausted : row.columns.val[before.column.val]? = none)
      (read : row.constraints.val[before.constraint.val]? = some term)
      (retained : after.column = before.column)
      (next : after.constraint.val = before.constraint.val + 1)
      (width : updated.width = draft.width)
      (columns : updated.terms.columns = draft.terms.columns)
      (equations : updated.equations = draft.equations)
      (written : updated.terms.constraints.val = draft.terms.constraints.val ++ [localView term]) :
      Mapped row route before draft false after updated
  | done (cols : row.columns.val[before.column.val]? = none)
      (constraints : row.constraints.val[before.constraint.val]? = none) :
      Mapped row route before draft true before draft

def MapPost (row : NativeAnswer) (route : assemble.PortMap) (before : Position) (draft : NativeDraft)
    (out : core.result.Result Bool AnswerError × Position × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok complete => Mapped row route before draft complete out.2.1 out.2.2

theorem map_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (row : NativeAnswer) (route : assemble.PortMap) (before : Position) (draft : NativeDraft) :
    assemble.map native row route before draft ⦃ out => MapPost row route before draft out ⦄ := by
  unfold assemble.map
  step with JoinSelect.read_at_spec _ row.columns.deref before.column as ⟨column, readCol⟩
  simp [Vec.deref] at readCol
  cases column with
  | none =>
    step with JoinSelect.read_at_spec _ row.constraints.deref before.constraint as ⟨guard, readGuard⟩
    simp [Vec.deref] at readGuard
    cases guard with
    | none => exact (WP.spec_ok _).mpr (Mapped.done readCol.symm readGuard.symm)
    | some condition =>
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.constraints (localView condition)
        as ⟨result, guards, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, MapPost]
      | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have room := (List.getElem?_eq_some_iff.mp readGuard.symm).1
        step with Usize.add_spec (x := before.constraint) (y := 1#usize) (by scalar_tac)
          as ⟨index, advanced⟩
        simp only [MapPost]
        exact Mapped.constraint _ _ _ readCol.symm readGuard.symm rfl advanced rfl rfl rfl written
  | some column =>
    obtain ⟨slot, term⟩ := column
    have room := (List.getElem?_eq_some_iff.mp readCol.symm).1
    cases route with
    | Hide count =>
      step with hide_spec slot count as ⟨mapped, sent⟩
      change mapped.map UScalar.val = destination (.Hide count) slot.val at sent
      cases mapped with
      | none =>
        step with Usize.add_spec (x := before.column) (y := 1#usize) (by scalar_tac)
          as ⟨index, advanced⟩
        simp only [MapPost]
        apply Mapped.column slot term {before with column := index} draft readCol.symm advanced rfl
        unfold ColumnTransfer
        rw [← sent]
        rfl
      | some kept =>
        simp only [rwlog_answers.«at», Std.bind_ok]
        step with push_spec native law draft.terms.columns (kept, localView term)
          as ⟨result, columns, written⟩
        cases result with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, MapPost]
        | Ok =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          step with Usize.add_spec (x := before.column) (y := 1#usize) (by scalar_tac)
            as ⟨index, advanced⟩
          simp only [MapPost]
          refine Mapped.column _ _ _ _ readCol.symm advanced ?_ ?_
          · rfl
          · unfold ColumnTransfer
            rw [← sent]
            exact ⟨kept, rfl, ⟨rfl, rfl⟩, rfl, written⟩
    | Transport left right =>
      step with transport_spec slot left right as ⟨mapped, sent⟩
      change mapped.map UScalar.val = destination (.Transport left right) slot.val at sent
      cases mapped with
      | none =>
        step with Usize.add_spec (x := before.column) (y := 1#usize) (by scalar_tac)
          as ⟨index, advanced⟩
        simp only [MapPost]
        apply Mapped.column slot term {before with column := index} draft readCol.symm advanced rfl
        unfold ColumnTransfer
        rw [← sent]
        rfl
      | some kept =>
        step with transport_column_spec native law draft kept term as ⟨result, updated, written⟩
        cases result with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, MapPost]
        | Ok =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          step with Usize.add_spec (x := before.column) (y := 1#usize) (by scalar_tac)
            as ⟨index, advanced⟩
          simp only [MapPost]
          refine Mapped.column _ _ _ _ readCol.symm advanced ?_ ?_
          · rfl
          · unfold ColumnTransfer
            rw [← sent]
            exact ⟨kept, rfl, written⟩


def remaining (row : NativeAnswer) (position : Position) : Nat :=
  row.columns.val.length - position.column.val + (row.constraints.val.length - position.constraint.val)

theorem Mapped.progress {row : NativeAnswer} {route : assemble.PortMap} {draft afterDraft : NativeDraft}
    {before after : Position} {finished : Bool} (mapped : Mapped row route before draft finished after afterDraft) :
    if finished then remaining row after = 0 else remaining row after + 1 = remaining row before := by
  cases mapped with
  | column slot term after updated read next kept wrote =>
    have inBounds := (List.getElem?_eq_some_iff.mp read).1
    simp only [Bool.false_eq_true, ite_false, remaining, next, kept]
    omega
  | constraint term after updated exhausted read kept next width cols eqs wrote =>
    have inBounds := (List.getElem?_eq_some_iff.mp read).1
    simp only [Bool.false_eq_true, ite_false, remaining, next, kept]
    omega
  | done cols guards =>
    have columnsDone := List.getElem?_eq_none_iff.mp cols
    have guardsDone := List.getElem?_eq_none_iff.mp guards
    simp only [ite_true, remaining]
    omega

/-- Each successful native step consumes exactly one row item or reports
that both retained prefixes are exhausted. -/
theorem map_progress {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (row : NativeAnswer) (route : assemble.PortMap) (position : Position) (draft : NativeDraft) :
    assemble.map native row route position draft ⦃ out => MapPost row route position draft out ∧
      match out.1 with
      | .Err _ => True
      | .Ok true => remaining row out.2.1 = 0
      | .Ok false => remaining row out.2.1 + 1 = remaining row position ⦄ := by
  refine WP.spec_mono (map_spec native law row route position draft) ?_
  rintro ⟨result, after, updated⟩ mapped
  refine ⟨mapped, ?_⟩
  cases result with
  | Err => trivial
  | Ok done =>
    change Mapped row route position draft done after updated at mapped
    cases done <;> exact mapped.progress

open RwLog (Pat Eqns Sorts)

abbrev decode (term : NativeView → Pat) := JoinAssembly.decodedDraft term

def Requirements (draft : RwLogAnswers.Draft) (witness external : Assignment) : Prop :=
  draft.equations.Unifies witness ∧ ColumnsAt draft.toRow.columns witness external

def Requested (route : assemble.PortMap) (term : NativeView → Pat)
    (src : NativeColumn) : List RwLogAnswers.Column :=
  ((destination route src.1.val).map fun slot => (slot, term (localView src.2))).toList

def requested (route : assemble.PortMap) (term : NativeView → Pat)
    (cols : List NativeColumn) : List RwLogAnswers.Column :=
  cols.flatMap (Requested route term)

private theorem columns_append (left right : List RwLogAnswers.Column) (witness external : Assignment) :
    ColumnsAt (left ++ right) witness external ↔
      ColumnsAt left witness external ∧ ColumnsAt right witness external := by
  simp only [ColumnsAt, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun ⟨l, r⟩ c hc => hc.elim (l c) (r c)⟩

private theorem unifies_append (left right : Eqns Nat) (witness : Assignment) :
    (left ++ right).Unifies witness ↔ left.Unifies witness ∧ right.Unifies witness := by
  simp only [Eqns.Unifies, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun ⟨l, r⟩ c hc => hc.elim (l c) (r c)⟩

private theorem columns_single (column : RwLogAnswers.Column) (witness external : Assignment) :
    ColumnsAt [column] witness external ↔ column.2.bind witness = external column.1 := by
  simp [ColumnsAt]

private theorem unifies_single (pair : Pat × Pat) (witness : Assignment) :
    Eqns.Unifies witness [pair] ↔ pair.1.bind witness = pair.2.bind witness := by
  simp [Eqns.Unifies]

private theorem inserted_exact {column : Column} {before after : List Column} {eqs newEqs : List Equation}
    (step : Inserted column before eqs after newEqs) (term : NativeView → Pat)
    (witness external : Assignment) :
    Eqns.Unifies witness (newEqs.map fun (l, r) => (term l, term r)) ∧
      ColumnsAt (after.map fun (slot, handle) => (slot.val, term handle)) witness external ↔
    (Eqns.Unifies witness (eqs.map fun (l, r) => (term l, term r)) ∧
      ColumnsAt (before.map fun (slot, handle) => (slot.val, term handle)) witness external) ∧
      (term column.2).bind witness = external column.1.val := by
  cases step with
  | append =>
    simp only [List.map_append, List.map_cons, List.map_nil, columns_append, columns_single]
    tauto
  | front =>
    change _ ∧ ColumnsAt (_ :: [_]) _ _ ↔ _
    rw [show _ :: [_] = [_] ++ [_] from rfl, columns_append]
    simp only [List.map_cons, List.map_nil, columns_single]
    tauto
  | «alias» previous eqs same =>
    simp only [List.map_append, List.map_cons, List.map_nil, unifies_append, unifies_single, columns_single]
    rw [same]
    constructor
    · rintro ⟨⟨matched, agrees⟩, visible⟩
      exact ⟨⟨matched, visible⟩, agrees.symm.trans visible⟩
    · rintro ⟨⟨matched, visible⟩, original⟩
      exact ⟨⟨matched, visible.trans original.symm⟩, visible⟩

theorem ColumnTransfer.exact {route : assemble.PortMap} {slot original : Usize} {before after : NativeDraft}
    (step : ColumnTransfer route slot original before after) (term : NativeView → Pat)
    (witness external : Assignment) :
    Preserved before after ∧
      (Requirements (decode term after) witness external ↔
        Requirements (decode term before) witness external ∧
          ColumnsAt (Requested route term (slot, original)) witness external) := by
  unfold ColumnTransfer at step
  split at step
  · rename_i hidden
    subst after
    simp [Preserved, Requested, hidden, ColumnsAt]
  · rename_i target selected
    obtain ⟨kept, exactSlot, written⟩ := step
    have visible : ColumnsAt (Requested route term (slot, original)) witness external ↔
        (term (localView original)).bind witness = external kept.val := by
      simp [Requested, selected, exactSlot, ColumnsAt]
    rw [visible]
    cases route with
    | Hide count =>
      obtain ⟨unchanged, eqs, cols⟩ := written
      refine ⟨unchanged, ?_⟩
      unfold Requirements
      simp only [JoinAssembly.decodedDraft, eqs, cols, List.map_append, List.map_cons, List.map_nil,
        columns_append, columns_single]
      tauto
    | Transport left right =>
      exact ⟨written.1, inserted_exact written.2 term witness external⟩

/-- Each edge executes the live cursor with the same retained input row. -/
inductive Compiled {Space : Type} (native : assemble.Reserve Space) (row : NativeAnswer)
    (route : assemble.PortMap) : Position → NativeDraft → NativeDraft → Prop where
  | done {before after : Position} {draft final : NativeDraft} :
      assemble.map native row route before draft = .ok (.Ok true, after, final) →
      Compiled native row route before draft final
  | next {before after : Position} {draft updated final : NativeDraft} :
      assemble.map native row route before draft = .ok (.Ok false, after, updated) →
      Compiled native row route after updated final →
      Compiled native row route before draft final

private theorem drop_read {T : Type} {items : List T} {index : Nat} {item : T}
    (read : items[index]? = some item) : items.drop index = item :: items.drop (index + 1) := by
  obtain ⟨inside, atItem⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons inside, atItem]

private theorem drop_empty {T : Type} {items : List T} {index : Nat} (read : items[index]? = none) :
    items.drop index = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp read)

/-- A completed scope transfer keeps the input guard suffix in order and
imposes exactly the redirected columns, including aliased ports. -/
theorem Compiled.exact {Space : Type} {native : assemble.Reserve Space} (law : Reserves native)
    {row : NativeAnswer} {route : assemble.PortMap} {position : Position} {draft final : NativeDraft}
    (finished : Compiled native row route position draft final) (term : NativeView → Pat)
    (witness external : Assignment) :
    final.width = draft.width ∧
      final.terms.constraints.val = draft.terms.constraints.val ++
        (row.constraints.val.drop position.constraint.val).map localView ∧
      (Requirements (decode term final) witness external ↔
        Requirements (decode term draft) witness external ∧
          ColumnsAt (requested route term (row.columns.val.drop position.column.val)) witness external) := by
  induction finished with
  | @done before after draft final ran =>
    have checked := map_spec native law row route before draft
    rw [ran, WP.spec_ok] at checked
    change Mapped row route before draft true after final at checked
    cases checked with
    | done cols guards =>
      simp [drop_empty cols, drop_empty guards, requested, ColumnsAt]
  | @next before after draft updated final ran rest ih =>
    have checked := map_spec native law row route before draft
    rw [ran, WP.spec_ok] at checked
    change Mapped row route before draft false after updated at checked
    obtain ⟨width, guards, meaning⟩ := ih
    cases checked with
    | column slot original after updated read next retained wrote =>
      obtain ⟨⟨same, preserved⟩, exactStep⟩ := wrote.exact term witness external
      refine ⟨width.trans same, by rw [guards, preserved, retained], ?_⟩
      rw [drop_read read, requested, List.flatMap_cons, columns_append, meaning, exactStep, next]
      tauto
    | constraint guard after updated exhausted read retained next same columns equations wrote =>
      refine ⟨width.trans same, ?_, ?_⟩
      · rw [guards, wrote, next, drop_read read, List.map_cons, List.append_assoc]
        rfl
      · simpa [Requirements, JoinAssembly.decodedDraft, retained, columns, equations] using meaning


def inputRow (row : NativeAnswer) (term : NativeView → Pat) : RwLogAnswers.Row :=
  ⟨row.columns.val.map fun (slot, handle) => (slot.val, term (localView handle)),
    row.constraints.val.map fun handle => term (localView handle)⟩

private theorem requested_redirect (route : assemble.PortMap) (term : NativeView → Pat)
    (cols : List NativeColumn) :
    requested route term cols =
      (cols.map fun (slot, handle) => (slot.val, term (localView handle))).filterMap
        (fun (slot, pat) => (destination route slot).map fun target => (target, pat)) := by
  induction cols with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨slot, handle⟩ := head
    simp only [requested, List.flatMap_cons, List.map_cons, List.filterMap_cons]
    change _ ++ requested route term rest = _
    rw [ih]
    cases h : destination route slot.val <;> simp [Requested, h]

def firstPosition : Position := ⟨0#usize, 0#usize⟩

/-- The live cursor's output denotes existential projection or call-port
transport, using the original guard list and the original local witnesses. -/
theorem Compiled.decoded_exact {Space : Type} {native : assemble.Reserve Space} (law : Reserves native)
    {row : NativeAnswer} {route : assemble.PortMap} {draft final : NativeDraft}
    (compiled : Compiled native row route firstPosition draft final)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (term : NativeView → Pat) (interpretation : RwLog.Interp) (external : Assignment) :
    (decode term final).ValidInterp interpretation external ↔
      ((inputRow row term).redirect (destination route)).ValidInterp interpretation external := by
  unfold RwLogAnswers.Draft.ValidInterp RwLogAnswers.Row.ValidInterp
  apply exists_congr
  intro witness
  obtain ⟨_, retained, exactColumns⟩ := compiled.exact law term witness external
  rw [show firstPosition.constraint.val = 0 from rfl, List.drop_zero, empty.2.2, List.nil_append] at retained
  have guards : (decode term final).toRow.constraints =
      ((inputRow row term).redirect (destination route)).constraints := by
    simp [JoinAssembly.decodedDraft, retained, inputRow, Row.redirect, List.map_map, Function.comp_def]
  have cols : Requirements (decode term final) witness external ↔
      ColumnsAt ((inputRow row term).redirect (destination route)).columns witness external := by
    rw [exactColumns, show (firstPosition.column.val) = 0 from rfl, List.drop_zero, requested_redirect]
    simp [Requirements, JoinAssembly.decodedDraft, empty.1, empty.2.1, Eqns.Unifies, ColumnsAt,
      inputRow, Row.redirect]
  rw [Row.ValidAtInterp, ← and_assoc]
  change (Requirements (decode term final) witness external ∧
    ConstraintsAtInterp interpretation (decode term final).toRow.constraints witness) ↔ _
  rw [cols, guards]
  rfl

def TransferMeaningInterp (interpretation : RwLog.Interp) (route : assemble.PortMap) (original : RwLogAnswers.Row)
    (external : Assignment) : Prop :=
  match route with
  | .Hide count => ∃ input, original.ValidInterp interpretation input ∧ ∀ i, input (i + count.val) = external i
  | .Transport left right =>
      ∃ input, original.ValidInterp interpretation input ∧ input 0 = external left.val ∧ input 1 = external right.val

abbrev TransferMeaning (sorts : Sorts) := TransferMeaningInterp sorts.interp

/-- After the common Rust matcher and readback finish, observing the output
is exactly the corresponding source-level operation on the captured row. -/
theorem ready_map {Space S Reg M R Native : Type}
    {storage : assemble.Reserve Space} (reserves : Reserves storage)
    {row : NativeAnswer} {route : assemble.PortMap} {draft ready : NativeDraft}
    (compiled : Compiled storage row route firstPosition draft ready)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (term : NativeView → Pat) (functional : ColumnFunctional (inputRow row term).columns)
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (interpretation : RwLog.Interp) (law : SolveFlow.SolverAtInterp native model interpretation)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decode term ready) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        SolveFlow.ObservesInterp model interpretation after value external ↔
          TransferMeaningInterp interpretation route (inputRow row term) external ⦄ := by
  apply SolveFlow.ready_observes_interp native model interpretation _ law began run
  intro external
  rw [compiled.decoded_exact reserves empty term interpretation external]
  cases route with
  | Hide count => exact hide_exact_interp interpretation (inputRow row term) count.val functional external
  | Transport left right =>
    exact call_exact_interp interpretation (inputRow row term) left.val right.val functional external

end RwLogAnswers.ScopeAssembly
