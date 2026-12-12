import RwLogAnswers.ReadbackFlow
import RwLogVerified.Runtime.Term.Views
import RwLogAnswers.JobReadback

/-! The live row cursor holds one column or constraint through a suspended
reification. It never advances past an unwritten term. -/

namespace RwLogAnswers.RowReadback

open Aeneas Aeneas.Std Result rwlog_answers
open RwLogVerified.Runtime.Term (slice_get_list)
open ReadbackFlow (IfOk)
open readback (RowCursor RowItem Destination)

def ReadAt {K : Type} (columns : List (Usize × K)) (constraints : List K)
    (cursor : RowCursor) (result : Option (RowItem K)) : Prop :=
  match columns[cursor.column.val]? with
  | some (slot, root) =>
    ∃ item, result = some item ∧ item.root = root ∧ item.destination = .Column slot ∧
      item.after.column.val = cursor.column.val + 1 ∧ item.after.constraint = cursor.constraint
  | none =>
    match constraints[cursor.constraint.val]? with
    | some root =>
      ∃ item, result = some item ∧ item.root = root ∧ item.destination = .Constraint ∧
        item.after.column = cursor.column ∧ item.after.constraint.val = cursor.constraint.val + 1
    | none => result = none

theorem next_root_spec {K : Type} (copy : core.marker.Copy K) (columns : Slice (Usize × K))
    (constraints : Slice K) (cursor : RowCursor) :
    readback.next_root copy columns constraints cursor ⦃ read =>
      ReadAt columns.val constraints.val cursor read ⦄ := by
  unfold readback.next_root
  simp only [slice_get_list, bind_ok]
  cases column : columns.val[cursor.column.val]? with
  | none =>
    cases constraint : constraints.val[cursor.constraint.val]? with
    | none => simp [ReadAt, column, constraint, WP.spec_ok]
    | some root =>
      have inside := (List.getElem?_eq_some_iff.mp constraint).1
      step with Usize.add_spec (x := cursor.constraint) (y := 1#usize) (by scalar_tac) as ⟨after, advanced⟩
      simp only [ReadAt, column, constraint]
      exact ⟨_, rfl, rfl, rfl, rfl, advanced⟩
  | some pair =>
    obtain ⟨slot, root⟩ := pair
    have inside := (List.getElem?_eq_some_iff.mp column).1
    step with Usize.add_spec (x := cursor.column) (y := 1#usize) (by scalar_tac) as ⟨after, advanced⟩
    simp only [ReadAt, column]
    exact ⟨_, rfl, rfl, rfl, advanced, rfl⟩

def remainingRoots (columns constraints : Nat) (cursor : RowCursor) : Nat :=
  columns - cursor.column.val + (constraints - cursor.constraint.val)

theorem next_root_progress_spec {K : Type} (copy : core.marker.Copy K) (columns : Slice (Usize × K))
    (constraints : Slice K) (cursor : RowCursor) :
    readback.next_root copy columns constraints cursor ⦃ out =>
      match out with
      | none => remainingRoots columns.val.length constraints.val.length cursor = 0
      | some item => remainingRoots columns.val.length constraints.val.length item.after + 1 =
          remainingRoots columns.val.length constraints.val.length cursor ⦄ := by
  apply WP.spec_mono (next_root_spec copy columns constraints cursor)
  intro out read
  unfold ReadAt at read
  cases selected : columns.val[cursor.column.val]? with
  | none =>
    cases stored : constraints.val[cursor.constraint.val]? with
    | none =>
      simp only [selected, stored] at read
      subst out
      have columnsDone := List.getElem?_eq_none_iff.mp selected
      have constraintsDone := List.getElem?_eq_none_iff.mp stored
      unfold remainingRoots
      omega
    | some root =>
      simp only [selected, stored] at read
      obtain ⟨item, rfl, _, _, sameColumn, nextConstraint⟩ := read
      have unread := (List.getElem?_eq_some_iff.mp stored).1
      simp only [remainingRoots, sameColumn, nextConstraint]
      omega
  | some pair =>
    obtain ⟨slot, root⟩ := pair
    simp only [selected] at read
    obtain ⟨item, rfl, _, _, nextColumn, sameConstraint⟩ := read
    have unread := (List.getElem?_eq_some_iff.mp selected).1
    simp only [remainingRoots, nextColumn, sameConstraint]
    omega

structure Recorded where
  columns : List (Usize × Usize)
  constraints : List Usize
  visibleWidth : Nat

def nativeRecorded (row : rwlog_answers.Answer) : Recorded :=
  ⟨row.columns.val, row.constraints.val, row.visible_width.val⟩

def WriteAt (dest : Destination) (value : Usize) (width : Nat) (before after : Recorded) : Prop :=
  match dest with
  | .Column slot =>
    after.columns = before.columns ++ [(slot, value)] ∧
      after.constraints = before.constraints ∧ after.visibleWidth = width
  | .Constraint =>
    after.columns = before.columns ∧ after.visibleWidth = before.visibleWidth ∧
      after.constraints = before.constraints ++ if value ∈ before.constraints then [] else [value]

structure SinkAt {K S Row : Type} (native : readback.RowSink S K Row) (recorded : S → Recorded)
    (width : S → Nat) (reified : S → K → Usize → Prop) (payload : Row → Recorded × Nat)
    (live : S → Prop) : Prop where
  reify : ∀ state root, live state → native.reify state root ⦃ (result, next) =>
    IfOk result fun value => live next ∧ recorded next = recorded state ∧ width state ≤ width next ∧
      ∀ term, value = some term → reified next root term ⦄
  column : ∀ state slot term, live state → native.column state slot term ⦃ (result, next) =>
    IfOk result fun _ => live next ∧ width next = width state ∧
      WriteAt (.Column slot) term (width state) (recorded state) (recorded next) ⦄
  constraint : ∀ state term, live state → native.constraint state term ⦃ (result, next) =>
    IfOk result fun _ => live next ∧ width next = width state ∧
      WriteAt .Constraint term (width state) (recorded state) (recorded next) ⦄
  finish : ∀ state, live state → native.finish state ⦃ out => payload out.1 = (recorded state, width state) ⦄

def ServiceAt {K S Row : Type} (recorded : S → Recorded) (width : S → Nat)
    (reified : S → K → Usize → Prop) (payload : Row → Recorded × Nat)
    (reify : S → K → Result (core.result.Result (Option Usize) AnswerError × S))
    (columns : List (Usize × K)) (constraints : List K) (sink : S)
    (cursor : RowCursor) (out : core.result.Result (Option Row) AnswerError × S × RowCursor) : Prop :=
  match out.1 with
  | .Err _ => out.2.2 = cursor
  | .Ok (some row) => ReadAt columns constraints cursor none ∧
      out.2.2 = cursor ∧ payload row = (recorded sink, width sink)
  | .Ok none => width sink ≤ width out.2.1 ∧ (
    (out.2.2 = cursor ∧ recorded out.2.1 = recorded sink ∧
      ∃ item, ReadAt columns constraints cursor (some item) ∧
        reify sink item.root = .ok (.Ok none, out.2.1)) ∨
      ∃ item value resolved, ReadAt columns constraints cursor (some item) ∧ out.2.2 = item.after ∧
        reified resolved item.root value ∧ recorded resolved = recorded sink ∧
        width resolved = width out.2.1 ∧
        WriteAt item.destination value (width resolved) (recorded sink) (recorded out.2.1) ∧
        remainingRoots columns.length constraints.length item.after + 1 =
          remainingRoots columns.length constraints.length cursor)

/-- The extracted row driver reads its exact next root, writes its decoded
handle at the selected destination, and retains its cursor across a pause.
A final answer is produced only after every input root has been consumed. -/
theorem service_row_spec {K S Row : Type} (copy : core.marker.Copy K)
    (native : readback.RowSink S K Row) (recorded : S → Recorded) (width : S → Nat)
    (reified : S → K → Usize → Prop) (payload : Row → Recorded × Nat)
    (live : S → Prop) (laws : SinkAt native recorded width reified payload live) (columns : Slice (Usize × K))
    (constraints : Slice K) (sink : S) (cursor : RowCursor) (valid : live sink) :
    readback.service_row copy native sink columns constraints cursor ⦃ out =>
      ServiceAt recorded width reified payload native.reify columns.val constraints.val sink cursor out ∧
        (out.1 = .Ok none → live out.2.1) ⦄ := by
  unfold readback.service_row
  step with WP.spec_and (next_root_spec copy columns constraints cursor)
    (next_root_progress_spec copy columns constraints cursor) as ⟨next, read, moved⟩
  cases next with
  | none =>
    step with laws.finish sink valid as ⟨row, updated, copied⟩
    exact ⟨⟨read, rfl, copied⟩, fun impossible => by cases impossible⟩
  | some item =>
    have observed := laws.reify sink item.root valid
    have returned : native.reify sink item.root ⦃ out => native.reify sink item.root = .ok out ⦄ := by
      cases run : native.reify sink item.root using Result.cases with
      | ret out => exact (WP.spec_ok _).mpr rfl
      | vis effect next => exact ((WP.spec_vis _ _).mp (run ▸ observed)).elim
      | div => exact (WP.spec_div.mp (run ▸ observed)).elim
    step with WP.spec_and observed returned as ⟨outcome, resolved, h, ran⟩
    cases outcome with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ServiceAt, WP.spec_ok]
    | Ok memo =>
      obtain ⟨active, framed, grows, reads⟩ := h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases memo with
      | none =>
        exact (WP.spec_ok _).mpr ⟨⟨grows, Or.inl ⟨rfl, framed, item, read, ran⟩⟩, fun _ => active⟩
      | some term =>
        have relates := reads term rfl
        cases dest : item.destination with
        | Constraint =>
          step with laws.constraint resolved term active as ⟨outcome, updated, committed⟩
          cases outcome with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ServiceAt, WP.spec_ok]
          | Ok complete =>
            simp only [bind_ok, WP.spec_ok, ServiceAt]
            refine ⟨⟨committed.2.1.symm ▸ grows,
              Or.inr ⟨item, term, resolved, read, rfl, relates, framed, committed.2.1.symm, ?_, moved⟩⟩,
              fun _ => committed.1⟩
            simpa only [dest, ← framed] using committed.2.2
        | Column slot =>
          step with laws.column resolved slot term active as ⟨outcome, updated, committed⟩
          cases outcome with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ServiceAt, WP.spec_ok]
          | Ok complete =>
            simp only [bind_ok, WP.spec_ok, ServiceAt]
            refine ⟨⟨committed.2.1.symm ▸ grows,
              Or.inr ⟨item, term, resolved, read, rfl, relates, framed, committed.2.1.symm, ?_, moved⟩⟩,
              fun _ => committed.1⟩
            simpa only [dest, ← framed] using committed.2.2

/-- Row output contains the readback of the consumed prefixes. Columns
preserve order and slot identity. Constraints may reuse a retained handle. -/
structure PrefixAt {K : Type} (reifies : K → Usize → Prop) (columns : List (Usize × K))
    (constraints : List K) (cursor : RowCursor) (row : Recorded) : Prop where
  columnBound : cursor.column.val ≤ columns.length
  constraintBound : cursor.constraint.val ≤ constraints.length
  columns : List.Forall₂ (fun source output => source.1 = output.1 ∧ reifies source.2 output.2)
    (columns.take cursor.column.val) row.columns
  constraints : ∃ handles, List.Forall₂ reifies (constraints.take cursor.constraint.val) handles ∧
    ∀ term, term ∈ row.constraints ↔ term ∈ handles

theorem PrefixAt.advance {K : Type} {reifies : K → Usize → Prop} {columns : List (Usize × K)}
    {constraints : List K} {cursor : RowCursor} {before after : Recorded} {item : RowItem K}
    {width : Nat} {value : Usize} (previous : PrefixAt reifies columns constraints cursor before)
    (ordered : ReadAt columns constraints cursor (some item))
    (root : reifies item.root value) (written : WriteAt item.destination value width before after) :
    PrefixAt reifies columns constraints item.after after := by
  unfold ReadAt at ordered
  cases column : columns[cursor.column.val]? with
  | some pair =>
    obtain ⟨slot, source⟩ := pair
    simp only [column] at ordered
    obtain ⟨actual, same, selected, dest, advanced, still⟩ := ordered
    have sameItem := Option.some.inj same
    subst actual
    have inside := (List.getElem?_eq_some_iff.mp column).1
    have split : columns.take item.after.column.val = columns.take cursor.column.val ++ [(slot, source)] := by
      rw [advanced, List.take_succ_eq_append_getElem inside, (List.getElem?_eq_some_iff.mp column).2]
    rw [dest] at written
    obtain ⟨kept, constraintsEq, _⟩ := written
    refine ⟨by omega, by simpa [still] using previous.constraintBound, ?_, ?_⟩
    · rw [split, kept]
      exact List.rel_append previous.columns (.cons ⟨rfl, selected ▸ root⟩ .nil)
    · simpa [still, constraintsEq] using previous.constraints
  | none =>
    cases constraint : constraints[cursor.constraint.val]? with
    | none => simp [column, constraint] at ordered
    | some source =>
      simp only [column, constraint] at ordered
      obtain ⟨actual, same, selected, dest, still, advanced⟩ := ordered
      have sameItem := Option.some.inj same
      subst actual
      have inside := (List.getElem?_eq_some_iff.mp constraint).1
      have split : constraints.take item.after.constraint.val = constraints.take cursor.constraint.val ++ [source] := by
        rw [advanced, List.take_succ_eq_append_getElem inside, (List.getElem?_eq_some_iff.mp constraint).2]
      rw [dest] at written
      obtain ⟨columnsEq, _, kept⟩ := written
      obtain ⟨handles, reads, members⟩ := previous.constraints
      refine ⟨by simpa [still] using previous.columnBound, by omega,
        by simpa [columnsEq, still] using previous.columns, handles ++ [value], ?_, ?_⟩
      · rw [split]
        exact List.rel_append reads (.cons (selected ▸ root) .nil)
      · intro term
        rw [kept]
        by_cases already : value ∈ before.constraints
        · have old := (members value).mp already
          simp only [already, ite_true, List.append_nil, List.mem_append, List.mem_singleton]
          rw [members]
          exact ⟨Or.inl, fun found => found.elim id (fun equal => equal ▸ old)⟩
        · simp only [already, ite_false, List.mem_append, List.mem_singleton, members]

theorem PrefixAt.finish {K : Type} {reifies : K → Usize → Prop} {columns : List (Usize × K)}
    {constraints : List K} {cursor : RowCursor} {row : Recorded}
    (previous : PrefixAt reifies columns constraints cursor row) (done : ReadAt columns constraints cursor none) :
    List.Forall₂ (fun source output => source.1 = output.1 ∧ reifies source.2 output.2) columns row.columns ∧
      ∃ handles, List.Forall₂ reifies constraints handles ∧ ∀ term, term ∈ row.constraints ↔ term ∈ handles := by
  unfold ReadAt at done
  cases column : columns[cursor.column.val]? with
  | some pair =>
    obtain ⟨slot, root⟩ := pair
    simp [column] at done
  | none =>
    cases constraint : constraints[cursor.constraint.val]? with
    | some root => simp [column, constraint] at done
    | none =>
      have allColumns := List.getElem?_eq_none_iff.mp column
      have allConstraints := List.getElem?_eq_none_iff.mp constraint
      exact ⟨by simpa [List.take_of_length_le allColumns] using previous.columns,
        by simpa [List.take_of_length_le allConstraints] using previous.constraints⟩

/-- At an actual row-driver pause the output remains a prefix. A ready
row covers all source columns and all constraint roots including duplicates. -/
theorem service_row_prefix_spec {K S Row : Type} (copy : core.marker.Copy K)
    (native : readback.RowSink S K Row) (recorded : S → Recorded) (width : S → Nat)
    (reified : S → K → Usize → Prop) (payload : Row → Recorded × Nat)
    (live : S → Prop) (laws : SinkAt native recorded width reified payload live) (columns : Slice (Usize × K))
    (constraints : Slice K) (sink : S) (cursor : RowCursor) (valid : live sink)
    (meaning : K → Usize → Prop) (exactMeaning : ∀ state root value, reified state root value → meaning root value)
    (previous : PrefixAt meaning columns.val constraints.val cursor (recorded sink)) :
    readback.service_row copy native sink columns constraints cursor ⦃ out =>
      match out.1 with
      | .Err _ => out.2.2 = cursor
      | .Ok none => PrefixAt meaning columns.val constraints.val out.2.2 (recorded out.2.1) ∧ live out.2.1
      | .Ok (some row) =>
        (payload row).2 = width sink ∧
          List.Forall₂ (fun source output => source.1 = output.1 ∧ meaning source.2 output.2) columns.val (payload row).1.columns ∧
          ∃ handles, List.Forall₂ meaning constraints.val handles ∧
            ∀ term, term ∈ (payload row).1.constraints ↔ term ∈ handles ⦄ := by
  apply WP.spec_mono (service_row_spec copy native recorded width reified payload live laws columns constraints sink cursor valid)
  rintro ⟨outcome, updated, after⟩ ⟨h, unfinished⟩
  cases outcome with
  | Err error => exact h
  | Ok result =>
    cases result with
    | none =>
      refine ⟨?_, unfinished rfl⟩
      rcases h.2 with ⟨same, frame, _⟩ | ⟨item, value, resolved, selected, advanced, decoded, _, _, written, _⟩
      · change after = cursor at same
        change recorded updated = recorded sink at frame
        simpa only [same, frame] using previous
      · change after = item.after at advanced
        rw [advanced]
        exact previous.advance selected (exactMeaning resolved item.root value decoded) written
    | some row =>
      obtain ⟨exhausted, _, readout⟩ := h
      exact ⟨congrArg Prod.snd readout, by simpa only [readout] using previous.finish exhausted⟩

open RwLog
open RwLogVerified.Runtime.Term (Node View Model TermAt)

def ColumnsScoped (nodes : Slice Node) (symbols : Nat → Sym) (row : Recorded) : Prop :=
  ∀ slot handle, (slot, handle) ∈ row.columns →
    ∃ term, TermAt nodes symbols row.visibleWidth (atZero handle) term

/-- The last column write records a scope covering every visible column.
Later guard roots may allocate private slots but leave this scope intact. -/
theorem service_row_scope {K S Row : Type} (copy : core.marker.Copy K)
    (native : readback.RowSink S K Row) (recorded : S → Recorded) (width : S → Nat)
    (reified : S → K → Usize → Prop) (payload : Row → Recorded × Nat)
    (live : S → Prop) (laws : SinkAt native recorded width reified payload live)
    (columns : Slice (Usize × K)) (constraints : Slice K) (sink : S) (cursor : RowCursor)
    (valid : live sink) (nodes : Slice Node) (symbols : Nat → Sym)
    (readTerm : ∀ state root handle, reified state root handle →
      ∃ term, TermAt nodes symbols (width state) (atZero handle) term)
    (covered : ColumnsScoped nodes symbols (recorded sink))
    (fits : (recorded sink).visibleWidth ≤ width sink) :
    readback.service_row copy native sink columns constraints cursor ⦃ out =>
      match out.1 with
      | .Err _ => True
      | .Ok none => ColumnsScoped nodes symbols (recorded out.2.1) ∧
          (recorded out.2.1).visibleWidth ≤ width out.2.1
      | .Ok (some row) => ColumnsScoped nodes symbols (payload row).1 ∧
          (payload row).1.visibleWidth ≤ (payload row).2 ⦄ := by
  refine WP.spec_mono (service_row_spec copy native recorded width reified payload live laws
    columns constraints sink cursor valid) ?_
  rintro ⟨result, updated, after⟩ ⟨h, _⟩
  cases result with
  | Err => trivial
  | Ok ready =>
    cases ready with
    | none =>
      obtain ⟨growth, frame | ⟨item, value, resolved, _, _, decoded, _, finalWidth, written, _⟩⟩ := h
      · have same : recorded updated = recorded sink := frame.2.1
        exact ⟨same.symm ▸ covered, by simpa only [same] using fits.trans growth⟩
      · change width resolved = width updated at finalWidth
        cases dest : item.destination with
        | Constraint =>
          rw [dest] at written
          obtain ⟨sameColumns, sameWidth, _⟩ := written
          refine ⟨?_, (sameWidth.trans_le fits).trans growth⟩
          intro slot handle present
          rw [sameWidth]
          exact covered slot handle (sameColumns ▸ present)
        | Column selected =>
          rw [dest] at written
          obtain ⟨appended, _, visible⟩ := written
          refine ⟨?_, by rw [visible, finalWidth]⟩
          intro slot handle present
          rw [appended, List.mem_append, List.mem_singleton] at present
          rw [visible]
          rcases present with previous | new
          · obtain ⟨term, stored⟩ := covered slot handle previous
            exact ⟨term, stored.in_scope fun index used =>
              (stored.variables_lt index used).trans_le (fits.trans (finalWidth.symm ▸ growth))⟩
          · have same : handle = value := congrArg Prod.snd new
            rw [same]
            exact readTerm resolved item.root value decoded
    | some row =>
      obtain ⟨_, _, copied⟩ := h
      simpa only [copied] using And.intro covered fits

def decodeRow (term : Usize → Pat) (row : Recorded) : Row :=
  ⟨row.columns.map (fun (slot, handle) => (slot.val, term handle)), row.constraints.map term⟩

private theorem receipts_of_native_row {K : Type} (nodes : Slice Node) (bindings : Slice (Option View))
    (allocated : List Nat) (symbols : Nat → Sym) (sourceTerm : K → Pat) (outputTerm : Usize → Pat)
    (columns : List (Usize × K)) (constraints : List K) (row : Recorded)
    (columnReads : List.Forall₂ (fun source output => source.1 = output.1 ∧
      CheckedTermAt nodes bindings allocated symbols output.2 (sourceTerm source.2) (outputTerm output.2))
      columns row.columns)
    (constraintReads : ∃ handles, List.Forall₂ (fun root handle =>
      CheckedTermAt nodes bindings allocated symbols handle (sourceTerm root) (outputTerm handle)) constraints handles ∧
      ∀ term, term ∈ row.constraints ↔ term ∈ handles) :
    RowReadbackAt nodes bindings allocated symbols
      ⟨columns.map (fun (slot, root) => (slot.val, sourceTerm root)), constraints.map sourceTerm⟩
      (decodeRow outputTerm row) := by
  obtain ⟨handles, related, duplicate⟩ := constraintReads
  refine ⟨?_, handles.map outputTerm, ?_, ?_⟩
  · refine List.rel_map ?_ columnReads
    intro _ _ checked
    exact ⟨congrArg UScalar.val checked.1, _, checked.2⟩
  · refine List.rel_map ?_ related
    intro handleRoot handle checked
    exact ⟨handle, checked⟩
  · intro term
    change term ∈ row.constraints.map outputTerm ↔ term ∈ handles.map outputTerm
    simp only [List.mem_map]
    exact ⟨fun ⟨value, stored, same⟩ => ⟨value, (duplicate value).mp stored, same⟩,
      fun ⟨value, stored, same⟩ => ⟨value, (duplicate value).mpr stored, same⟩⟩

private theorem represented_output {A B : Type} {rel : A → B → Prop}
    {inputs : List A} {outputs : List B} (paired : List.Forall₂ rel inputs outputs)
    {output : B} (stored : output ∈ outputs) : ∃ input, rel input output := by
  induction paired with
  | nil => simp at stored
  | @cons input value _ _ pair _ ih =>
    rcases List.mem_cons.mp stored with rfl | later
    · exact ⟨input, pair⟩
    · exact ih later

/-- A ready row from the native driver preserves the complete draft
relation under the checked reifier and most-general binding contracts. -/
theorem service_row_exact {K S NativeRow : Type} (copy : core.marker.Copy K)
    (native : readback.RowSink S K NativeRow) (recorded : S → Recorded) (width : S → Nat)
    (reified : S → K → Usize → Prop) (payload : NativeRow → Recorded × Nat)
    (live : S → Prop) (laws : SinkAt native recorded width reified payload live) (columns : Slice (Usize × K))
    (constraints : Slice K) (sink : S) (cursor : RowCursor) (valid : live sink)
    (nodes : Slice Node) (bindings : Slice (Option View)) (allocated : List Nat)
    (symbols : Nat → Sym) (sourceTerm : K → Pat) (outputTerm : Usize → Pat)
    (size : width sink = allocated.length)
    (readTerm : ∀ state root handle, reified state root handle →
      CheckedTermAt nodes bindings allocated symbols handle (sourceTerm root) (outputTerm handle))
    (previous : PrefixAt (fun root handle =>
      CheckedTermAt nodes bindings allocated symbols handle (sourceTerm root) (outputTerm handle))
      columns.val constraints.val cursor (recorded sink))
    (draft : Draft) (rowShape : draft.toRow =
      ⟨columns.val.map (fun (slot, root) => (slot.val, sourceTerm root)), constraints.val.map sourceTerm⟩)
    (θ : Nat → Pat) (unique : allocated.Nodup)
    (bindingModel : Model nodes symbols bindings.val.length bindings.val θ)
    (sound : draft.equations.Unifies θ)
    (principal : ∀ witness : Assignment, draft.equations.Unifies witness →
      ∀ variableSlot, (θ variableSlot).bind witness = witness variableSlot) (sorts : Sorts) :
    readback.service_row copy native sink columns constraints cursor ⦃ out =>
      ∀ row, out.1 = .Ok (some row) →
        ((∀ handle, (∃ slot, (slot, handle) ∈ (payload row).1.columns) ∨ handle ∈ (payload row).1.constraints →
          TermAt nodes symbols (payload row).2 (atZero handle) (outputTerm handle)) ∧
        (∀ external, (decodeRow outputTerm (payload row).1).Valid sorts external ↔ draft.Valid sorts external)) ⦄ := by
  apply WP.spec_mono
    (service_row_prefix_spec copy native recorded width reified payload live laws columns constraints sink cursor valid
      _ readTerm previous)
  rintro ⟨result, updated, after⟩ checked row ready
  change result = .Ok (some row) at ready
  subst result
  obtain ⟨recordedWidth, columnReads, constraintReads⟩ := checked
  refine ⟨?_, ?_⟩
  · intro handle present
    rw [recordedWidth, size]
    rcases present with ⟨slot, present⟩ | condition
    · obtain ⟨input, _, ⟨_, _, _, atHandle⟩⟩ := represented_output columnReads present
      exact atHandle
    · obtain ⟨handles, related, duplicates⟩ := constraintReads
      obtain ⟨input, ⟨_, _, _, atHandle⟩⟩ := represented_output related ((duplicates handle).mp condition)
      exact atHandle
  intro external
  have decoded := receipts_of_native_row nodes bindings allocated symbols sourceTerm outputTerm
    columns.val constraints.val (payload row).1 columnReads constraintReads
  rw [← rowShape] at decoded
  exact job_readback_exact decoded unique bindingModel sound principal sorts external

end RwLogAnswers.RowReadback
