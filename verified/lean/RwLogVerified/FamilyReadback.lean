import RwLogVerified.FamilyCandidate
import RwLogVerified.RelationalIndex

/-! The selected candidate reads back the matched region's ordered interface. -/
namespace RwLogVerified.FamilyReadback

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open FamilyCandidate (Candidate)
open FamilyPorts (Joint arena radix sorts jointProduct)
open RelationalSource (patternReader)
open alloc.vec (Vec)

structure Projecting (layout : product.Layout) (region : planner.Region) (candidate : Candidate) : Prop where
  ports : candidate.product.ports = region.incidence.len
  assigned : candidate.offset.val = layout.ports.val.length + layout.selectors.val.length
  solved : candidate.product.solved = true

theorem Projecting.of_solved {layout : product.Layout} {region : planner.Region} {candidate : Candidate}
    (selected : FamilyCandidate.Selected layout region candidate) (system : rwlog_term.direct.System) :
    Projecting layout region (FamilyCandidate.next candidate system .Solved).2 :=
  ⟨selected.ports, selected.assigned, rfl⟩

private theorem returned {α : Type} {run : Result α} {post : α → Prop}
    (checked : WP.spec run post) : ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis _ _ => simp at checked
  | div => simp at checked

/-- Once matching succeeds, the candidate delegates to the concrete projection step. -/
theorem solved_step {layout : product.Layout} {region : planner.Region} {before : Candidate}
    (ready : Projecting layout region before) (source : gate.AdmittedSource) (tables : Slice demand.Table) :
    before.step patternReader jointProduct source layout region tables = (do
      let (tag, updated) ← rwlog_family.Product.step arena radix sorts before.product source region.interface.deref
      ok (tag, { before with product := updated })) := by
  have lower : layout.ports.len ≤ before.offset := by
    have := ready.assigned
    scalar_tac
  obtain ⟨distance, measured, distanceAt⟩ := returned
    (Usize.sub_spec (x := before.offset) (y := layout.ports.len) lower)
  have exactDistance : distance = layout.selectors.len := by
    have := ready.assigned
    scalar_tac
  have skip : ¬ before.offset < layout.ports.len := not_lt.mpr lower
  simp only [product.Candidate.step, jointProduct, rwlog_family.Product.allocate,
    ready.ports, ite_true, bind_ok, skip, ite_false, measured, exactDistance]
  rfl

private theorem empty_stack {before : Joint} (empty : before.walk.stack.val = []) :
    before.walk.stack.is_empty = .ok true := by
  simp [Vec.is_empty, empty]

/-- Only the output tuple and projection cursor change when emitting a ready column. -/
def withColumns (before : Candidate) (cursor : Usize) (columns : Vec Usize) : Candidate :=
  { before with product := { before.product with cursor, output := { before.product.output with columns } } }

theorem column_step {layout : product.Layout} {region : planner.Region} {before : Candidate}
    (ready : Projecting layout region before) (source : gate.AdmittedSource) (tables : Slice demand.Table)
    {memo : Nat → Option Usize} (known : RelationalIndex.At before.product.walk.memo memo)
    (empty : before.product.walk.stack.val = []) {root handle : Usize}
    (column : region.interface.val[before.product.cursor.val]? = some root)
    (mapped : memo root.val = some handle) (room : before.product.output.columns.val.length < Usize.max) :
    ∃ cursor columns,
      before.step patternReader jointProduct source layout region tables =
        .ok (0#u8, withColumns before cursor columns) ∧ cursor.val = before.product.cursor.val + 1 ∧
      columns.val = before.product.output.columns.val ++ [handle] := by
  have inside := (List.getElem?_eq_some_iff.mp column).1
  have inInterface : before.product.cursor < region.interface.deref.len := by
    have : before.product.cursor.val < region.interface.deref.val.length := by
      simpa only [Vec.deref, Slice.from_val] using inside
    scalar_tac
  have found : region.interface.deref.index_usize before.product.cursor = .ok root := by
    simp [Slice.index_usize, Vec.deref, column]
  have cached : radix.get before.product.walk.memo root = .ok (some handle) := by
    have lookup := RelationalIndex.get_exact known root
    change before.product.walk.memo.get_value root = .ok (some handle)
    rwa [mapped] at lookup
  obtain ⟨columns, appended, columnsAt⟩ := returned (Vec.push_spec before.product.output.columns handle room)
  obtain ⟨cursor, advanced, cursorAt⟩ := returned (Usize.add_spec (x := before.product.cursor) (y := 1#usize)
    (by have bound := region.interface.property; scalar_tac))
  refine ⟨cursor, columns, ?_, by simpa using cursorAt, columnsAt⟩
  rw [solved_step ready]
  simp [rwlog_family.Product.step, ready.solved, empty_stack empty, inInterface,
    found, cached, appended, advanced, withColumns]

/-- Follow the actual pending steps over the interface. Readback preserves
order, including repeated ports, and preserves the arena, memo, and guards. -/
theorem project_columns {layout : product.Layout} {region : planner.Region} {before : Candidate}
    (ready : Projecting layout region before) (source : gate.AdmittedSource) (tables : Slice demand.Table)
    {memo : Nat → Option Usize} (known : RelationalIndex.At before.product.walk.memo memo)
    (empty : before.product.walk.stack.val = []) {handles : List Usize}
    (mapped : List.Forall₂ (fun root handle => memo root.val = some handle ∧
      handle.val < before.product.output.terms.val.length) region.interface.val handles)
    (within : before.product.cursor.val ≤ region.interface.val.length)
    (written : before.product.output.columns.val = handles.take before.product.cursor.val) :
    ∃ after, Relation.ReflTransGen (fun prior next : Candidate =>
      prior.step patternReader jointProduct source layout region tables = .ok (0#u8, next)) before after ∧
      after.product.cursor.val = region.interface.val.length ∧ after.product.output.columns.val = handles ∧
      after = withColumns before after.product.cursor after.product.output.columns := by
  generalize rank : region.interface.val.length - before.product.cursor.val = remaining
  induction remaining generalizing before with
  | zero =>
    have terminal : before.product.cursor.val = region.interface.val.length := by omega
    refine ⟨before, .refl, terminal, ?_, rfl⟩
    rwa [terminal, mapped.length_eq, List.take_length] at written
  | succ remaining ih =>
    have inside : before.product.cursor.val < region.interface.val.length := by omega
    have atHandle : before.product.cursor.val < handles.length := by rwa [← mapped.length_eq]
    let root := region.interface.val[before.product.cursor.val]
    let handle := handles[before.product.cursor.val]
    have byMemo : memo root.val = some handle := (mapped.get inside atHandle).1
    have room : before.product.output.columns.val.length < Usize.max := by
      rw [written, List.length_take, min_eq_left atHandle.le]
      exact inside.trans_le region.interface.property
    obtain ⟨cursor, columns, called, moved, appended⟩ := column_step ready source tables known empty
      (List.getElem?_eq_getElem inside) byMemo room
    let next := withColumns before cursor columns
    have nextReady : Projecting layout region next := ⟨ready.ports, ready.assigned, ready.solved⟩
    have nextPrefix : columns.val = handles.take cursor.val := by
      rw [moved, List.take_succ_eq_append_getElem atHandle, appended, written]
    obtain ⟨after, ran, exactCursor, exactColumns, frame⟩ :=
      ih nextReady known empty mapped (by change cursor.val ≤ _; omega) nextPrefix
        (by change _ - cursor.val = _; omega)
    exact ⟨after, ran.head called, exactCursor, exactColumns, frame⟩

/-- The exhausted projection reports tag 1 and returns exactly the stored
term arena, ordered tuple, and guards retained by the guard phase. -/
theorem completed_finish {layout : product.Layout} {region : planner.Region} {before : Candidate}
    (ready : Projecting layout region before) (source : gate.AdmittedSource) (tables : Slice demand.Table)
    (empty : before.product.walk.stack.val = [])
    (exhausted : before.product.cursor.val = region.interface.val.length + before.product.guards.val.length) :
    before.step patternReader jointProduct source layout region tables = .ok (1#u8, before) ∧
    before.finish jointProduct = .ok (before.product.output.terms,
      before.product.output.columns, before.product.output.guards) := by
  refine ⟨?_, rfl⟩
  have lengthAt : region.interface.deref.len.val = region.interface.val.length := by
    simp [Vec.deref]
  have lower : region.interface.deref.len ≤ before.product.cursor := by scalar_tac
  have outside := not_lt.mpr lower
  obtain ⟨offset, subtracted, atOffset⟩ := returned
    (Usize.sub_spec (x := before.product.cursor) (y := region.interface.deref.len) lower)
  have complete : offset = before.product.guards.len := by scalar_tac
  rw [solved_step ready]
  simp [rwlog_family.Product.step, ready.solved, empty_stack empty, outside,
    subtracted, complete]

end RwLogVerified.FamilyReadback
