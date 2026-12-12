import RwLogVerified.NativeTemplateSlots

/-! The actual template scan feeds the checked reachability and exact
variable coverage theorem through its concrete native collector. -/

namespace RwLogVerified.NativeTemplateScan

open Aeneas Aeneas.Std Result rwlog_native_answers
open NativeTemplateSlots (collector native slots visited collector_laws)

abbrev Step := rwlog_native_answers.rwlog_term.locals.LocalScan

abbrev NativeNode := rwlog_native_graph.rwlog_term.view.Node

def termNode : NativeNode → Runtime.Term.Node
  | .Var slot => .Var slot
  | .Sym symbol => .Sym symbol
  | .App left right => .App left right

def termNodes (nodes : Slice NativeNode) : Slice Runtime.Term.Node :=
  Slice.from (nodes.val.map termNode) (by simp)

private def mapEffect {α β : Type} (f : α → β) (run : Result α) : Result β :=
  Aeneas.Std.bind run (fun value => .ok (f value))

private def scanResult : Step → rwlog_term.locals.LocalScan
  | .Pending => .Pending
  | .Done => .Done
  | .Invalid => .Invalid
  | .Capacity => .Capacity

private def outcome (out : Step × alloc.vec.Vec Usize × TemplateSlots) :
    rwlog_term.locals.LocalScan × alloc.vec.Vec Usize × TemplateSlots := (scanResult out.1, out.2)

private theorem map_bind {α β γ : Type} (f : β → γ) (run : Result α) (next : α → Result β) :
    mapEffect f (Aeneas.Std.bind run next) =
      Aeneas.Std.bind run (fun value => mapEffect f (next value)) := by
  simp [mapEffect, Aeneas.Std.bind_assoc]

private theorem map_ok {α β : Type} (f : α → β) (value : α) :
    mapEffect f (.ok value) = .ok (f value) := Aeneas.Std.bind_ok _ _

private theorem same_bind {α β γ : Type} (f : β → γ) (run : Result α)
    {first : α → Result β} {second : α → Result γ}
    (branches : ∀ value, mapEffect f (first value) = second value) :
    mapEffect f (Aeneas.Std.bind run first) = Aeneas.Std.bind run second := by
  rw [map_bind]
  congr 1
  funext value
  exact branches value

private theorem scan_corresponds (source : Slice NativeNode) (frontier : alloc.vec.Vec Usize) (state : TemplateSlots) :
    mapEffect outcome (rwlog_native_answers.rwlog_term.locals.step native source frontier state) =
      rwlog_term.locals.step collector (termNodes source) frontier state := by
  unfold rwlog_native_answers.rwlog_term.locals.step rwlog_term.locals.step
  apply same_bind
  rintro ⟨selected, tail⟩
  cases selected with
  | none => simp [map_ok, outcome, scanResult]
  | some id =>
    apply same_bind
    rintro ⟨visit, checked⟩
    cases visit with
    | none => simp [map_ok, outcome, scanResult]
    | some fresh =>
      cases fresh with
      | false => simp [map_ok, outcome, scanResult]
      | true =>
        simp only [Runtime.Term.slice_get_list, termNodes, Slice.from_val, List.getElem?_map, bind_ok]
        cases loaded : source.val[id.val]? with
        | none => simp [map_ok, outcome, scanResult]
        | some node =>
          cases node with
          | Sym symbol => simp [termNode, map_ok, outcome, scanResult]
          | Var slot =>
            simp only [Option.map_some, termNode]
            apply same_bind
            rintro ⟨accepted, after⟩
            cases accepted <;> simp [map_ok, outcome, scanResult]
          | App left right =>
            by_cases earlyL : left < id <;> by_cases earlyR : right < id <;>
              simp [termNode, earlyL, earlyR, map_ok, map_bind, outcome, scanResult]
            congr 1
            funext out
            obtain ⟨reserved, capacity⟩ := out
            cases reserved <;> simp [map_ok, map_bind, outcome, scanResult]

def ScanAt (original : Slice Runtime.Term.Node) (roots : List Usize) (available : Finset Usize)
    (before : alloc.vec.Vec Usize) (state : TemplateSlots)
    (result : Step × alloc.vec.Vec Usize × TemplateSlots) : Prop :=
  match result.1 with
  | .Invalid | .Capacity => True
  | .Done => ∀ slot term, (slot, term) ∈ slots result.2.2 ↔
      Runtime.Term.Locals.Reaches original roots term ∧ original.val[term.val]? = some (.Var slot)
  | .Pending => Runtime.Term.Locals.ScanAt original roots result.2.1.val (visited result.2.2) (slots result.2.2) ∧
      Runtime.Term.Locals.remainingWork available (visited result.2.2) result.2.1.val <
        Runtime.Term.Locals.remainingWork available (visited state) before.val

/-- The actual one-credit source template scan records all and only the
variables reached from the original captured handles once its stack drains. -/
theorem scan_exact (source : Slice NativeNode) (original : Slice Runtime.Term.Node) (roots : List Usize)
    (frontier : alloc.vec.Vec Usize) (state : TemplateSlots) (available : Finset Usize)
    (stable : ∀ (address : Nat) node, original.val[address]? = some node → (termNodes source).val[address]? = some node)
    (captured : ∀ id, Runtime.Term.Locals.Reaches original roots id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    (running : Runtime.Term.Locals.ScanAt original roots frontier.val (visited state) (slots state)) :
    rwlog_native_answers.rwlog_term.locals.step native source frontier state ⦃ ScanAt original roots available frontier state ⦄ := by
  have proof := Runtime.Term.Locals.step_covers_slots collector original (termNodes source) roots frontier state
    visited slots collector_laws stable available captured running
  rw [← scan_corresponds] at proof
  cases returned : rwlog_native_answers.rwlog_term.locals.step native source frontier state with
  | ret out =>
    rw [returned, map_ok, WP.spec_ok] at proof
    obtain ⟨status, next, updated⟩ := out
    cases status <;> exact (WP.spec_ok _).mpr proof
  | vis eff cont =>
    rw [returned] at proof
    simp [mapEffect] at proof
  | div =>
    rw [returned] at proof
    simp [mapEffect] at proof

structure StillScanning (original : Slice Runtime.Term.Node) (roots : List Usize) (available : Finset Usize)
    (before after : Template) : Prop where
  stage : after.stage = .Scan
  running : Runtime.Term.Locals.ScanAt original roots after.pending.val (visited after.slots) (slots after.slots)
  less : Runtime.Term.Locals.remainingWork available (visited after.slots) after.pending.val <
    Runtime.Term.Locals.remainingWork available (visited before.slots) before.pending.val

structure CapturedLocals (original : Slice Runtime.Term.Node) (roots : List Usize) (after : Template) : Prop where
  stage : after.stage = .Columns
  captured : ∀ slot term, (slot, term) ∈ slots after.slots ↔ Runtime.Term.Locals.Reaches original roots term ∧
    original.val[term.val]? = some (.Var slot)

/-- A production Template Scan pulse either makes the same verified one-step
progress or transfers the exact captured variable set to the column phase. -/
theorem template_scan_exact (arena : rwlog_native_graph.arena.Arena) (original : Slice Runtime.Term.Node) (roots : List Usize)
    (before : Template) (available : Finset Usize) (scanning : before.stage = .Scan)
    (stable : ∀ (address : Nat) node, original.val[address]? = some node → (termNodes arena.nodes.deref).val[address]? = some node)
    (captured : ∀ id, Runtime.Term.Locals.Reaches original roots id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    (running : Runtime.Term.Locals.ScanAt original roots before.pending.val (visited before.slots) (slots before.slots)) :
    Template.step before arena ⦃ result =>
      match result with
      | .Err reason => reason = .Capacity ∨ reason = .Malformed
      | .Ok (.Template after) => after.draft = before.draft ∧ after.primitive = before.primitive ∧
          (StillScanning original roots available before after ∨ CapturedLocals original roots after)
      | .Ok _ => False ⦄ := by
  simp only [Template.step, scanning, rwlog_native_graph.arena.Arena.impl.nodes, bind_ok]
  refine WP.spec_bind (scan_exact arena.nodes.deref original roots before.pending before.slots available stable captured running) ?_
  rintro ⟨status, pending, updated⟩ checked
  cases status with
  | Invalid => exact (WP.spec_ok _).mpr (.inr rfl)
  | Capacity => exact (WP.spec_ok _).mpr (.inl rfl)
  | Pending => exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inl ⟨rfl, checked.1, checked.2⟩⟩
  | Done => exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inr ⟨rfl, checked⟩⟩

/-- The successful work actually performed by Template Scan. Each pulse
reads the original captured handles, even if unrelated jobs grew the arena. -/
inductive Trace (original : Slice Runtime.Term.Node) : Template → Template → Prop where
  | start (initial : Template) : Trace original initial initial
  | scan {initial before after : Template} (arena : rwlog_native_graph.arena.Arena) :
      Trace original initial before → before.stage = .Scan →
      (∀ (address : Nat) node, original.val[address]? = some node → (termNodes arena.nodes.deref).val[address]? = some node) →
      Template.step before arena = .ok (.Ok (.Template after)) → Trace original initial after

def Permanent (initial after : Template) : Prop := after.draft = initial.draft ∧ after.primitive = initial.primitive

def PhaseAt (original : Slice Runtime.Term.Node) (roots : List Usize) (state : Template) : Prop :=
  match state.stage with
  | .Scan => Runtime.Term.Locals.ScanAt original roots state.pending.val (visited state.slots) (slots state.slots)
  | .Columns => ∀ slot term, (slot, term) ∈ slots state.slots ↔ Runtime.Term.Locals.Reaches original roots term ∧
      original.val[term.val]? = some (.Var slot)

theorem trace_exact (original : Slice Runtime.Term.Node) (roots : List Usize) (available : Finset Usize)
    (captured : ∀ id, Runtime.Term.Locals.Reaches original roots id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    {initial after : Template} (trace : Trace original initial after)
    (started : PhaseAt original roots initial) : Permanent initial after ∧ PhaseAt original roots after := by
  induction trace with
  | start => exact ⟨⟨rfl, rfl⟩, started⟩
  | scan arena _ scanning stable actual ih =>
    obtain ⟨⟨draft, primitive⟩, active⟩ := ih
    simp only [PhaseAt, scanning] at active
    have certified := template_scan_exact arena original roots _ available scanning stable captured active
    rw [actual, WP.spec_ok] at certified
    obtain ⟨draftNow, primitiveNow, still | done⟩ := certified
    · exact ⟨⟨draftNow.trans draft, primitiveNow.trans primitive⟩, by simpa [PhaseAt, still.stage] using still.running⟩
    · exact ⟨⟨draftNow.trans draft, primitiveNow.trans primitive⟩, by simpa [PhaseAt, done.stage] using done.captured⟩

end RwLogVerified.NativeTemplateScan
