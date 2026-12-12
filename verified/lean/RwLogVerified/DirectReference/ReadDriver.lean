import RwLogVerified.DirectReference.ReadTerm
import RwLogVerified.DirectReference.ReadStart

/-! The row driver preserves each root's reified meaning when moving from
endpoints to guard ranges. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node)

def RootInside (reader : readback.Readback) : Prop :=
  match reader.root with
  | .Left | .Right => True
  | .First atGuard => atGuard < reader.first.end
  | .Second atGuard => atGuard < reader.second.end
  | .Done => False

def FinishRoot (before : readback.Readback) (reifier : readback.Reifier) (id : Usize)
    (after : readback.Readback) : Prop :=
  match before.root with
  | .Left => after = { before with reifier, root := .Right, running := false, row := { before.row with left := id } }
  | .Right => after = { before with reifier, root := .First before.first.first, running := false, row := { before.row with right := id, visible_width := reifier.names.len } }
  | .First index => ∃ next : Usize, next.val = index.val + 1 ∧
      after = { before with reifier, root := .First next, running := false, append_guard := some (id, before.row.first_guard) }
  | .Second index => ∃ next : Usize, next.val = index.val + 1 ∧
      after = { before with reifier, root := .Second next, running := false, append_guard := some (id, before.row.first_guard) }
  | .Done => False

def ActiveCredit (ctx : ReadContext) (reader after : readback.Readback)
    (nodes recent : Slice Node) (target : Pat) : Prop :=
  (after = { reader with reifier := after.reifier } ∧
    ReifierObservation ctx reader.reifier nodes target .Pending after.reifier recent) ∨
  ∃ id, FinishRoot reader after.reifier id after ∧
    ReifierObservation ctx reader.reifier nodes target (.Ready id) after.reifier recent

/-- On a live endpoint or guard the actual row driver either retains the
same term obligation or consumes its exact output handle. -/
theorem running_readback_spec (ctx : ReadContext) (reader : readback.Readback)
    (input : machine.Input) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (target : Pat) (well : ctx.Well) (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (working : reader.running = true) (appendIdle : reader.append_guard = none)
    (inside : RootInside reader) (represented : ReifierAt ctx reader.reifier nodes.deref target)
    (room : TermRoom reader.reifier nodes) :
    reader.step input nodes guards ⦃ event after recent keptGuards =>
      event = .Pending ∧ keptGuards = guards ∧ ActiveCredit ctx reader after nodes.deref recent.deref target ⦄ := by
  have service := reifier_step_spec ctx reader.reifier nodes target well represented room
  rw [← source, ← scope] at service
  cases root : reader.root
  case Done => simp [RootInside, root] at inside
  all_goals
    simp only [RootInside, root] at inside
    simp only [readback.Readback.step, appendIdle, root, working, ite_true]
  all_goals
    try rw [ite_eq_right (ne_of_lt inside)]
    step with service as ⟨event, reifier, recent, actual⟩
    cases event
    case Pending =>
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inl ⟨by simp [root, working, appendIdle], actual⟩⟩
    case Malformed =>
      exact actual.2.2.elim
  all_goals
    first
    | rename_i id
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inr ⟨id, by simp [FinishRoot, root, appendIdle], actual⟩⟩
    | rename_i index id
      step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
      exact .inr ⟨id, by simp [FinishRoot, root, advanced], actual⟩

/-- Spawn the actual selected endpoint or guard, sharing the memo and dense
scope retained by earlier roots. -/
theorem begin_root_spec (ctx : ReadContext) (reader : readback.Readback)
    (input : machine.Input) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (target : Pat) (view : Runtime.Term.View) (represented : ctx.Input view target)
    (selected : reader.root_view input guards.deref = .ok (some view))
    (idle : reader.running = false) (appendIdle : reader.append_guard = none) (inside : RootInside reader)
    (phase : reader.reifier.phase = .Stack) (stack : reader.reifier.stack.val = [])
    (values : reader.reifier.values.val = []) (keeps : Keeps ctx.base nodes.deref)
    (topological : Topological nodes.deref) (names : reader.reifier.names.val.Nodup)
    (memo : MemoAt ctx reader.reifier nodes.deref) :
    reader.step input nodes guards ⦃ event after recent retained =>
      event = .Pending ∧ recent = nodes ∧ retained = guards ∧
      (∃ frames : alloc.vec.Vec readback.Frame,
        after = { reader with reifier := { reader.reifier with stack := frames }, running := true }) ∧
      ReifierAt ctx after.reifier recent.deref target ⦄ := by
  cases root : reader.root
  case Done => simp [RootInside, root] at inside
  all_goals
    simp only [RootInside, root] at inside
    simp only [readback.Readback.step, appendIdle, root, idle, Bool.false_eq_true, ite_false]
    try rw [ite_eq_right (ne_of_lt inside)]
    rw [selected, bind_ok]
    have room : reader.reifier.stack.val.length < Usize.max := by rw [stack]; simp; scalar_tac
    step with alloc.vec.Vec.push_spec reader.reifier.stack (.Visit view) room as ⟨frames, pushed⟩
    refine ⟨⟨frames, by simp [*]⟩, ?_⟩
    refine reifier_visit_at ctx { reader.reifier with stack := frames } nodes.deref view target keeps topological names memo phase ?_ values represented
    simp [pushed, stack]

/-- The terminal reader reports the stored endpoints and exact guard slice
with the size of the one shared dense name bank. -/
theorem readback_ready_spec (reader : readback.Readback) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (done : reader.root = .Done) (appendIdle : reader.append_guard = none) :
    reader.step input nodes guards ⦃ event after recent retained =>
      let row := { reader.row with width := reader.reifier.names.len, end_guard := guards.len }
      event = .Ready row ∧ after = { reader with row } ∧ recent = nodes ∧ retained = guards ⦄ := by
  simp [readback.Readback.step, done, appendIdle, WP.spec_ok]

end RwLogVerified.DirectReference
