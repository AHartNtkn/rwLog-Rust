import RwLogVerified.NativeObservation
import RwlogNativeAnswers.JobStart
import RwlogNativeAnswers.JobStep
import RwlogNativeAnswers.StorageLaw
import RwLogAnswers.JobReadback

/-! The native equation template assembles its original operands into the
same draft used by the live scoped solver. -/

namespace RwLogVerified.NativeEquation

open Aeneas Aeneas.Std Result rwlog_native_answers RwLog
open RwLogAnswers

abbrev Arena := rwlog_native_graph.arena.Arena
abbrev NativeView := rwlog_native_answers.rwlog_term.view.View
abbrev NativeDraft := rwlog_native_answers.Draft

private theorem reserve_keeps {T : Type} (items : alloc.vec.Vec T) :
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve items ⦃
      out => out.2 = items ⦄ := by
  obtain ⟨status, stored⟩ := StdStorage.reserve_payload .vector T items items.val.length 1#usize
  cases status <;>
    simp [CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve,
      stored, core.result.Result.is_ok, WP.spec_ok]

private theorem push_exact {T : Type} (items : alloc.vec.Vec T) (item : T) :
    assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve items item ⦃ out =>
      match out.1 with
      | .Ok _ => out.2.val = items.val ++ [item]
      | .Err error => error = .Capacity ∧ out.2 = items ⦄ := by
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  · rename_i room
    step with reserve_keeps items as ⟨reserved, buffer, unchanged⟩
    subst buffer
    split
    · have fits : items.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec items item fits as ⟨stored, appended⟩
      exact appended
    · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

private def expected (before : NativeDraft) (left right : Usize) (after : NativeDraft) : Prop :=
  after.terms = before.terms ∧
    after.equations.val = before.equations.val ++ [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)]

private theorem assemble_equation_spec (draft : NativeDraft) (left right widthL widthR : Usize) :
    assemble.equation CheckedReserve.Insts.Rwlog_answersAssembleReserve draft left right
      (some widthL) (some widthR) ⦃ out =>
        match out.1 with
        | .Err error => error = .Capacity
        | .Ok _ => expected draft left right out.2 ∧
          out.2.width.val = max widthL.val widthR.val ⦄ := by
  simp only [assemble.equation, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    rwlog_native_answers.«at», bind_ok]
  have choice : (if widthL < widthR then ok widthR else ok widthL) ⦃ n =>
      n.val = max widthL.val widthR.val ⦄ := by
    split
    · exact (WP.spec_ok _).mpr (Nat.max_eq_right (by scalar_tac)).symm
    · exact (WP.spec_ok _).mpr (Nat.max_eq_left (by scalar_tac)).symm
  refine WP.spec_bind choice ?_
  intro width exactWidth
  step with push_exact draft.equations (⟨left, 0#usize⟩, ⟨right, 0#usize⟩)
    as ⟨outcome, equations, paired⟩
  cases outcome with
  | Ok value => exact ⟨⟨rfl, paired⟩, exactWidth⟩
  | Err error => exact paired.1

theorem scope_width_exact (arena : Arena) (id : Usize) :
    rwlog_native_graph.arena.Arena.scope_width arena id = .ok arena.widths.val[id.val]?.join := by
  rw [rwlog_native_graph.arena.Arena.scope_width]
  simp only [Runtime.Term.slice_get_list, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
  cases arena.widths.val[id.val]? <;> rfl

private theorem next_local_empty (slots : TemplateSlots) (empty : slots.ordered = []) :
    TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals.next_local slots = .ok (none, slots) := by
  simp [TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals.next_local, empty,
    alloc.collections.binary_heap.BinaryHeap.pop, StdStorage.removeFirst, core.option.Option.map]
  cases slots
  simp_all

private theorem emit_empty (draft : NativeDraft) (slots : TemplateSlots) (empty : slots.ordered = []) :
    assemble.emit_local CheckedReserve.Insts.Rwlog_answersAssembleReserve
      TemplateSlots.Insts.Rwlog_answersAssembleOrderedLocals draft slots =
      .ok (.Ok true, draft, slots) := by
  simp [assemble.emit_local, next_local_empty _ empty]

private theorem equation_next (draft : NativeDraft) (equations : draft.equations.val ≠ []) :
    draft.next = .ok (.Solve (.Allocate (draft, alloc.vec.Vec.new (Option NativeView)))) := by
  unfold rwlog_native_answers.Draft.next
  cases content : draft.equations.val with
  | nil => exact (equations content).elim
  | cons _ _ => simp [alloc.vec.Vec.is_empty, content]

def AwaitingRegisters (original : NativeDraft) (left right leftWidth rightWidth : Usize) : Phase → Prop
  | .Solve (.Allocate (draft, registers)) =>
      expected original left right draft ∧ draft.width.val = max leftWidth.val rightWidth.val ∧ registers.val = []
  | _ => False

theorem template_equation_registers (arena : Arena) (template : Template) (left right leftWidth rightWidth : Usize)
    (primitive : template.primitive = .Equation left right)
    (stage : template.stage = .Columns) (scanned : template.slots.ordered = [])
    (readLeft : arena.widths.val[left.val]?.join = some leftWidth)
    (readRight : arena.widths.val[right.val]?.join = some rightWidth) :
    Template.step template arena ⦃ outcome =>
      match outcome with
      | .Err error => error = .Capacity
      | .Ok phase => AwaitingRegisters template.draft left right leftWidth rightWidth phase ⦄ := by
  simp only [Template.step, stage, emit_empty _ _ scanned, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, primitive, scope_width_exact, readLeft, readRight]
  simp
  step with assemble_equation_spec template.draft left right leftWidth rightWidth as ⟨answer, assembled, read⟩
  cases answer with
  | Ok _ =>
    obtain ⟨fields, exactWidth⟩ := read
    have nonempty : assembled.equations.val ≠ [] := by rw [fields.2]; simp
    simp only [bind_ok, equation_next _ nonempty, WP.spec_ok]
    exact ⟨fields, exactWidth, rfl⟩
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, read]

def viewFields (view : NativeView) : RwLogAnswers.JoinAssembly.NativeView :=
  ⟨view.term, view.offset⟩

private def termView (view : NativeView) : RwLogVerified.Runtime.Term.View :=
  RuntimeRowArena.viewOf (viewFields view)

noncomputable def Draft.decoded (arena : Arena) (names : Nat → Sym) (draft : NativeDraft) : RwLogAnswers.Draft :=
  let read view := RuntimeRowArena.decode (NativeObservation.termSlice arena) names draft.width.val (viewFields view)
  {
    equations := draft.equations.val.map (fun (l, r) => (read l, read r))
    columns := draft.terms.columns.val.map (fun (slot, v) => (slot.val, read v))
    constraints := draft.terms.constraints.val.map read
  }

def Draft.denote (M : Interp) (arena : Arena) (names : Nat → Sym) (draft : NativeDraft) : Set Assignment :=
  (Draft.decoded arena names draft).ValidInterp M

def IdentityColumns (arena : Arena) (names : Nat → Sym) (width : Nat)
    (columns : List (Usize × NativeView)) (support : List Nat) : Prop :=
  (∀ entry ∈ columns, Runtime.Term.TermAt (NativeObservation.termSlice arena) names width
    (termView entry.2) (.var entry.1.val)) ∧
  ∀ slot ∈ support, ∃ entry ∈ columns, entry.1.val = slot

private theorem draft_denotes_equation (M : Interp) (arena : Arena) (names : Nat → Sym)
    (draft : NativeDraft) (left right : Usize) (lhs rhs : Pat)
    (equations : draft.equations.val = [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)])
    (noGuards : draft.terms.constraints.val = [])
    (rootsL : Runtime.Term.TermAt (NativeObservation.termSlice arena) names draft.width.val
      (termView ⟨left, 0#usize⟩) lhs)
    (rootsR : Runtime.Term.TermAt (NativeObservation.termSlice arena) names draft.width.val
      (termView ⟨right, 0#usize⟩) rhs)
    (identity : IdentityColumns arena names draft.width.val draft.terms.columns.val (lhs.vars ++ rhs.vars))
    (external : Assignment) :
    Draft.denote M arena names draft external ↔ lhs.bind external = rhs.bind external := by
  let read (view : NativeView) :=
    RuntimeRowArena.decode (NativeObservation.termSlice arena) names draft.width.val (viewFields view)
  have first : read ⟨left, 0#usize⟩ = lhs := RuntimeRowArena.decode_eq rootsL
  have second : read ⟨right, 0#usize⟩ = rhs := RuntimeRowArena.decode_eq rootsR
  let columns := draft.terms.columns.val.map fun (slot, view) => (slot.val, read view)
  change (⟨⟨columns, draft.terms.constraints.val.map read⟩,
    draft.equations.val.map (fun (l, r) => (read l, read r))⟩ : RwLogAnswers.Draft).ValidInterp M external ↔ _
  simp only [equations, noGuards, List.map_nil, List.map_cons, first, second]
  constructor
  · rintro ⟨witness, holds, visible, _⟩
    have agree (slot : Nat) (used : slot ∈ lhs.vars ++ rhs.vars) : witness slot = external slot := by
      obtain ⟨⟨id, stored⟩, member, same⟩ := identity.2 slot used
      have viewAt : read stored = .var id.val := RuntimeRowArena.decode_eq (identity.1 (id, stored) member)
      have columnAt : (id.val, .var id.val) ∈ columns := by
        exact List.mem_map.mpr ⟨(id, stored), member, by simp [viewAt]⟩
      exact same ▸ visible (id.val, .var id.val) columnAt
    have l := Term.bind_congr (t := lhs) fun slot used => agree slot (List.mem_append_left _ used)
    have r := Term.bind_congr (t := rhs) fun slot used => agree slot (List.mem_append_right _ used)
    exact l.symm.trans ((holds (lhs, rhs) (by simp)).trans r)
  · intro equal
    refine ⟨external, ?_, ?_, by simp [ConstraintsAtInterp]⟩
    · intro pair member
      obtain rfl := List.mem_singleton.mp member
      exact equal
    · intro column member
      obtain ⟨⟨id, stored⟩, raw, rfl⟩ := List.mem_map.mp member
      have viewAt : read stored = .var id.val := RuntimeRowArena.decode_eq (identity.1 (id, stored) raw)
      change (read stored).bind external = external id.val
      rw [viewAt]
      rfl

/-- The live answer step hands the solver a scoped draft with exactly
the source equation's relation. Resource refusal stays a native error. -/
theorem step_equation_registers (M : Interp) (arena : Arena) (names : Nat → Sym)
    (template : Template) (left right widthL widthR : Usize) (lhs rhs : Pat)
    (primitive : template.primitive = .Equation left right)
    (stage : template.stage = .Columns) (scanned : template.slots.ordered = [])
    (readLeft : arena.widths.val[left.val]?.join = some widthL)
    (readRight : arena.widths.val[right.val]?.join = some widthR)
    (noPriorEquations : template.draft.equations.val = [])
    (noGuards : template.draft.terms.constraints.val = [])
    (rootL : Runtime.Term.TermAt (NativeObservation.termSlice arena) names (max widthL.val widthR.val)
      (termView ⟨left, 0#usize⟩) lhs)
    (rootR : Runtime.Term.TermAt (NativeObservation.termSlice arena) names (max widthL.val widthR.val)
      (termView ⟨right, 0#usize⟩) rhs)
    (identity : IdentityColumns arena names (max widthL.val widthR.val)
      template.draft.terms.columns.val (lhs.vars ++ rhs.vars)) :
    AnswerJob.step ⟨.Template template⟩ arena ⦃ outcome =>
      outcome.2 = arena ∧ (match outcome.1 with
        | .Err error => error = .Capacity
        | .Ok (.Ready _) => False
        | .Ok (.Pending job) => ∃ draft registers,
          job.phase = .Solve (.Allocate (draft, registers)) ∧ registers.val = [] ∧
          draft.equations.val = [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)] ∧
          ∀ external, Draft.denote M arena names draft external ↔ lhs.bind external = rhs.bind external) ⦄ := by
  unfold AnswerJob.step
  dsimp only
  step with template_equation_registers arena template left right widthL widthR primitive stage scanned readLeft readRight
    as ⟨outcome, receipt⟩
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, receipt]
  | Ok phase =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    refine ⟨trivial, ?_⟩
    cases phase with
    | Template _ | Select _ => exact receipt.elim
    | Solve phase =>
      cases phase with
      | Match _ | Read _ => exact receipt.elim
      | Allocate state =>
        obtain ⟨draft, registers⟩ := state
        obtain ⟨fields, width, empty⟩ := receipt
        have pairs : draft.equations.val = [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)] := by
          rw [fields.2, noPriorEquations, List.nil_append]
        refine ⟨draft, registers, rfl, empty, pairs, ?_⟩
        exact draft_denotes_equation M arena names draft left right lhs rhs pairs
          (by rw [fields.1, noGuards]) (width.symm ▸ rootL) (width.symm ▸ rootR) (by
            rw [fields.1, width]
            exact identity)

def initialSlots : TemplateSlots := ⟨[], []⟩

def initialDraft : NativeDraft :=
  { width := 0#usize
    terms := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
    equations := alloc.vec.Vec.new _ }

theorem start_equation_initial (left right : Usize) :
    AnswerJob.start_equation left right ⦃ job =>
      ∃ pending : alloc.vec.Vec Usize, pending.val = [right, left] ∧
      job.phase = .Template {
        primitive := .Equation left right
        stage := .Scan
        pending := pending
        slots := initialSlots
        draft := initialDraft } ⦄ := by
  apply AnswerJob.start_equation_fields
  · simp [initialSlots, TemplateSlots.Insts.CoreDefaultDefault.default,
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
      alloc.collections.binary_heap.BinaryHeapTGlobal.Insts.CoreDefaultDefault.default]
  · simp [initialDraft, rwlog_native_answers.Draft.Insts.CoreDefaultDefault.default,
      Terms.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultUsize.default]
    apply UScalar.eq_of_val_eq
    rfl

private theorem readback_end (readback : Readback)
    (columns : readback.terms.columns.val[readback.cursor.column.val]? = none)
    (guards : readback.terms.constraints.val[readback.cursor.constraint.val]? = none) :
    rwlog_native_answers.readback.next_root rwlog_term.view.View.Insts.CoreMarkerCopy
      (alloc.vec.Vec.deref readback.terms.columns) (alloc.vec.Vec.deref readback.terms.constraints)
      readback.cursor = .ok none := by
  simp [rwlog_native_answers.readback.next_root, Runtime.Term.slice_get_list, alloc.vec.Vec.deref, columns, guards]

private theorem map_len_eq {K V : Type} (entries : std.collections.hash.map.HashMap K V
    std.hash.random.RandomState alloc.alloc.Global) (width : Usize)
    (count : entries.length = width.val) :
    std.collections.hash.map.HashMap.len entries = .ok width := by
  unfold std.collections.hash.map.HashMap.len
  split
  · apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    simpa using count
  · scalar_tac

/-- Finalization of the actual native readback keeps its accumulated fields
and uses the real alpha dictionary's length as the row width. -/
theorem step_readback_end (arena : Arena) (readback : Readback) (width : Usize)
    (columns : readback.terms.columns.val[readback.cursor.column.val]? = none)
    (guards : readback.terms.constraints.val[readback.cursor.constraint.val]? = none)
    (count : readback.output.reifier.store.variables.length = width.val) :
    AnswerJob.step ⟨.Solve (.Read readback)⟩ arena =
      .ok (.Ok (.Ready (some { readback.output.row with width })), arena) := by
  let unitRow : rwlog_native_answers.Answer :=
    { width := 0#usize, visible_width := 0#usize, columns := alloc.vec.Vec.new _, constraints := alloc.vec.Vec.new _ }
  let next : Readback := { readback with output := { readback.output with row := unitRow } }
  apply AnswerJob.readback_ready arena arena readback next
  simp [Readback.step, rwlog_native_answers.readback.service_row, readback_end _ columns guards,
    OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.finish,
    map_len_eq _ width count, assemble.finish_row, Answer.unit, unitRow, next]

def readbackBindings (readback : Readback) : Slice (Option Runtime.Term.View) :=
  match readback.output.reifier.store.scope with
  | .Unbound _ => Slice.from [] (by simp)
  | .Bound bindings => Slice.from (bindings.val.map (Option.map termView)) (by simp)

def readbackAllocation (readback : Readback) : List Nat :=
  readback.output.reifier.store.variables.map (fun entry => entry.1.val)

/-- A finalized equation row is observed directly through the native query
arena. Prior successful matching and term readback provide the checked
witness and the actual reified buffer, respectively. -/
theorem observed_equation_at_readback_end
    (M : Interp) (names : Nat → Sym) (query : rwlog_engine.Query)
    (draft : NativeDraft) (readback : Readback) (width : Usize) (lhs rhs : Pat)
    (columns : readback.terms.columns.val[readback.cursor.column.val]? = none)
    (guards : readback.terms.constraints.val[readback.cursor.constraint.val]? = none)
    (count : readback.output.reifier.store.variables.length = width.val)
    (equation : ∀ σ, Draft.denote M query.engine.plan.arena names draft σ ↔ lhs.bind σ = rhs.bind σ)
    (unique : (readbackAllocation readback).Nodup) (solution : Nat → Pat)
    (read : RowReadbackAt (NativeObservation.termSlice query.engine.plan.arena)
      (readbackBindings readback) (readbackAllocation readback) names
      (Draft.decoded query.engine.plan.arena names draft).toRow
      (RwLogAnswers.ScopeAssembly.inputRow (NativeObservation.rowFields { readback.output.row with width })
        (RuntimeRowArena.decode (NativeObservation.termSlice query.engine.plan.arena) names width.val)))
    (model : Runtime.Term.Model (NativeObservation.termSlice query.engine.plan.arena) names
      (readbackBindings readback).val.length (readbackBindings readback).val solution)
    (sound : (Draft.decoded query.engine.plan.arena names draft).equations.Unifies solution)
    (principal : ∀ σ : Assignment, (Draft.decoded query.engine.plan.arena names draft).equations.Unifies σ →
      ∀ v, (solution v).bind σ = σ v) :
    ∃ answer, AnswerJob.step ⟨.Solve (.Read readback)⟩ query.engine.plan.arena =
      .ok (.Ok (.Ready (some answer)), query.engine.plan.arena) ∧
      ∀ σ, NativeObservation.answerDenotation M names query answer σ ↔ lhs.bind σ = rhs.bind σ := by
  refine ⟨{ readback.output.row with width }, step_readback_end _ _ width columns guards count, ?_⟩
  intro σ
  exact (job_readback_exact_interp read unique model sound principal M σ).trans (equation σ)

abbrev Registers := alloc.vec.Vec (Option NativeView)
abbrev NativeMatching := rwlog_native_answers.rwlog_term.unify.Unification rwlog_native_answers.rwlog_term.unify.NativeMemo

private def RegistersAt (width : Usize) (before : Registers)
    (out : core.result.Result Bool AnswerError × Registers) : Prop :=
  match out.1 with
  | .Err error => error = .Capacity ∧ out.2 = before
  | .Ok true => before.val.length = width.val ∧ out.2 = before
  | .Ok false => before.val.length < width.val ∧ out.2.val = before.val ++ [none]

private theorem prepare_registers (before : Registers) (width : Usize)
    (room : before.val.length ≤ width.val) :
    slots.prepare (slots.CheckedSlots.Insts.Rwlog_answersSlotsAllocateSlot NativeView) before width ⦃
      out => RegistersAt width before out ⦄ := by
  unfold slots.prepare
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨by scalar_tac, rfl⟩
  · rename_i short
    have missing : before.val.length < width.val := by scalar_tac
    simp only [slots.CheckedSlots.Insts.Rwlog_answersSlotsAllocateSlot.push_empty, append_checked]
    step with push_exact before none as ⟨result, after, stored⟩
    cases result with
    | Ok _ => simpa [core.result.Result.Insts.CoreOpsTry.branch, RegistersAt, WP.spec_ok] using And.intro missing stored
    | Err error =>
      obtain ⟨rfl, rfl⟩ := stored
      simp [core.result.Result.Insts.CoreOpsTry.branch, RegistersAt, WP.spec_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

private theorem matcher_start (draft : NativeDraft) (registers : Registers) :
    rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations ⦃ matching =>
      matching.bindings = registers ∧ matching.pending = draft.equations ∧ matching.phase = .Pending ⦄ := by
  simp [rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new, rwlog_native_answers.rwlog_term.unify.Unification.with_memo,
    rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.empty,
    rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.CoreDefaultDefault.default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- The native allocation stage appends one unbound register or hands
the initialized register bank and original equations to the real matcher. -/
theorem step_allocate_equation (arena : Arena) (draft : NativeDraft) (registers : Registers)
    (room : registers.val.length ≤ draft.width.val) :
    AnswerJob.step ⟨.Solve (.Allocate (draft, registers))⟩ arena ⦃ out =>
      out.2 = arena ∧
      match out.1 with
      | .Err error => error = .Capacity
      | .Ok (.Ready _) => False
      | .Ok (.Pending job) =>
        (∃ more, job.phase = .Solve (.Allocate (draft, more)) ∧
          registers.val.length < draft.width.val ∧ more.val = registers.val ++ [none]) ∨
        (∃ matching : NativeMatching, job.phase = .Solve (.Match (draft.terms, matching)) ∧
          registers.val.length = draft.width.val ∧ matching.bindings = registers ∧
          matching.pending = draft.equations ∧ matching.phase = .Pending) ⦄ := by
  unfold AnswerJob.step solve.step
  simp only [rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.allocate]
  step with prepare_registers registers draft.width room as ⟨allocated, atRegisters⟩
  obtain ⟨result, after⟩ := allocated
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, atRegisters.1]
  | Ok done =>
    cases done with
    | false =>
      obtain ⟨short, empty⟩ := atRegisters
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      simp [WP.spec_ok]
      exact ⟨short, empty⟩
    | true =>
      obtain ⟨complete, same⟩ := atRegisters
      change after = registers at same
      subst after
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.begin_match]
      simp
      step with matcher_start draft registers as ⟨matching, initial, pending, phase⟩
      exact .inr ⟨matching, rfl, complete, initial, pending, phase⟩

private abbrev nativeMemo := rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo

private theorem resumed_solved (matching next : NativeMatching)
    (nodes : Slice rwlog_native_graph.rwlog_term.view.Node) (credits : Usize)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume nativeMemo matching nodes 1#usize =
      .ok (.Solved, next, credits)) :
    next.phase = .Done .Solved := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.resume at returned
  cases ran : rwlog_native_answers.rwlog_term.unify.Unification.resume_loop nativeMemo matching nodes 1#usize with
  | vis eff cont => simp [ran] at returned
  | div => simp [ran] at returned
  | ret output =>
    obtain ⟨bindings, pending, occurs, phase, memo, remainder⟩ := output
    simp only [ran, bind_ok] at returned
    cases phase with
    | Pending | Left | Right | Occurs => simp at returned
    | Done status =>
      have fields := Result.ok_injective returned
      have solved : status = .Solved := congrArg Prod.fst fields
      have state : ({ bindings, pending, occurs, phase := .Done status, memo } : NativeMatching) = next :=
        congrArg (fun result => result.2.1) fields
      rw [← state, solved]

def initialReadback (terms : Terms) (bindings : Registers) : Readback :=
  { terms
    cursor := ⟨core.default.DefaultUsize.default, core.default.DefaultUsize.default⟩
    output := {
      seen := []
      row := { width := 0#usize, visible_width := 0#usize, columns := alloc.vec.Vec.new _, constraints := alloc.vec.Vec.new _ }
      reifier := {
        pending := alloc.vec.Vec.new _
        store := {
          scope := .Bound bindings
          nodes := []
          «variables» := []
          arena := {
            nodes := alloc.vec.Vec.new _
            widths := alloc.vec.Vec.new _
            ids := ⟨alloc.vec.Vec.new _⟩
            symbols := alloc.vec.Vec.new _
            symbol_ids := ⟨alloc.vec.Vec.new _⟩ } } } } }

private theorem readback_new (terms : Terms) (bindings : Registers) :
    Readback.new (.Bound bindings) terms = .ok (initialReadback terms bindings) := by
  simp [Readback.new, Reifier.new, rwlog_native_graph.arena.Arena.new,
    std.collections.hash.set.HashSetTRandomStateGlobal.new, std.collections.hash.map.HashMapKVRandomStateGlobal.new,
    native_storage.Index.new, native_storage.Model.new, readback.RowCursor.Insts.CoreDefaultDefault.default,
    Answer.unit, initialReadback]

/-- Successful native matching installs the very register bank returned
by the actual one-credit matcher in the live readback cursor. -/
theorem step_match_solved (arena : Arena) (terms : Terms) (matching next : NativeMatching) (credits : Usize)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume nativeMemo matching
      (alloc.vec.Vec.deref arena.nodes) 1#usize = .ok (.Solved, next, credits)) :
    AnswerJob.step ⟨.Solve (.Match (terms, matching))⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Read (initialReadback terms next.bindings))⟩), arena) := by
  have finished := resumed_solved matching next _ credits returned
  have dispatched :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.match_step
        arena (terms, matching) 1#usize = .ok (.Ok .Solved, arena, (terms, next)) := by
    simp [rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.match_step,
      rwlog_native_graph.arena.Arena.impl.nodes, returned]
  have bindingsReturned : rwlog_native_answers.rwlog_term.unify.take_solved_bindings
      rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo next =
      .ok (some next.bindings) := by
    simp [rwlog_native_answers.rwlog_term.unify.take_solved_bindings,
      rwlog_native_answers.rwlog_term.unify.Unification.into_bindings, finished]
  have beginRead :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.begin_read
        arena (terms, next) = .ok (.Ok (initialReadback terms next.bindings), arena) := by
    simp [rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.begin_read,
      bindingsReturned, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, readback_new]
  have solved : solve.step
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer
      arena (.Match (terms, matching)) = .ok (.Ok (.Pending (.Read (initialReadback terms next.bindings))), arena) := by
    simp [solve.step, dispatched, core.result.Result.Insts.CoreOpsTry.branch, beginRead]
  exact AnswerJob.solve_result arena arena solved

end RwLogVerified.NativeEquation
