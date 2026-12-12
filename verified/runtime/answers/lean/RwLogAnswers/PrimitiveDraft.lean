import RwLogAnswers.JoinAssembly
import RwLogVerified.ArenaCanonical
import RwLogVerified.GraphArenaStorage
import RwLogVerified.Runtime.Term.Locals

/-! Primitive equations and domain guards enter the same answer controller
with their original scoped term handles. -/

open Aeneas Aeneas.Std Result rwlog_answers RwLog

namespace RwLogAnswers.PrimitiveDraft

open JoinAssembly (NativeDraft NativeView Reserves push_spec decodedDraft)

def EquationAt (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (out : core.result.Result Unit AnswerError × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok _ => out.2.terms = draft.terms ∧
    out.2.equations.val = draft.equations.val ++ [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)] ∧
    ∃ l r, leftWidth = some l ∧ rightWidth = some r ∧ out.2.width.val = max l.val r.val

theorem equation_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize) :
    assemble.equation native draft left right leftWidth rightWidth ⦃ out =>
      EquationAt draft left right leftWidth rightWidth out ⦄ := by
  unfold assemble.equation
  cases leftWidth with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, EquationAt]
  | some l =>
    cases rightWidth with
    | none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, EquationAt]
    | some r =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        rwlog_answers.«at»]
      have choose :
          (if l < r then ok r else ok l) ⦃ width => width.val = max l.val r.val ⦄ := by
        split
        · apply (WP.spec_ok _).mpr
          exact (max_eq_right (by scalar_tac)).symm
        · apply (WP.spec_ok _).mpr
          exact (max_eq_left (by scalar_tac)).symm
      refine WP.spec_bind choose ?_
      intro width widthAt
      step with push_spec native law draft.equations (⟨left, 0#usize⟩, ⟨right, 0#usize⟩)
        as ⟨result, stored, written⟩
      cases result with
      | Err _ => trivial
      | Ok _ => exact ⟨rfl, written, l, r, rfl, rfl, widthAt⟩

theorem domain_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (condition : Usize) (width : Option Usize) :
    assemble.domain native draft condition width ⦃ (result, after) =>
      match result with
      | .Err _ => True
      | .Ok _ => width = some after.width ∧ after.equations = draft.equations ∧
        after.terms.columns = draft.terms.columns ∧
        after.terms.constraints.val = draft.terms.constraints.val ++ [⟨condition, 0#usize⟩] ⦄ := by
  unfold assemble.domain
  cases width with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
  | some width =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, rwlog_answers.«at», Std.bind_ok]
    step with push_spec native law draft.terms.constraints ⟨condition, 0#usize⟩ as ⟨result, stored, written⟩
    cases result with
    | Err _ => trivial
    | Ok _ => exact written

def Covers (columns : List Column) (indices : List Nat) : Prop :=
  (∀ col ∈ columns, col.1 ∈ indices ∧ col.2 = .var col.1) ∧
    ∀ id ∈ indices, (id, .var id) ∈ columns

private theorem covers_exact {columns : List Column} {indices : List Nat}
    (covered : Covers columns indices) (witness external : Assignment) :
    ColumnsAt columns witness external ↔ ∀ slot ∈ indices, witness slot = external slot := by
  constructor
  · exact fun columns slot read => columns (slot, .var slot) (covered.2 slot read)
  · intro agrees column read
    have info := covered.1 column read
    rw [info.2]
    exact agrees column.1 info.1

/-- A prepared primitive equation uses the two original decoded roots
and has precisely their equality as its draft relation. -/
theorem equation_draft_exact {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (term : NativeView → Pat) (lhs rhs : Pat)
    (leftAt : term ⟨left, 0#usize⟩ = lhs) (rightAt : term ⟨right, 0#usize⟩ = rhs)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns (lhs.vars ++ rhs.vars))
    (interpretation : Interp) :
    assemble.equation native draft left right leftWidth rightWidth ⦃ (result, after) =>
      result = .Ok () → ∀ external,
        (decodedDraft term after).ValidInterp interpretation external ↔ lhs.bind external = rhs.bind external ⦄ := by
  refine WP.spec_mono (equation_spec native law draft left right leftWidth rightWidth) ?_
  rintro ⟨result, after⟩ certified finished external
  change result = .Ok () at finished
  subst result
  obtain ⟨terms, equations, _⟩ := certified
  change after.terms = draft.terms at terms
  have shape : (decodedDraft term after).equations = [(lhs, rhs)] := by
    simp [decodedDraft, equations, empty.1, leftAt, rightAt]
  have sameColumns : (decodedDraft term after).columns = (decodedDraft term draft).columns := by
    simp [decodedDraft, terms]
  have noGuards : (decodedDraft term after).constraints = [] := by
    simp [decodedDraft, terms, empty.2]
  constructor
  · rintro ⟨witness, unifies, columns, _⟩
    have holds : lhs.bind witness = rhs.bind witness := unifies (lhs, rhs) (by rw [shape]; simp)
    have agreement := (covers_exact covered witness external).mp (sameColumns ▸ columns)
    have lhsEq := Term.bind_congr (t := lhs) (fun slot used => agreement slot (List.mem_append_left _ used))
    have rhsEq := Term.bind_congr (t := rhs) (fun slot used => agreement slot (List.mem_append_right _ used))
    exact lhsEq.symm.trans (holds.trans rhsEq)
  · intro equality
    refine ⟨external, ?_, ?_, ?_⟩
    · rw [shape]
      intro pair present
      obtain rfl := List.mem_singleton.mp present
      exact equality
    · rw [sameColumns]
      exact (covers_exact covered external external).mpr (fun _ _ => rfl)
    · simp [ConstraintsAtInterp, noGuards]

theorem domain_draft_exact {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (guard : Usize) (width : Option Usize) (term : NativeView → Pat) (condition : Pat)
    (guardAt : term ⟨guard, 0#usize⟩ = condition)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns condition.vars) (interpretation : Interp) :
    assemble.domain native draft guard width ⦃ (result, after) =>
      result = .Ok () → ∀ external,
        (decodedDraft term after).ValidInterp interpretation external ↔ condition.bind external ∈ interpretation ⦄ := by
  refine WP.spec_mono (domain_spec native law draft guard width) ?_
  rintro ⟨result, after⟩ certified finished external
  change result = .Ok () at finished
  subst result
  obtain ⟨_, equations, columns, guardList⟩ := certified
  have sameColumns : (decodedDraft term after).columns = (decodedDraft term draft).columns := by
    simp [decodedDraft, columns]
  have oneGuard : (decodedDraft term after).constraints = [condition] := by
    simp [decodedDraft, guardList, empty.2, guardAt]
  constructor
  · rintro ⟨witness, _, saved, checked⟩
    have agreement := (covers_exact covered witness external).mp (sameColumns ▸ saved)
    have holdsConstraint := checked condition (by rw [oneGuard]; simp)
    rwa [Term.bind_congr agreement] at holdsConstraint
  · intro holdsConstraint
    refine ⟨external, ?_, ?_, ?_⟩
    · simp [Eqns.Unifies, decodedDraft, equations, empty.1]
    · rw [sameColumns]
      exact (covers_exact covered external external).mpr (fun _ _ => rfl)
    · simpa [ConstraintsAtInterp, oneGuard] using holdsConstraint

/-- The cached widths and actual initializer cover all local slots needed
by matching, including those absent from one of the roots. -/
theorem equation_scope_adequate {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    {nodes : RwLogVerified.GraphAdapterState.Nodes} {names : List Sym}
    (widths : List (Option Usize)) (index : RwLogVerified.ArenaInterning.WidthIndex nodes widths)
    (draft : NativeDraft) (left right : Usize) (lhs rhs : Pat)
    (leftAt : RwLogVerified.GraphAdapterState.PatternAt nodes names left lhs)
    (rightAt : RwLogVerified.GraphAdapterState.PatternAt nodes names right rhs)
    (fits : ∀ slot ∈ lhs.vars ++ rhs.vars, slot < Usize.max) :
    assemble.equation native draft left right widths[left.val]?.join widths[right.val]?.join ⦃ (outcome, after) =>
      outcome = .Ok () → ∀ slot ∈ lhs.vars ++ rhs.vars, slot < after.width.val ⦄ := by
  obtain ⟨l, readLeft, coverLeft⟩ := RwLogVerified.GraphArenaStorage.width_covers_pattern leftAt index
    (fun slot present => fits slot (List.mem_append_left _ present))
  obtain ⟨r, readRight, coverRight⟩ := RwLogVerified.GraphArenaStorage.width_covers_pattern rightAt index
    (fun slot present => fits slot (List.mem_append_right _ present))
  refine WP.spec_mono (equation_spec native law draft left right _ _) ?_
  rintro ⟨result, after⟩ observed finished slot present
  change result = .Ok () at finished
  subst result
  obtain ⟨_, _, l', r', sameLeft, sameRight, width⟩ := observed
  rw [readLeft] at sameLeft
  rw [readRight] at sameRight
  obtain rfl := Option.some.inj sameLeft
  obtain rfl := Option.some.inj sameRight
  change after.width.val = max l.val r.val at width
  rw [width]
  exact (List.mem_append.mp present).elim
    (fun inLeft => (coverLeft _).mp (Nat.le_max_left _ _) slot inLeft)
    (fun inRight => (coverRight _).mp (Nat.le_max_right _ _) slot inRight)

/-- The assembled equality remains the relation observed by the shared
native answer controller after suspension. -/
theorem ready_equation {Space S Reg M R Native : Type}
    {storage : assemble.Reserve Space} (reserves : Reserves storage)
    (draft assembled : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (made : assemble.equation storage draft left right leftWidth rightWidth = .ok (.Ok (), assembled))
    (term : NativeView → Pat) (lhs rhs : Pat)
    (leftAt : term ⟨left, 0#usize⟩ = lhs) (rightAt : term ⟨right, 0#usize⟩ = rhs)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns (lhs.vars ++ rhs.vars))
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (interpretation : Interp) (law : SolveFlow.SolverAtInterp native model interpretation)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term assembled) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        SolveFlow.ObservesInterp model interpretation after value external ↔ lhs.bind external = rhs.bind external ⦄ := by
  apply SolveFlow.ready_observes_interp native model interpretation _ law began run
  have meaning := equation_draft_exact storage reserves draft left right leftWidth rightWidth term lhs rhs
    leftAt rightAt empty covered interpretation
  rw [made, WP.spec_ok] at meaning
  exact meaning rfl

theorem domain_scope_adequate {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    {nodes : RwLogVerified.GraphAdapterState.Nodes} {names : List Sym}
    (widths : List (Option Usize)) (index : RwLogVerified.ArenaInterning.WidthIndex nodes widths)
    (draft : NativeDraft) (guard : Usize) (condition : Pat)
    (decoded : RwLogVerified.GraphAdapterState.PatternAt nodes names guard condition)
    (fits : ∀ slot ∈ condition.vars, slot < Usize.max) :
    assemble.domain native draft guard widths[guard.val]?.join ⦃ (outcome, after) =>
      outcome = .Ok () → ∀ slot ∈ condition.vars, slot < after.width.val ⦄ := by
  obtain ⟨width, stored, covers⟩ := RwLogVerified.GraphArenaStorage.width_covers_pattern decoded index fits
  refine WP.spec_mono (domain_spec native law draft guard _) ?_
  rintro ⟨outcome, after⟩ checked completed
  change outcome = .Ok () at completed
  subst outcome
  have read : widths[guard.val]?.join = some after.width := checked.1
  rw [stored] at read
  have exactWidth := Option.some.inj read
  rw [← exactWidth]
  exact (covers width.val).mp (Nat.le_refl _)

/-- A primitive domain uses the same scoped readback and answer
observation as other matching drafts. -/
theorem ready_domain {Space S Reg M R Native : Type}
    {storage : assemble.Reserve Space} (reserves : Reserves storage)
    (draft assembled : NativeDraft) (guard : Usize) (width : Option Usize)
    (made : assemble.domain storage draft guard width = .ok (.Ok (), assembled))
    (term : NativeView → Pat) (condition : Pat)
    (guardAt : term ⟨guard, 0#usize⟩ = condition)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns condition.vars)
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (interpretation : Interp) (law : SolveFlow.SolverAtInterp native model interpretation)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term assembled) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        SolveFlow.ObservesInterp model interpretation after value external ↔
          condition.bind external ∈ interpretation ⦄ := by
  apply SolveFlow.ready_observes_interp native model interpretation _ law began run
  have meaning := domain_draft_exact storage reserves draft guard width term condition guardAt empty covered interpretation
  rw [made, WP.spec_ok] at meaning
  exact meaning rfl

abbrev RawLocal := Usize × Usize

def localColumn (entry : RawLocal) : Usize × NativeView :=
  (entry.1, ⟨entry.2, 0#usize⟩)

structure QueueAt {Slots : Type} (native : assemble.OrderedLocals Slots) (items : Slots → Set RawLocal) : Prop where
  next : ∀ before, native.next_local before ⦃ (selected, after) =>
    match selected with
    | none => items before = ∅ ∧ items after = ∅
    | some entry => entry ∈ items before ∧ items after = items before \ {entry} ∧
        ∀ pending ∈ items after, entry.1.val ≤ pending.1.val ⦄

def EmitsAt {Slots : Type} (items : Slots → Set RawLocal) (before : Slots) (draft : NativeDraft)
    (out : core.result.Result Bool AnswerError × NativeDraft × Slots) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok true => out.2.1 = draft ∧ items before = ∅ ∧ items out.2.2 = ∅
  | .Ok false => ∃ entry, entry ∈ items before ∧ items out.2.2 = items before \ {entry} ∧
      (∀ pending ∈ items out.2.2, entry.1.val ≤ pending.1.val) ∧ out.2.1.width = draft.width ∧
      out.2.1.equations = draft.equations ∧ out.2.1.terms.constraints = draft.terms.constraints ∧
      out.2.1.terms.columns.val = draft.terms.columns.val ++ [localColumn entry]

theorem emit_spec {Space Slots : Type} (storage : assemble.Reserve Space) (queue : assemble.OrderedLocals Slots)
    (reserves : Reserves storage) (items : Slots → Set RawLocal) (exactQueue : QueueAt queue items)
    (draft : NativeDraft) (ordered : Slots) :
    assemble.emit_local storage queue draft ordered ⦃ out => EmitsAt items ordered draft out ⦄ := by
  unfold assemble.emit_local
  step with exactQueue.next ordered as ⟨selected, rest, known⟩
  cases selected with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, known.1, known.2⟩
  | some entry =>
    obtain ⟨slot, id⟩ := entry
    simp only [rwlog_answers.«at», Std.bind_ok]
    step with push_spec storage reserves draft.terms.columns (slot, ⟨id, 0#usize⟩)
      as ⟨result, after, written⟩
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, EmitsAt]
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      exact ⟨(slot, id), known.1, known.2.1, known.2.2, rfl, rfl, rfl, written⟩

/-- The primitive job drains the collected slots through this native
emitter before handing the draft to the equation or domain operation. -/
inductive Drained {Space Slots : Type} (storage : assemble.Reserve Space) (queue : assemble.OrderedLocals Slots) :
    Slots → NativeDraft → NativeDraft → Prop where
  | done {before after : Slots} {draft final : NativeDraft} :
    assemble.emit_local storage queue draft before = .ok (.Ok true, final, after) →
    Drained storage queue before draft final
  | next {before after : Slots} {draft updated final : NativeDraft} :
    assemble.emit_local storage queue draft before = .ok (.Ok false, updated, after) →
    Drained storage queue after updated final →
    Drained storage queue before draft final

theorem Drained.exact {Space Slots : Type} {storage : assemble.Reserve Space} {queue : assemble.OrderedLocals Slots}
    {items : Slots → Set RawLocal} (reserves : Reserves storage) (exactQueue : QueueAt queue items)
    {initial : Slots} {draft final : NativeDraft} (drained : Drained storage queue initial draft final) :
    final.width = draft.width ∧ final.equations = draft.equations ∧
      final.terms.constraints = draft.terms.constraints ∧ ∀ column,
        column ∈ final.terms.columns.val ↔ column ∈ draft.terms.columns.val ∨
          ∃ entry ∈ items initial, localColumn entry = column := by
  induction drained with
  | @done before after draft final ran =>
    have computed := emit_spec storage queue reserves items exactQueue draft before
    rw [ran, WP.spec_ok] at computed
    obtain ⟨same, exhausted, _⟩ := computed
    change final = draft at same
    subst final
    exact ⟨rfl, rfl, rfl, by simp [exhausted]⟩
  | @next before after draft updated final ran _ ih =>
    have computed := emit_spec storage queue reserves items exactQueue draft before
    rw [ran, WP.spec_ok] at computed
    obtain ⟨entry, popped, smaller, _, width, equations, guards, picked⟩ := computed
    refine ⟨ih.1.trans width, ih.2.1.trans equations, ih.2.2.1.trans guards, ?_⟩
    intro column
    rw [ih.2.2.2, picked, List.mem_append, List.mem_singleton, smaller]
    constructor
    · rintro ((prior | rfl) | ⟨found, h, equal⟩)
      · exact .inl prior
      · exact .inr ⟨entry, popped, rfl⟩
      · exact .inr ⟨found, h.1, equal⟩
    · rintro (prior | ⟨found, present, equal⟩)
      · exact .inl (.inl prior)
      · by_cases same : found = entry
        · subst found
          exact .inl (.inr equal.symm)
        · exact .inr ⟨found, ⟨present, same⟩, equal⟩

def UniqueSlots (items : Set RawLocal) : Prop :=
  ∀ lhs ∈ items, ∀ rhs ∈ items, lhs.1 = rhs.1 → lhs = rhs

theorem canonical_slots_unique {nodes : Slice RwLogVerified.Runtime.Term.Node} {symbol : Nat → Sym}
    (arena : RwLogVerified.Runtime.Term.CanonicalArena nodes symbol) (items : Set RawLocal)
    (indexed : ∀ entry ∈ items, nodes.val[entry.2.val]? = some (.Var entry.1)) :
    UniqueSlots items := by
  rintro ⟨lhs, a⟩ here ⟨rhs, b⟩ there same
  change lhs = rhs at same
  subst rhs
  exact congrArg (lhs, ·) (arena.uniqueNode (indexed (lhs, a) here) (indexed (lhs, b) there))

/-- Removing the minimum of the unique slot set appends a strictly
increasing column. The resulting row can use indexed lookups. -/
theorem Drained.ordered {Space Slots : Type} {storage : assemble.Reserve Space}
    {queue : assemble.OrderedLocals Slots} {items : Slots → Set RawLocal}
    (reserves : Reserves storage) (exactQueue : QueueAt queue items)
    {initial : Slots} {draft final : NativeDraft} (drained : Drained storage queue initial draft final)
    (unique : UniqueSlots (items initial))
    (sorted : draft.terms.columns.val.Pairwise (fun lhs rhs => lhs.1.val < rhs.1.val))
    (beforeHeap : ∀ col ∈ draft.terms.columns.val, ∀ entry ∈ items initial, col.1.val < entry.1.val) :
    final.terms.columns.val.Pairwise (fun lhs rhs => lhs.1.val < rhs.1.val) := by
  induction drained with
  | @done before after draft final ran =>
    have computed := emit_spec storage queue reserves items exactQueue draft before
    rw [ran, WP.spec_ok] at computed
    have same : final = draft := computed.1
    simpa [same] using sorted
  | @next before after draft updated final ran _ ih =>
    have computed := emit_spec storage queue reserves items exactQueue draft before
    rw [ran, WP.spec_ok] at computed
    obtain ⟨entry, popped, smaller, minimum, _, _, _, picked⟩ := computed
    have laterUnique : UniqueSlots (items after) := by
      rw [smaller]
      exact fun lhs left rhs right => unique lhs left.1 rhs right.1
    have laterSorted : updated.terms.columns.val.Pairwise (fun lhs rhs => lhs.1.val < rhs.1.val) := by
      rw [picked, List.pairwise_append]
      refine ⟨sorted, by simp, ?_⟩
      intro lhs present right selected
      obtain rfl := List.mem_singleton.mp selected
      exact beforeHeap lhs present entry popped
    apply ih laterUnique laterSorted
    intro col observed item queued
    have still : item ∈ items before \ {entry} := smaller ▸ queued
    rw [picked, List.mem_append, List.mem_singleton] at observed
    rcases observed with older | rfl
    · exact beforeHeap col older item still.1
    · have neverEqual : entry.1.val ≠ item.1.val := by
        intro equal
        have same := unique entry popped item still.1 (UScalar.val_eq_imp _ _ equal)
        exact still.2 (Set.mem_singleton_iff.mpr same.symm)
      exact Nat.lt_of_le_of_ne (minimum item queued) neverEqual

/-- A drained slot scan provides the precise primitive column contract,
with no additional coordinates and no missing source variables. -/
theorem drained_covers {Space Slots : Type} {storage : assemble.Reserve Space} {queue : assemble.OrderedLocals Slots}
    {items : Slots → Set RawLocal} (reserves : Reserves storage) (exactQueue : QueueAt queue items)
    {initial : Slots} {draft final : NativeDraft} (drained : Drained storage queue initial draft final)
    (initiallyEmpty : draft.terms.columns.val = [])
    {nodes : Slice RwLogVerified.Runtime.Term.Node} {roots : List (Usize × Pat)} {symbol : Nat → Sym}
    {width : Nat} (inputs : ∀ root ∈ roots, RwLogVerified.Runtime.Term.GuardHead.TermIdAt nodes symbol width root.1 root.2)
    (captured : ∀ slot id, (slot, id) ∈ items initial ↔
      RwLogVerified.Runtime.Term.Locals.Reaches nodes (roots.map Prod.fst) id ∧
        nodes.val[id.val]? = some (.Var slot))
    (decode : NativeView → Pat)
    (reads : ∀ slot id : Usize, nodes.val[id.val]? = some (.Var slot) →
      decode ⟨id, 0#usize⟩ = .var slot.val) :
    Covers (decodedDraft decode final).columns (roots.flatMap (fun root => root.2.vars)) := by
  have columns := (drained.exact reserves exactQueue).2.2.2
  simp only [initiallyEmpty, List.not_mem_nil, false_or] at columns
  constructor
  · intro col present
    obtain ⟨native, stored, rfl⟩ := List.mem_map.mp present
    obtain ⟨⟨slot, id⟩, collected, rfl⟩ := (columns native).mp stored
    have fromRoot := (RwLogVerified.Runtime.Term.Locals.captured_variables inputs captured slot.val).mp
      ⟨slot, id, collected, rfl⟩
    exact ⟨List.mem_flatMap.mpr fromRoot, reads slot id ((captured slot id).mp collected).2⟩
  · intro index needed
    obtain ⟨slot, id, present, same⟩ :=
      (RwLogVerified.Runtime.Term.Locals.captured_variables inputs captured index).mpr (List.mem_flatMap.mp needed)
    have stored := (columns (localColumn (slot, id))).mpr ⟨(slot, id), present, rfl⟩
    have read := reads slot id ((captured slot id).mp present).2
    exact List.mem_map.mpr ⟨localColumn (slot, id), stored, by simp [localColumn, read, same]⟩

end RwLogAnswers.PrimitiveDraft
