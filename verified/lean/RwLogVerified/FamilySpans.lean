import RwLogVerified.FamilyCertificate
import RwLogVerified.FamilyViews
import RwLogVerified.DirectReference.FusionSemantics
import RwLogVerified.DirectReference.LeafRows
import RwLogVerified.DirectReference.ReadHeap

/-! The native family compiler uses the same dynamically scoped rows,
unification and readback as the protected reference. -/
namespace RwLogVerified.FamilySpans

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View deref_list)
open SourceCertificate (returnedBind)
open DirectReference

abbrev Rows := alloc.vec.Vec (Option machine.Row)
abbrev Nodes := alloc.vec.Vec Node
abbrev Guards := alloc.vec.Vec Usize

private def RowAt (spell : Nat → Sym) (M : Interp) (arena : family_spans.SpanArena)
    (row : machine.Row) (rel : PRel) : Prop :=
  ∃ dense, RowSpanAt arena.nodes.deref spell arena.guards.val row dense ∧ dense.denAt M = rel

private theorem RowAt.kept {spell M row rel} {before after : family_spans.SpanArena}
    (old : RowAt spell M before row rel) (nodes : Keeps before.nodes.deref after.nodes.deref)
    (guards : before.guards.val <+: after.guards.val) : RowAt spell M after row rel := by
  obtain ⟨dense, decoded, meaning⟩ := old
  exact ⟨dense, decoded.kept nodes guards, meaning⟩

private def ReaderPlan (input : machine.Input) (nodes : Nodes) (guards : Guards)
    (reader : readback.Readback) (spell : Nat → Sym) (M : Interp) (expected : PRel) : Prop :=
  ∃ (ctx : ReadContext) (original : Span) (lhs rhs : View)
      (firstRange secondRange : readback.GuardRange) (first second : List Pat) (rank : View → Nat),
    ctx.base = nodes.deref ∧ ctx.spell = spell ∧
    ReaderStart reader ctx.scope lhs rhs firstRange secondRange guards.len ∧
    ReadOrder ctx rank ∧ ctx.Well ∧ input.terms.deref = ctx.source ∧
    ctx.Input lhs original.l ∧ ctx.Input rhs original.r ∧
    GuardRangeAt ctx input guards.val firstRange first ∧
    GuardRangeAt ctx input guards.val secondRange second ∧
    original.c = first ++ second ∧ original.denAt M = expected

private def ReadingAt (input : machine.Input) (arena : family_spans.SpanArena)
    (reader : readback.Readback) (spell : Nat → Sym) (M : Interp) (expected : PRel) : Prop :=
  ∃ start nodes guards n, Topological nodes.deref ∧
    ReaderPlan input nodes guards start spell M expected ∧
    ReadRun input start nodes guards n reader arena.nodes arena.guards ∧
    ReadRunRoom input start nodes guards n

private theorem reading_start {input reader spell M expected} {arena : family_spans.SpanArena}
    (topological : Topological arena.nodes.deref)
    (plan : ReaderPlan input arena.nodes arena.guards reader spell M expected) :
    ReadingAt input arena reader spell M expected :=
  ⟨reader, arena.nodes, arena.guards, 0, topological, plan, .root _ _ _, ReadRunRoom.zero⟩

private theorem reading_step {input before after spell M expected} {arena next : family_spans.SpanArena}
    (known : ReadingAt input arena before spell M expected)
    (space : ReaderRoom before arena.nodes arena.guards)
    (executed : before.step input arena.nodes arena.guards = .ok (.Pending, after, next.nodes, next.guards)) :
    ReadingAt input next after spell M expected := by
  obtain ⟨start, nodes, guards, n, topology, plan, actual, room⟩ := known
  exact ⟨start, nodes, guards, n + 1, topology, plan, actual.step executed, room.step actual space⟩

private theorem reading_ready {input before after row spell M expected} {arena next : family_spans.SpanArena}
    (known : ReadingAt input arena before spell M expected)
    (space : ReaderRoom before arena.nodes arena.guards)
    (executed : before.step input arena.nodes arena.guards = .ok (.Ready row, after, next.nodes, next.guards)) :
    Topological next.nodes.deref ∧ RowAt spell M next row expected := by
  obtain ⟨start, nodes, guards, _, topology, plan, actual, room⟩ := known
  obtain ⟨ctx, original, lhs, rhs, firstRange, secondRange, first, second, rank,
    sameNodes, sameSpell, initialized, order, well, source, left, right, firstAt, secondAt, joined, meaning⟩ := plan
  obtain ⟨dense, decoded, bound, _, topological, _⟩ :=
    read_span_ready ctx input start nodes guards lhs rhs firstRange secondRange original first second rank
      order well source initialized (sameNodes ▸ Keeps.refl _) topology left right firstAt secondAt joined
      actual room space executed
  exact ⟨topological, dense, sameSpell ▸ decoded, (span_scope_denotation bound M).trans meaning⟩

private theorem source_plan {input tape spell M pc expr reader} {compiler : family_spans.SpanCompiler}
    (atInput : LeafInputAt spell tape input) (typed : SourceCertificate.ExprAt tape pc expr)
    (created : compiler.source input pc = .ok (some (.Read reader))) :
    ReaderPlan input compiler.arena.nodes compiler.arena.guards reader spell M
      (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr)) := by
  cases typed with
  | @span _ raw left right window record shape =>
    have instruction : input.instructions.val[pc.val]? = some (.Span left right window) := by
      rw [atInput.instructions]
      exact record
    simp only [family_spans.SpanCompiler.source, TableScan.read_vec, bind_ok, instruction,
      readback.GuardRange.empty] at created
    obtain ⟨actual, built, reported⟩ := returnedBind created
    obtain rfl := family_spans.Job.Read.inj (Option.some.inj (Result.ok_injective reported))
    let ctx := leafReadContext spell tape compiler.arena.nodes.deref
    let original := SourceCertificate.sourceSpan raw
    obtain ⟨lhs, rhs⟩ := leaf_ports_at spell tape compiler.arena.nodes.deref raw left right window false shape
    have initialized := readback_new_spec .Source ⟨left, 0#usize⟩ ⟨right, 0#usize⟩
      ⟨window.first, window.end, 0#usize⟩ ⟨0#usize, 0#usize, 0#usize⟩ compiler.arena.guards.len
    rw [built, WP.spec_ok] at initialized
    have firstAt : GuardRangeAt ctx input compiler.arena.guards.val
        ⟨window.first, window.end, 0#usize⟩ (raw.c.val.map SourceCertificate.rawPattern) :=
      source_guard_range ctx input compiler.arena.guards.val tape raw left right window shape
        rfl rfl rfl atInput.guards
    refine ⟨ctx, original, _, _, _, _, _, [], _, rfl, rfl, initialized, .source rfl, atInput.spells,
      atInput.terms, lhs, rhs, firstAt, ⟨by simp, by simp⟩, by simp [original, SourceCertificate.sourceSpan], rfl⟩
  | zero record | or record _ _ _ _ | and record _ _ _ _ | seq record _ _ _ _ | conv record _ _ | call record _ _ =>
    simp [family_spans.SpanCompiler.source, TableScan.read_vec, atInput.instructions, record] at created

private theorem fusion_plan {input operation first second spell M a b width job reader} {symbols : Slice String}
    {arena : family_spans.SpanArena}
    (widthAt : width.val = first.width.val + second.width.val)
    (left : RowSpanAt arena.nodes.deref spell arena.guards.val first a)
    (right : RowSpanAt arena.nodes.deref spell arena.guards.val second b)
    (kind : operation ≠ .Union)
    (loaded : job.state.bindings.val.length = width.val)
    (decision : Runtime.Term.DecisionAt arena.nodes.deref spell width
      (fusionEquations operation first second) job .Solved)
    (ranked : ∃ θ rank, Runtime.Term.RankedMatch arena.nodes.deref spell job.state θ rank)
    (started : machine.fused_readback operation first second job.state.bindings arena.guards.len = .ok (some reader)) :
    ReaderPlan input arena.nodes arena.guards reader spell M (fusionDenotation operation M a b) := by
  obtain ⟨ctx, original, firstGuards, secondGuards, atScope⟩ :=
    match_solved_arena_span input arena.nodes arena.guards operation first second symbols widthAt left right
      kind loaded decision
  obtain ⟨θ, rank, correct⟩ := ranked
  have modeled : Runtime.Term.RankedMatch ctx.base ctx.spell job.state θ rank := by
    rw [atScope.arena, atScope.spelling]
    exact correct
  obtain ⟨readRank, readOrder⟩ := solved_bank_read_order ctx job.state atScope.scope atScope.well modeled
  have receipt := fused_readback_spec operation first second job.state.bindings arena.guards.len kind
  rw [started, WP.spec_ok] at receipt
  obtain ⟨actual, same, initialized⟩ := receipt
  obtain rfl := Option.some.inj same
  rw [← atScope.scope] at initialized
  exact ⟨ctx, original, _, _, _, _, firstGuards, secondGuards, readRank, atScope.arena,
    atScope.spelling, initialized, readOrder, atScope.well, atScope.source, atScope.left, atScope.right,
    atScope.firstAt, atScope.secondAt, atScope.split, atScope.meaning M⟩

private structure Context where
  tape : source.SourceTape
  scope : ground.Scope
  claim : family.FamilyClaim
  raw : SourceCertificate.RawProgram
  query : SourceCertificate.RawExpr
  spell : Nat → Sym
  decode : Nat → GTerm
  source : SourceCertificate.SourceAt raw query tape
  ground : GroundCertificate.ScopeAt tape scope spell decode (DirectReference.sourceProgram raw).sorts
  bodies : tape.bodies.val = scope.input.bodies.val
  checked : FamilyCertificate.CheckedPrefix scope claim .Accepted

private def Context.model (ctx : Context) : Interp := (DirectReference.sourceProgram ctx.raw).sorts.interp

private def Context.pairs (ctx : Context) : Nat → PRel :=
  FamilyCertificate.pairs ctx.tape ctx.model ctx.spell ctx.decode ctx.claim.table ctx.claim.entries.val

private def RowsAt (ctx : Context) (arena : family_spans.SpanArena) : Prop :=
  ∀ {index row entry expr}, arena.rows.val[index]? = some (some row) →
    ctx.claim.entries.val[index]? = some entry → SourceCertificate.ExprAt ctx.tape entry.instruction expr →
    RowAt ctx.spell ctx.model arena row (ctx.pairs index)

private def MatchingAt (ctx : Context) (arena : family_spans.SpanArena)
    (operation : machine.Binary) (first second : machine.Row) (job : rwlog_term.direct.Unifier)
    (expected : PRel) : Prop :=
  ∃ (width : Usize) (left right : Span), width.val = first.width.val + second.width.val ∧ operation ≠ .Union ∧
    RowSpanAt arena.nodes.deref ctx.spell arena.guards.val first left ∧
    RowSpanAt arena.nodes.deref ctx.spell arena.guards.val second right ∧
    Runtime.Term.MatchReadyAt arena.nodes.deref ctx.spell width (fusionEquations operation first second) job ∧
    fusionDenotation operation ctx.model left right = expected

private def AtCurrent (ctx : Context) (arena : family_spans.SpanArena) (holds : PRel → Prop) : Prop :=
  ∀ {entry expr}, ctx.claim.entries.val[arena.rows.val.length]? = some entry →
    SourceCertificate.ExprAt ctx.tape entry.instruction expr → holds (ctx.pairs arena.rows.val.length)

private def JobAt (ctx : Context) (arena : family_spans.SpanArena) : family_spans.Job → Prop
  | .Read reader => AtCurrent ctx arena (ReadingAt ctx.scope.input arena reader ctx.spell ctx.model)
  | .Match job operation first second => AtCurrent ctx arena (MatchingAt ctx arena operation first second job)

private def CompilerAt (ctx : Context) (compiler : family_spans.SpanCompiler) : Prop :=
  RowsAt ctx compiler.arena ∧ Topological compiler.arena.nodes.deref ∧
    (match compiler.job with
    | none => True
    | some job => JobAt ctx compiler.arena job)

private theorem rows_extend {ctx newRow} {before after : family_spans.SpanArena}
    (old : RowsAt ctx before)
    (nodes : Keeps before.nodes.deref after.nodes.deref)
    (guards : before.guards.val <+: after.guards.val)
    (extended : after.rows.val = before.rows.val ++ [newRow])
    (correct : ∀ row, newRow = some row →
      AtCurrent ctx before (RowAt ctx.spell ctx.model after row)) :
    RowsAt ctx after := by
  intro index row entry expr stored selected typed
  rw [extended] at stored
  by_cases prior : index < before.rows.val.length
  · rw [List.getElem?_append_left prior] at stored
    exact (old stored selected typed).kept nodes guards
  · have inside := (List.getElem?_eq_some_iff.mp stored).choose
    simp only [List.length_append, List.length_singleton] at inside
    have current : index = before.rows.val.length := by omega
    subst index
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at stored
    exact correct row (Option.some.inj stored) selected typed

private theorem rows_kept {ctx} {before after : family_spans.SpanArena}
    (old : RowsAt ctx before) (nodes : Keeps before.nodes.deref after.nodes.deref)
    (guards : before.guards.val <+: after.guards.val) (same : after.rows = before.rows) :
    RowsAt ctx after := by
  intro index row entry expr stored selected typed
  rw [same] at stored
  exact (old stored selected typed).kept nodes guards

private theorem Context.leaf (ctx : Context) : LeafInputAt ctx.spell ctx.tape ctx.scope.input :=
  ⟨ctx.ground.expressions.symm,
    Slice.ext _ _ (by simpa only [deref_list] using ctx.ground.terms.symm),
    ctx.ground.guards.symm, ctx.ground.spells⟩

private theorem start_source {ctx : Context} {entry : family.ClaimEntry} {expr reader} {compiler : family_spans.SpanCompiler}
    (stored : ctx.claim.entries.val[compiler.arena.rows.val.length]? = some entry)
    (typed : SourceCertificate.ExprAt ctx.tape entry.instruction expr)
    (created : compiler.source ctx.scope.input entry.instruction = .ok (some (.Read reader)))
    (topology : Topological compiler.arena.nodes.deref) :
    ReadingAt ctx.scope.input compiler.arena reader ctx.spell ctx.model
      (ctx.pairs compiler.arena.rows.val.length) := by
  have inside := (List.getElem?_eq_some_iff.mp stored).choose
  let id := Usize.ofNatCore compiler.arena.rows.val.length (inside.trans ctx.claim.entries.len.hmax)
  have meaning := FamilyCertificate.checked_entry_pairs ctx.source ctx.ground ctx.bodies ctx.checked
    (id := id) stored typed
  have plan := source_plan (M := ctx.model) ctx.leaf typed created
  have exactPlan : ReaderPlan ctx.scope.input compiler.arena.nodes compiler.arena.guards reader ctx.spell ctx.model
      (ctx.pairs compiler.arena.rows.val.length) := by
    change FamilyCertificate.pairs _ _ _ _ _ _ compiler.arena.rows.val.length = _ at meaning
    change ctx.pairs compiler.arena.rows.val.length = _ at meaning
    rw [meaning]
    cases typed with
    | span record shape => exact plan
    | zero record | or record _ _ _ _ | and record _ _ _ _ | seq record _ _ _ _ | conv record _ _ | call record _ _ =>
      simp [family_spans.SpanCompiler.source, TableScan.read_vec, ctx.leaf.instructions, record] at created
  exact reading_start topology exactPlan

private theorem row_value {arena : family_spans.SpanArena} {id : Usize} {row : machine.Row}
    (actual : arena.row id = .ok (some row)) : arena.rows.val[id.val]? = some (some row) := by
  simp only [family_spans.SpanArena.row, TableScan.read_vec, bind_ok] at actual
  cases found : arena.rows.val[id.val]? with
  | none => simp [found] at actual
  | some result => exact congrArg some (Result.ok_injective (by simpa only [found] using actual))

private theorem lookup_row {ctx : Context} {arena} {parent index : Usize}
    {entry : family.ClaimEntry} {expr row}
    (rows : RowsAt ctx arena)
    (parentAt : ctx.claim.entries.val[parent.val]? = some entry)
    (typed : SourceCertificate.ExprAt ctx.tape entry.instruction expr)
    (linked : FamilyCertificate.CircuitChild index entry.node)
    (returned : arena.row index = .ok (some row)) :
    index.val < parent.val ∧ RowAt ctx.spell ctx.model arena row (ctx.pairs index.val) := by
  obtain ⟨earlier, child, expression, found, atChild⟩ :=
    FamilyCertificate.checked_child_typed ctx.source ctx.ground.expressions ctx.bodies ctx.checked
      parentAt typed linked
  exact ⟨earlier, rows (row_value returned) found atChild⟩

private theorem start_fusion {ctx : Context} {id : Usize} {entry : family.ClaimEntry}
    {expr left right first second operation unifier}
    {compiler : family_spans.SpanCompiler}
    (rows : RowsAt ctx compiler.arena)
    (stored : ctx.claim.entries.val[id.val]? = some entry)
    (typed : SourceCertificate.ExprAt ctx.tape entry.instruction expr)
    (shape : (operation = .Compose ∧ ∃ key, entry.node = .Join left right key) ∨
      (operation = .Meet ∧ entry.node = .Meet left right))
    (lhs : compiler.arena.row left = .ok (some first))
    (rhs : compiler.arena.row right = .ok (some second))
    (booted : machine.begin_fusion operation first second = .ok (some unifier)) :
    MatchingAt ctx compiler.arena operation first second unifier (ctx.pairs id.val) := by
  have leftChild : FamilyCertificate.CircuitChild left entry.node := by
    rcases shape with ⟨_, _, node⟩ | ⟨_, node⟩ <;> simp [node, FamilyCertificate.CircuitChild]
  have rightChild : FamilyCertificate.CircuitChild right entry.node := by
    rcases shape with ⟨_, _, node⟩ | ⟨_, node⟩ <;> simp [node, FamilyCertificate.CircuitChild]
  obtain ⟨beforeLeft, a, checkedLeft, aMeaning⟩ := lookup_row rows stored typed leftChild lhs
  obtain ⟨beforeRight, b, checkedRight, bMeaning⟩ := lookup_row rows stored typed rightChild rhs
  obtain ⟨supported, width, widthAt, boot⟩ := begin_fusion_exact booted
  refine ⟨width, a, b, widthAt, supported, checkedLeft, checkedRight, .boot boot, ?_⟩
  rcases shape with ⟨rfl, key, node⟩ | ⟨rfl, node⟩
  · simp only [fusionDenotation, aMeaning, bMeaning]
    exact (FamilyCertificate.checked_join_pairs ctx.source ctx.ground ctx.bodies ctx.checked
      stored node beforeLeft beforeRight).symm
  · simp only [fusionDenotation, aMeaning, bMeaning, Context.pairs]
    conv_rhs =>
      rw [FamilyCertificate.pairs, stored]
      simp only [node, beforeLeft, beforeRight, and_self, ite_true]

private theorem alias_row {ctx : Context} {id : Usize} {entry : family.ClaimEntry} {expr child row} {compiler : family_spans.SpanCompiler}
    (rows : RowsAt ctx compiler.arena) (stored : ctx.claim.entries.val[id.val]? = some entry)
    (typed : SourceCertificate.ExprAt ctx.tape entry.instruction expr)
    (node : entry.node = .Alias child) (returned : compiler.arena.row child = .ok (some row)) :
    RowAt ctx.spell ctx.model compiler.arena row (ctx.pairs id.val) := by
  obtain ⟨earlier, value⟩ := lookup_row rows stored typed (by simp [node, FamilyCertificate.CircuitChild]) returned
  have same : ctx.pairs id.val = ctx.pairs child.val := by
    change FamilyCertificate.pairs _ _ _ _ _ _ id.val = _
    conv_lhs =>
      rw [FamilyCertificate.pairs, stored]
      simp only [node, earlier, ite_true]
    rfl
  rw [same]
  exact value

private theorem converse_row {ctx : Context} {id : Usize} {entry : family.ClaimEntry} {expr child row} {compiler : family_spans.SpanCompiler}
    (rows : RowsAt ctx compiler.arena) (stored : ctx.claim.entries.val[id.val]? = some entry)
    (typed : SourceCertificate.ExprAt ctx.tape entry.instruction expr)
    (node : entry.node = .Converse child) (returned : compiler.arena.row child = .ok (some row)) :
    RowAt ctx.spell ctx.model compiler.arena {row with left := row.right, right := row.left} (ctx.pairs id.val) := by
  obtain ⟨earlier, dense, known, meaning⟩ :=
    lookup_row rows stored typed (by simp [node, FamilyCertificate.CircuitChild]) returned
  refine ⟨dense.swap, ⟨known.right, known.left, known.guardCount, known.guardBound, known.guardAt⟩, ?_⟩
  change dense.swap.denAt _ = FamilyCertificate.pairs _ _ _ _ _ _ id.val
  conv_rhs =>
    rw [FamilyCertificate.pairs, stored]
    simp only [node, earlier, ite_true]
  change dense.swap.denAt ctx.model = (ctx.pairs child.val).inv
  rw [← meaning]
  ext ⟨first, second⟩
  simp only [Span.swap, Span.denAt, PRel.inv, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨σ, a, b, guards⟩ <;> exact ⟨σ, b, a, guards⟩

private theorem reader_room {reader : readback.Readback} {nodes : Nodes} {guards : Guards}
    (checked : reader.has_room nodes.deref guards.deref = .ok true) : ReaderRoom reader nodes guards := by
  simp only [readback.Readback.has_room, lift, bind_ok] at checked
  split at checked
  · rename_i stack
    split at checked
    · rename_i names
      split at checked
      · rename_i memo
        split at checked
        · rename_i values
          split at checked
          · rename_i nodeRoom
            have last : guards.deref.len < core.num.Usize.MAX := of_decide_eq_true (Result.ok_injective checked)
            have first := (Runtime.Term.checked_add_has_room reader.reifier.stack.len 3#usize).mp stack
            have cap : core.num.Usize.MAX.val = Usize.max := by scalar_tac
            have nodesBound : nodes.deref.val.length < Usize.max := by scalar_tac
            have guardsBound : guards.deref.val.length < Usize.max := by scalar_tac
            exact ⟨⟨by scalar_tac, by scalar_tac, by simpa only [deref_list] using nodesBound,
              by scalar_tac, by scalar_tac⟩, by simpa only [deref_list] using guardsBound⟩
          · cases Result.ok_injective checked
        · cases Result.ok_injective checked
      · cases Result.ok_injective checked
    · cases Result.ok_injective checked
  · cases Result.ok_injective checked

private theorem empty_arena_at (ctx : Context) :
    CompilerAt ctx ⟨⟨alloc.vec.Vec.new Node, alloc.vec.Vec.new Usize,
      alloc.vec.Vec.new (Option machine.Row)⟩, none⟩ := by
  refine ⟨?_, ?_, trivial⟩
  · intro index row entry expr absent
    simp [alloc.vec.Vec.new] at absent
  · intro index first second absent
    simp [deref_list, alloc.vec.Vec.new] at absent

private theorem store_row {ctx : Context} {before : family_spans.SpanArena}
    {nodes : Nodes} {guards : Guards} {row : Option machine.Row}
    {done : Bool} {after : family_spans.SpanCompiler}
    (known : RowsAt ctx before)
    (retained : Keeps before.nodes.deref nodes.deref)
    (guardPrefix : before.guards.val <+: guards.val) (topology : Topological nodes.deref)
    (certified : ∀ value, row = some value →
      AtCurrent ctx before (RowAt ctx.spell ctx.model ⟨nodes, guards, before.rows⟩ value))
    (ran : (do
      let stored ← before.rows.push row
      ok (false, (⟨⟨nodes, guards, stored⟩, none⟩ : family_spans.SpanCompiler))) = .ok (done, after)) :
    CompilerAt ctx after := by
  obtain ⟨stored, written, result⟩ := returnedBind ran
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
  refine ⟨rows_extend known retained guardPrefix (vec_push_result written) ?_, topology, trivial⟩
  intro value emitted entry expr atEntry typed
  exact certified value emitted atEntry typed

private theorem store_none {ctx : Context} {before : family_spans.SpanArena}
    {done : Bool} {after : family_spans.SpanCompiler}
    (known : RowsAt ctx before) (topology : Topological before.nodes.deref)
    (ran : (do
      let stored ← before.rows.push none
      ok (false, ({ arena := {before with rows := stored}, job := none} : family_spans.SpanCompiler))) =
      .ok (done, after)) : CompilerAt ctx after :=
  store_row known (.refl _) (List.prefix_refl _) topology (by simp) ran

private theorem discard_arena {ctx : Context} {done : Bool} {after : family_spans.SpanCompiler}
    (ran : (do
      let empty ← family_spans.SpanArena.new
      ok (true, (⟨empty, none⟩ : family_spans.SpanCompiler))) = .ok (done, after)) : CompilerAt ctx after := by
  obtain ⟨arena, created, returned⟩ := returnedBind ran
  simp only [family_spans.SpanArena.new] at created
  obtain rfl := Result.ok_injective created
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  exact empty_arena_at ctx

private theorem resume_read {ctx : Context} {before : family_spans.SpanCompiler}
    {reader : readback.Readback} {done : Bool} {after : family_spans.SpanCompiler}
    (rows : RowsAt ctx before.arena) (topology : Topological before.arena.nodes.deref)
    (ready : AtCurrent ctx before.arena (ReadingAt ctx.scope.input before.arena reader ctx.spell ctx.model))
    (ran : (do
      let enough ← reader.has_room before.arena.nodes.deref before.arena.guards.deref
      if enough then
        let (event, next, nodes, guards) ← reader.step ctx.scope.input before.arena.nodes before.arena.guards
        match event with
        | .Pending => ok (false, ({arena := {before.arena with nodes, guards}, job := some (.Read next)} :
            family_spans.SpanCompiler))
        | .Ready row => do
          let stored ← before.arena.rows.push (some row)
          ok (false, (⟨⟨nodes, guards, stored⟩, none⟩ : family_spans.SpanCompiler))
        | .Malformed => do
          let empty ← family_spans.SpanArena.new
          ok (true, (⟨empty, none⟩ : family_spans.SpanCompiler))
      else do
        let empty ← family_spans.SpanArena.new
        ok (true, (⟨empty, none⟩ : family_spans.SpanCompiler))) = .ok (done, after)) : CompilerAt ctx after := by
  obtain ⟨enough, checked, execution⟩ := returnedBind ran
  cases enough with
  | false => exact discard_arena execution
  | true =>
    obtain ⟨⟨event, next, nodes, guards⟩, executed, continuation⟩ := returnedBind execution
    have space := reader_room checked
    obtain ⟨⟨extra, extension⟩, guardPrefix⟩ := reader_appends _ _ _ _ _ _ _ _ executed
    have kept : Keeps before.arena.nodes.deref nodes.deref := by
      intro index node present
      simp only [deref_list] at present ⊢
      rw [extension, List.getElem?_append_left (List.getElem?_eq_some_iff.mp present).1]
      exact present
    have topo := reader_appends_topological topology executed
    cases event with
    | Pending =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective continuation)
      exact ⟨rows_kept (after := ⟨nodes, guards, before.arena.rows⟩) rows kept guardPrefix.to_prefix rfl, topo,
        fun stored typed => reading_step (ready stored typed) space executed⟩
    | Ready row =>
      refine store_row rows kept guardPrefix.to_prefix topo ?_ continuation
      intro value seen entry expr stored typed
      obtain rfl := Option.some.inj seen
      exact (reading_ready (ready stored typed) space (next := ⟨nodes, guards, before.arena.rows⟩) executed).2
    | Malformed => exact discard_arena continuation

private theorem match_result {ctx : Context} {arena : family_spans.SpanArena}
    {operation first second unifier next expected status}
    (known : MatchingAt ctx arena operation first second unifier expected)
    (room : Runtime.Term.Room unifier.state)
    (ran : unifier.step arena.nodes.deref = .ok (status, next)) :
    (status = .Pending → MatchingAt ctx arena operation first second next expected) ∧
    (status = .Solved → ∀ reader,
      machine.fused_readback operation first second next.state.bindings arena.guards.len = .ok (some reader) →
      ReaderPlan ctx.scope.input arena.nodes arena.guards reader ctx.spell ctx.model expected) := by
  obtain ⟨width, a, b, widthAt, supported, left, right, ready, meaning⟩ := known
  obtain ⟨decision, pending, solved⟩ := Runtime.Term.match_ready_step ctx.ground.distinct
    (fusion_initial_equations widthAt left right operation) ready room ran
  refine ⟨fun waits => ⟨width, a, b, widthAt, supported, left, right, pending waits, meaning⟩, ?_⟩
  intro solvedAt reader built
  obtain ⟨loaded, ranked⟩ := solved solvedAt
  exact meaning ▸ fusion_plan (symbols := ctx.tape.symbols) widthAt left right supported loaded
    (solvedAt ▸ decision) ranked built

private theorem resume_match {ctx : Context} {before : family_spans.SpanCompiler}
    {unifier : rwlog_term.direct.Unifier} {operation first second}
    {done : Bool} {after : family_spans.SpanCompiler}
    (rows : RowsAt ctx before.arena) (topology : Topological before.arena.nodes.deref)
    (ready : AtCurrent ctx before.arena (MatchingAt ctx before.arena operation first second unifier))
    (ran : (do
      let room ← unifier.has_room
      if room then
        let (status, next) ← unifier.step before.arena.nodes.deref
        match status with
        | .Solved => do
          let bank ← next.into_bindings
          let opened ← machine.fused_readback operation first second bank before.arena.guards.len
          match opened with
          | none =>
            let stored ← before.arena.rows.push none
            ok (false, ({arena := {before.arena with rows := stored}, job := none} : family_spans.SpanCompiler))
          | some reader => ok (false, {before with job := some (.Read reader)})
        | .NoSolution => do
          let stored ← before.arena.rows.push none
          ok (false, ({arena := {before.arena with rows := stored}, job := none} : family_spans.SpanCompiler))
        | .Pending => ok (false, {before with job := some (.Match next operation first second)})
        | .Malformed => do
          let stored ← before.arena.rows.push none
          ok (false, ({arena := {before.arena with rows := stored}, job := none} : family_spans.SpanCompiler))
      else do
        let stored ← before.arena.rows.push none
        ok (false, ({arena := {before.arena with rows := stored}, job := none} : family_spans.SpanCompiler))) = .ok (done, after)) :
    CompilerAt ctx after := by
  obtain ⟨room, checked, service⟩ := returnedBind ran
  cases room with
  | false => exact store_none rows topology service
  | true =>
    obtain ⟨⟨status, next⟩, unified, continued⟩ := returnedBind service
    have space := Runtime.Term.match_has_room checked
    cases status with
    | NoSolution | Malformed => exact store_none rows topology continued
    | Pending =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective continued)
      exact ⟨rows, topology, fun stored typed => (match_result (ready stored typed) space unified).1 rfl⟩
    | Solved =>
      obtain ⟨bank, moved, reading⟩ := returnedBind continued
      rw [Runtime.Term.bindings_exact] at moved
      obtain rfl := Result.ok_injective moved
      obtain ⟨opened, built, installed⟩ := returnedBind reading
      cases opened with
      | none => exact store_none rows topology installed
      | some reader =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective installed)
        exact ⟨rows, topology, fun stored typed => reading_start topology
          ((match_result (ready stored typed) space unified).2 rfl reader built)⟩

private theorem fusion_started {before : family_spans.SpanCompiler} {operation left right job}
    (ran : before.fusion operation left right = .ok (some job)) :
    ∃ first second unifier, before.arena.row left = .ok (some first) ∧
      before.arena.row right = .ok (some second) ∧
      machine.begin_fusion operation first second = .ok (some unifier) ∧
      job = .Match unifier operation first second := by
  unfold family_spans.SpanCompiler.fusion at ran
  obtain ⟨left, lhs, rest⟩ := returnedBind ran
  cases left with
  | none => cases Result.ok_injective rest
  | some first =>
    obtain ⟨right, rhs, rest⟩ := returnedBind rest
    cases right with
    | none => cases Result.ok_injective rest
    | some second =>
      obtain ⟨job, solved, rest⟩ := returnedBind rest
      cases job with
      | none => cases Result.ok_injective rest
      | some unifier =>
        exact ⟨first, second, unifier, lhs, rhs, solved,
          (Option.some.inj (Result.ok_injective rest)).symm⟩

private theorem schedule_result {ctx : Context} {before after : family_spans.SpanCompiler}
    {pending : Option family_spans.Job} {row : Option machine.Row} {done : Bool}
    (rows : RowsAt ctx before.arena) (topology : Topological before.arena.nodes.deref)
    (jobKnown : ∀ job, pending = some job → JobAt ctx before.arena job)
    (rowKnown : ∀ value, row = some value →
      AtCurrent ctx before.arena (RowAt ctx.spell ctx.model before.arena value))
    (ran : (if core.option.Option.is_none pending then do
      let stored ← before.arena.rows.push row
      ok (false, ({arena := {before.arena with rows := stored}, job := pending} : family_spans.SpanCompiler))
      else ok (false, {before with job := pending})) = .ok (done, after)) : CompilerAt ctx after := by
  cases pending with
  | none => exact store_row rows (.refl _) (List.prefix_refl _) topology rowKnown ran
  | some job =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact ⟨rows, topology, jobKnown job rfl⟩

private theorem compiler_step {ctx : Context} {before after : family_spans.SpanCompiler} {done : Bool}
    (known : CompilerAt ctx before)
    (ran : before.step ctx.scope.input ctx.claim.entries.deref = .ok (done, after)) : CompilerAt ctx after := by
  obtain ⟨rows, topology, stage⟩ := known
  simp only [family_spans.SpanCompiler.step, TableScan.read_slice, bind_ok, deref_list] at ran
  cases found : ctx.claim.entries.val[before.arena.rows.len.val]? with
  | none =>
    rw [found] at ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact ⟨rows, topology, stage⟩
  | some entry =>
    rw [found] at ran
    cases jobAt : before.job with
    | some job =>
      have receipt : JobAt ctx before.arena job := by simpa only [jobAt] using stage
      simp only [core.option.Option.take, jobAt] at ran
      cases job with
      | Read reader => exact resume_read rows topology receipt (by with_unfolding_all exact ran)
      | Match unifier operation first second => exact resume_match rows topology receipt (by with_unfolding_all exact ran)
    | none =>
      simp only [core.option.Option.take, jobAt] at ran
      obtain ⟨⟨pending, prospective⟩, prepared, installed⟩ := returnedBind ran
      have inside := (List.getElem?_eq_some_iff.mp found).choose
      let id := Usize.ofNatCore before.arena.rows.val.length (inside.trans ctx.claim.entries.len.hmax)
      have evidence :
          (∀ job, pending = some job → JobAt ctx before.arena job) ∧
          (∀ value, prospective = some value →
            AtCurrent ctx before.arena (RowAt ctx.spell ctx.model before.arena value)) := by
        cases node : entry.node with
        | Empty | Recurrence _ _ | Table _ | Union _ _ =>
          all_goals
            simp only [node] at prepared
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective prepared)
            simp
        | Pair _ _ | Span _ =>
          all_goals
            simp only [node] at prepared
            obtain ⟨job, created, paired⟩ := returnedBind prepared
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective paired)
            refine ⟨?_, by simp⟩
            intro job returned
            rw [returned] at created
            cases job with
            | Match unifier operation first second =>
              unfold family_spans.SpanCompiler.source at created
              obtain ⟨instruction, _, built⟩ := returnedBind created
              cases instruction with
              | none => cases Result.ok_injective built
              | some instruction =>
                cases instruction <;>
                  first | cases Result.ok_injective built |
                    (obtain ⟨_, _, remaining⟩ := returnedBind built
                     obtain ⟨_, _, lastResult⟩ := returnedBind remaining
                     cases Result.ok_injective lastResult)
            | Read reader =>
              intro other expr stored typed
              obtain rfl := Option.some.inj (found.symm.trans stored)
              exact start_source found typed created topology
        | Meet left right | Join left right _ =>
          all_goals
            simp only [node] at prepared
            obtain ⟨job, created, paired⟩ := returnedBind prepared
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective paired)
            refine ⟨?_, by simp⟩
            intro job returned
            rw [returned] at created
            obtain ⟨first, second, unifier, lhs, rhs, booted, rfl⟩ := fusion_started created
            intro other expr stored typed
            obtain rfl := Option.some.inj (found.symm.trans stored)
            exact start_fusion (id := id) rows found typed (by simp [node]) lhs rhs booted
        | Alias child =>
          simp only [node] at prepared
          obtain ⟨row, read, paired⟩ := returnedBind prepared
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective paired)
          refine ⟨by simp, ?_⟩
          intro value exactValue other expr stored typed
          obtain rfl := Option.some.inj (found.symm.trans stored)
          exact alias_row (id := id) rows found typed node (exactValue ▸ read)
        | Converse child =>
          simp only [node] at prepared
          obtain ⟨lookup, read, remaining⟩ := returnedBind prepared
          cases lookup with
          | none =>
            obtain ⟨copied, same, stored⟩ := returnedBind remaining
            obtain rfl := Result.ok_injective same
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stored)
            simp
          | some original =>
            obtain ⟨copied, same, stored⟩ := returnedBind remaining
            obtain rfl := Result.ok_injective same
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stored)
            refine ⟨by simp, ?_⟩
            intro value exactValue other expr stored typed
            obtain rfl := Option.some.inj exactValue
            obtain rfl := Option.some.inj (found.symm.trans stored)
            exact converse_row (id := id) rows found typed node read
      exact schedule_result rows topology evidence.1 evidence.2 (by with_unfolding_all exact installed)

private theorem compiled_at (ctx : Context) {done : Bool} {compiler : family_spans.SpanCompiler}
    (actual : FamilyGate.CompilerTicks ctx.scope.input ctx.claim.entries.deref done compiler) :
    CompilerAt ctx compiler := by
  induction actual with
  | start made =>
    unfold family_spans.SpanCompiler.new at made
    obtain ⟨arena, created, finished⟩ := returnedBind made
    simp only [family_spans.SpanArena.new] at created
    obtain rfl := Result.ok_injective created
    obtain rfl := (Result.ok_injective finished).symm
    exact empty_arena_at ctx
  | step _ executed ih => exact compiler_step ih executed

/-- Every row retained by the native compiler is exact for its typed entry. -/
def CompiledRowsAt (tape : source.SourceTape) (M : Interp) (spell : Nat → Sym)
    (decode : Nat → GTerm) (claim : family.FamilyClaim) : Prop :=
  ∀ {arena id row entry expr}, claim.arena = some arena → arena.row id = .ok (some row) →
    claim.entries.val[id.val]? = some entry → SourceCertificate.ExprAt tape entry.instruction expr →
    ∃ dense, RowSpanAt arena.nodes.deref spell arena.guards.val row dense ∧
      dense.denAt M = FamilyCertificate.pairs tape M spell decode claim.table claim.entries.val id.val

theorem compiled_rows {started after : query.Query} {credits : Nat} {tape : source.SourceTape}
    {raw : SourceCertificate.RawProgram} {queryExpr : SourceCertificate.RawExpr}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (sourceAt : SourceCertificate.SourceAt raw queryExpr tape)
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell decode
      (DirectReference.sourceProgram raw).sorts)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (stored : after.family = some claim) :
    CompiledRowsAt tape (DirectReference.sourceProgram raw).sorts.interp spell decode claim := by
  obtain ⟨_, verified, _, _⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨compiler, storedArena, executed⟩ := trace.compiled_family noFamily unpublished noAdmission emptyPartial stored
  let ctx : Context := ⟨tape, FamilyGate.scopeOf started, claim, raw, queryExpr, spell, decode,
    sourceAt, groundAt, bodies, verified claim stored⟩
  have compiled := compiled_at ctx executed.ticks
  intro arena id row entry expr arenaAt returned found typed
  obtain rfl := Option.some.inj (arenaAt.symm.trans storedArena)
  exact compiled.1 (row_value returned) found typed

/-- A generated span observed through the public family view denotes exactly
the typed source subexpression, including all retained variable constraints. -/
theorem checked_compiled_span {started after : query.Query} {credits : Nat}
    {tape : source.SourceTape} {raw : SourceCertificate.RawProgram}
    {queryExpr expr : SourceCertificate.RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm}
    {claim : family.FamilyClaim} {exact : query.PublishedFamily} {entry : family.ClaimEntry}
    {id work : Usize} {view : family_view.SymbolicSpan}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (sourceAt : SourceCertificate.SourceAt raw queryExpr tape)
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell decode
      (DirectReference.sourceProgram raw).sorts)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (published : after.exact = some exact) (stored : after.family = some claim)
    (eligible : id.val < after.protected.reference.input.instructions.val.length)
    (found : claim.entries.val[id.val]? = some entry)
    (typed : SourceCertificate.ExprAt tape entry.instruction expr)
    (available : work ≠ 0#usize) (materialized : after.materialize id work = .ok (some (.Span view)))
    (dynamic : view.nodes.isSome = true) :
    ∃ arena row dense, claim.arena = some arena ∧
      FamilySpanView.ArenaAt arena row view ∧
      RowSpanAt arena.nodes.deref spell arena.guards.val row dense ∧
      dense.denAt (DirectReference.sourceProgram raw).sorts.interp =
        (DirectReference.sourceProgram raw).pairs (SourceCertificate.sourceRel expr) := by
  obtain ⟨sameScope, verified, _, _⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨compiler, storedArena, executed⟩ := trace.compiled_family noFamily unpublished noAdmission emptyPartial stored
  let ctx : Context := ⟨tape, FamilyGate.scopeOf started, claim, raw, queryExpr, spell, decode,
    sourceAt, groundAt, bodies, verified claim stored⟩
  have compiled := compiled_at ctx executed.ticks
  rw [FamilyViews.materialize_selected available (FamilyGate.exact_family_at published stored eligible) found]
    at materialized
  change family_view.read (FamilyGate.scopeOf after).input claim id entry.node = _ at materialized
  rw [sameScope] at materialized
  have native := FamilySpanView.read_arena_of_view storedArena materialized dynamic
  obtain ⟨row, rowAt, viewAt⟩ := FamilySpanView.read_arena_spec native
  obtain ⟨dense, decoded, agrees⟩ := compiled.1 rowAt found typed
  refine ⟨compiler.arena, row, dense, storedArena, viewAt, decoded, ?_⟩
  exact agrees.trans (FamilyCertificate.checked_entry_pairs sourceAt groundAt bodies (verified claim stored) found typed)

end RwLogVerified.FamilySpans
