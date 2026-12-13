import RwLogVerified.DirectReference.FusionSemantics
import RwLogVerified.DirectReference.LeafRows
import RwLogVerified.DirectReference.ReadHeap

/-! Semantics of the shared scoped span jobs on concrete term and guard arenas. -/
namespace RwLogVerified.ScopedSpans

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View deref_list)
open SourceCertificate (returnedBind)
open DirectReference

abbrev Nodes := alloc.vec.Vec Node
abbrev Guards := alloc.vec.Vec Usize

def RowAt (spell : Nat → Sym) (M : Interp) (nodes : Nodes) (guards : Guards)
    (row : machine.Row) (rel : PRel) : Prop :=
  ∃ dense, RowSpanAt nodes.deref spell guards.val row dense ∧ dense.denAt M = rel

def ReaderPlan (input : machine.Input) (nodes : Nodes) (guards : Guards)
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

def ReadingAt (input : machine.Input) (nodes : Nodes) (guards : Guards)
    (reader : readback.Readback) (spell : Nat → Sym) (M : Interp) (expected : PRel) : Prop :=
  ∃ start base initial n, Topological base.deref ∧
    ReaderPlan input base initial start spell M expected ∧
    ReadRun input start base initial n reader nodes guards ∧
    ReadRunRoom input start base initial n

theorem reading_start {input reader spell M expected} {nodes : Nodes} {guards : Guards}
    (topological : Topological nodes.deref)
    (plan : ReaderPlan input nodes guards reader spell M expected) :
    ReadingAt input nodes guards reader spell M expected :=
  ⟨reader, nodes, guards, 0, topological, plan, .root _ _ _, ReadRunRoom.zero⟩

theorem reading_step {input before after spell M expected} {nodes nextNodes : Nodes} {guards nextGuards : Guards}
    (known : ReadingAt input nodes guards before spell M expected)
    (space : ReaderRoom before nodes guards)
    (executed : before.step input nodes guards = .ok (.Pending, after, nextNodes, nextGuards)) :
    ReadingAt input nextNodes nextGuards after spell M expected := by
  obtain ⟨start, nodes, guards, n, topology, plan, actual, room⟩ := known
  exact ⟨start, nodes, guards, n + 1, topology, plan, actual.step executed, room.step actual space⟩

theorem reading_ready {input before after row spell M expected} {nodes nextNodes : Nodes} {guards nextGuards : Guards}
    (known : ReadingAt input nodes guards before spell M expected)
    (space : ReaderRoom before nodes guards)
    (executed : before.step input nodes guards = .ok (.Ready row, after, nextNodes, nextGuards)) :
    Topological nextNodes.deref ∧ RowAt spell M nextNodes nextGuards row expected := by
  obtain ⟨start, nodes, guards, _, topology, plan, actual, room⟩ := known
  obtain ⟨ctx, original, lhs, rhs, firstRange, secondRange, first, second, rank,
    sameNodes, sameSpell, initialized, order, well, source, left, right, firstAt, secondAt, joined, meaning⟩ := plan
  obtain ⟨dense, decoded, bound, _, topological, _⟩ :=
    read_span_ready ctx input start nodes guards lhs rhs firstRange secondRange original first second rank
      order well source initialized (sameNodes ▸ Keeps.refl _) topology left right firstAt secondAt joined
      actual room space executed
  exact ⟨topological, dense, sameSpell ▸ decoded, (span_scope_denotation bound M).trans meaning⟩

private theorem VecRead {α : Type} (vector : alloc.vec.Vec α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) vector.deref index =
      .ok vector.val[index.val]? := by rw [Runtime.Term.slice_get_list, deref_list]

theorem source_plan {input tape spell M pc expr reader} {nodes : Nodes} {guards : Guards}
    (atInput : LeafInputAt spell tape input) (typed : SourceCertificate.ExprAt tape pc expr)
    (created : family_spans.SpanWork.source input pc guards.len = .ok (some ⟨.Read reader⟩)) :
    ReaderPlan input nodes guards reader spell M
      (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr)) := by
  cases typed with
  | @span _ raw left right window record shape =>
    have instruction : input.instructions.val[pc.val]? = some (.Span left right window) := by
      rw [atInput.instructions]
      exact record
    simp only [family_spans.SpanWork.source, VecRead, bind_ok, instruction,
      readback.GuardRange.empty] at created
    obtain ⟨actual, built, reported⟩ := returnedBind created
    obtain rfl := family_spans.Job.Read.inj (congrArg family_spans.SpanWork.job (Option.some.inj (Result.ok_injective reported)))
    let ctx := leafReadContext spell tape nodes.deref
    let original := SourceCertificate.sourceSpan raw
    obtain ⟨lhs, rhs⟩ := leaf_ports_at spell tape nodes.deref raw left right window false shape
    have initialized := readback_new_spec .Source ⟨left, 0#usize⟩ ⟨right, 0#usize⟩
      ⟨window.first, window.end, 0#usize⟩ ⟨0#usize, 0#usize, 0#usize⟩ guards.len
    rw [built, WP.spec_ok] at initialized
    have firstAt : GuardRangeAt ctx input guards.val
        ⟨window.first, window.end, 0#usize⟩ (raw.c.val.map SourceCertificate.rawPattern) :=
      source_guard_range ctx input guards.val tape raw left right window shape
        rfl rfl rfl atInput.guards
    refine ⟨ctx, original, _, _, _, _, _, [], _, rfl, rfl, initialized, .source rfl, atInput.spells,
      atInput.terms, lhs, rhs, firstAt, ⟨by simp, by simp⟩, by simp [original, SourceCertificate.sourceSpan], rfl⟩
  | zero record | or record _ _ _ _ | and record _ _ _ _ | seq record _ _ _ _ | conv record _ _ | call record _ _ =>
    simp [family_spans.SpanWork.source, VecRead, atInput.instructions, record] at created

theorem ground_reader_plan {input tape spell M left right rawLeft rawRight a b reader}
    {nodes : Nodes} {guards : Guards}
    (atInput : LeafInputAt spell tape input)
    (leftAt : SourceCertificate.TermAt tape.symbols tape.terms left rawLeft)
    (rightAt : SourceCertificate.TermAt tape.symbols tape.terms right rawRight)
    (leftValue : ∀ σ, (SourceCertificate.rawPattern rawLeft).bind σ = a)
    (rightValue : ∀ σ, (SourceCertificate.rawPattern rawRight).bind σ = b)
    (created : family_spans.SpanWork.ground_reader left right guards.len = .ok reader) :
    ReaderPlan input nodes guards reader spell M {(a, b)} := by
  let ctx := leafReadContext spell tape nodes.deref
  let original : Span := ⟨SourceCertificate.rawPattern rawLeft, SourceCertificate.rawPattern rawRight, []⟩
  let emptyRange : readback.GuardRange := ⟨0#usize, 0#usize, 0#usize⟩
  have initialized := readback_new_spec .Source ⟨left, 0#usize⟩ ⟨right, 0#usize⟩
    emptyRange emptyRange guards.len
  simp only [family_spans.SpanWork.ground_reader, readback.GuardRange.empty, bind_ok] at created
  change readback.Readback.new .Source ⟨left, 0#usize⟩ ⟨right, 0#usize⟩
    emptyRange emptyRange guards.len = .ok reader at created
  rw [created, WP.spec_ok] at initialized
  have meaning : original.denAt M = {(a, b)} := by
    ext ⟨x, y⟩
    simp only [original, Span.denAt, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
      leftValue, rightValue, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun ⟨_, same⟩ => same, fun same => ⟨fun _ => a, same⟩⟩
  refine ⟨ctx, original, _, _, emptyRange, emptyRange, [], [], _, rfl, rfl,
    initialized, .source rfl, atInput.spells, atInput.terms, ⟨_, leftAt, rfl⟩, ⟨_, rightAt, rfl⟩,
    ⟨by simp [emptyRange], by simp⟩, ⟨by simp [emptyRange], by simp⟩, rfl, meaning⟩

theorem fusion_plan {input operation first second spell M a b width job reader} {symbols : Slice String}
    {nodes : Nodes} {guards : Guards}
    (widthAt : width.val = first.width.val + second.width.val)
    (left : RowSpanAt nodes.deref spell guards.val first a)
    (right : RowSpanAt nodes.deref spell guards.val second b)
    (kind : operation ≠ .Union)
    (loaded : job.state.bindings.val.length = width.val)
    (decision : Runtime.Term.DecisionAt nodes.deref spell width
      (fusionEquations operation first second) job .Solved)
    (ranked : ∃ θ rank, Runtime.Term.RankedMatch nodes.deref spell job.state θ rank)
    (started : machine.fused_readback operation first second job.state.bindings guards.len = .ok (some reader)) :
    ReaderPlan input nodes guards reader spell M (fusionDenotation operation M a b) := by
  obtain ⟨ctx, original, firstGuards, secondGuards, atScope⟩ :=
    match_solved_arena_span input nodes guards operation first second symbols widthAt left right
      kind loaded decision
  obtain ⟨θ, rank, correct⟩ := ranked
  have modeled : Runtime.Term.RankedMatch ctx.base ctx.spell job.state θ rank := by
    rw [atScope.arena, atScope.spelling]
    exact correct
  obtain ⟨readRank, readOrder⟩ := solved_bank_read_order ctx job.state atScope.scope atScope.well modeled
  have receipt := fused_readback_spec operation first second job.state.bindings guards.len kind
  rw [started, WP.spec_ok] at receipt
  obtain ⟨actual, same, initialized⟩ := receipt
  obtain rfl := Option.some.inj same
  rw [← atScope.scope] at initialized
  exact ⟨ctx, original, _, _, _, _, firstGuards, secondGuards, readRank, atScope.arena,
    atScope.spelling, initialized, readOrder, atScope.well, atScope.source, atScope.left, atScope.right,
    atScope.firstAt, atScope.secondAt, atScope.split, atScope.meaning M⟩

def MatchingAt (spell : Nat → Sym) (M : Interp) (nodes : Nodes) (guards : Guards)
    (operation : machine.Binary) (first second : machine.Row) (job : rwlog_term.direct.Unifier)
    (expected : PRel) : Prop :=
  ∃ (width : Usize) (left right : Span), width.val = first.width.val + second.width.val ∧ operation ≠ .Union ∧
    RowSpanAt nodes.deref spell guards.val first left ∧
    RowSpanAt nodes.deref spell guards.val second right ∧
    Runtime.Term.MatchReadyAt nodes.deref spell width (fusionEquations operation first second) job ∧
    fusionDenotation operation M left right = expected

def applyRelation (operation : machine.Binary) (left right : PRel) : PRel :=
  match operation with
  | .Compose => left.comp right
  | .Meet => left ∩ right
  | .Union => ∅

theorem applyRelation_mono (operation : machine.Binary) {left right lhs rhs : PRel}
    (a : left ⊆ lhs) (b : right ⊆ rhs) :
    applyRelation operation left right ⊆ applyRelation operation lhs rhs := by
  cases operation with
  | Compose =>
    rintro point ⟨middle, first, second⟩
    exact ⟨middle, a first, b second⟩
  | Meet => exact fun _ ⟨first, second⟩ => ⟨a first, b second⟩
  | Union => exact Set.Subset.rfl

theorem matching_start {spell : Nat → Sym} {M : Interp} {nodes : Nodes} {guards : Guards}
    {operation first second job left right}
    (lhs : RowAt spell M nodes guards first left) (rhs : RowAt spell M nodes guards second right)
    (ran : machine.begin_fusion operation first second = .ok (some job)) :
    MatchingAt spell M nodes guards operation first second job (applyRelation operation left right) := by
  obtain ⟨a, checkedLeft, rfl⟩ := lhs
  obtain ⟨b, checkedRight, rfl⟩ := rhs
  obtain ⟨supported, width, exactWidth, started⟩ := begin_fusion_exact ran
  exact ⟨width, a, b, exactWidth, supported, checkedLeft, checkedRight, .boot started, by cases operation <;> rfl⟩

theorem match_result {spell : Nat → Sym} {M : Interp} {nodes : Nodes} {guards : Guards}
    {input : machine.Input} {symbols : Slice String}
    {operation first second unifier next expected status}
    (distinct : Function.Injective spell)
    (known : MatchingAt spell M nodes guards operation first second unifier expected)
    (room : Runtime.Term.Room unifier.state)
    (ran : unifier.step nodes.deref = .ok (status, next)) :
    (status = .Pending → MatchingAt spell M nodes guards operation first second next expected) ∧
    (status = .Solved → ∀ reader,
      machine.fused_readback operation first second next.state.bindings guards.len = .ok (some reader) →
      ReaderPlan input nodes guards reader spell M expected) ∧
    (status = .NoSolution → expected = ∅) := by
  obtain ⟨width, a, b, widthAt, supported, left, right, ready, meaning⟩ := known
  obtain ⟨decision, pending, solved⟩ := Runtime.Term.match_ready_step distinct
    (fusion_initial_equations widthAt left right operation) ready room ran
  refine ⟨fun waits => ⟨width, a, b, widthAt, supported, left, right, pending waits, meaning⟩, ?_, ?_⟩
  · intro solvedAt reader built
    obtain ⟨loaded, ranked⟩ := solved solvedAt
    exact meaning ▸ fusion_plan (symbols := symbols) widthAt left right supported loaded
      (solvedAt ▸ decision) ranked built
  · intro refuted
    rw [refuted] at decision
    exact meaning.symm.trans (fusion_refuted (job := next) widthAt left right decision supported M)

theorem reader_room {reader : readback.Readback} {nodes : Nodes} {guards : Guards}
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

def OperandAt (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (operand : family_spans.Operand) (rel : PRel) : Prop :=
  match operand with
  | .Scoped row => RowAt spell M nodes guards row rel
  | .Ground left right =>
    ∃ rawLeft rawRight a b,
      SourceCertificate.TermAt tape.symbols tape.terms left rawLeft ∧
      SourceCertificate.TermAt tape.symbols tape.terms right rawRight ∧
      (∀ σ, (SourceCertificate.rawPattern rawLeft).bind σ = a) ∧
      (∀ σ, (SourceCertificate.rawPattern rawRight).bind σ = b) ∧ rel = {(a, b)}

theorem row_kept {spell M oldNodes nodes oldGuards guards row rel}
    (atRow : RowAt spell M oldNodes oldGuards row rel) (nodesKept : Keeps oldNodes.deref nodes.deref)
    (guardsKept : oldGuards.val <+: guards.val) : RowAt spell M nodes guards row rel := by
  obtain ⟨span, physical, semantic⟩ := atRow
  exact ⟨span, physical.kept nodesKept guardsKept, semantic⟩

theorem OperandAt.kept {tape spell M oldNodes nodes oldGuards guards operand rel}
    (atOperand : OperandAt tape spell M oldNodes oldGuards operand rel)
    (nodesKept : Keeps oldNodes.deref nodes.deref) (guardsKept : oldGuards.val <+: guards.val) :
    OperandAt tape spell M nodes guards operand rel := by
  cases operand with
  | Ground _ _ => exact atOperand
  | Scoped _ => exact row_kept atOperand nodesKept guardsKept

def WorkAt (tape : source.SourceTape) (input : machine.Input) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (work : family_spans.SpanWork) (rel : PRel) : Prop :=
  match work.job with
  | .Read reader => ReadingAt input nodes guards reader spell M rel
  | .Match job op first second => MatchingAt spell M nodes guards op first second job rel
  | .ReadOperand reader op pending =>
    match pending with
    | .Right second =>
      ∃ leftRel rightRel, ReadingAt input nodes guards reader spell M leftRel ∧
        OperandAt tape spell M nodes guards second rightRel ∧ applyRelation op leftRel rightRel = rel
    | .Fuse first =>
      ∃ leftRel rightRel, RowAt spell M nodes guards first leftRel ∧
        ReadingAt input nodes guards reader spell M rightRel ∧ applyRelation op leftRel rightRel = rel

private theorem reader_operand {tape input spell M nodes guards left right reader rel}
    (inputAt : LeafInputAt spell tape input) (topological : Topological nodes.deref)
    (typed : OperandAt tape spell M nodes guards (.Ground left right) rel)
    (created : family_spans.SpanWork.ground_reader left right guards.len = .ok reader) :
    ReadingAt input nodes guards reader spell M rel := by
  obtain ⟨_, _, _, _, leftAt, rightAt, leftValue, rightValue, rfl⟩ := typed
  exact reading_start topological (ground_reader_plan inputAt leftAt rightAt leftValue rightValue created)

private theorem begin_scoped {tape input spell M nodes guards op first second leftRel rightRel work}
    (lhs : RowAt spell M nodes guards first leftRel) (rhs : RowAt spell M nodes guards second rightRel)
    (opened : family_spans.SpanWork.fusion op first second = .ok (some work)) :
    WorkAt tape input spell M nodes guards work (applyRelation op leftRel rightRel) := by
  unfold family_spans.SpanWork.fusion at opened
  obtain ⟨unifier, checked, returned⟩ := returnedBind opened
  cases unifier with
  | none => simp at returned
  | some ready =>
    obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
    exact matching_start lhs rhs checked

private theorem begin_second {tape input spell M nodes guards op first second leftRel rightRel work}
    (inputAt : LeafInputAt spell tape input) (topological : Topological nodes.deref)
    (lhs : RowAt spell M nodes guards first leftRel)
    (rhs : OperandAt tape spell M nodes guards second rightRel)
    (opened : family_spans.SpanWork.second op first second guards.len = .ok (some work)) :
    WorkAt tape input spell M nodes guards work (applyRelation op leftRel rightRel) := by
  cases second with
  | Scoped second => exact begin_scoped lhs rhs opened
  | Ground a b =>
    unfold family_spans.SpanWork.second at opened
    obtain ⟨reader, created, returned⟩ := returnedBind opened
    obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
    exact ⟨leftRel, rightRel, lhs, reader_operand inputAt topological rhs created, rfl⟩

theorem operands_begin {tape input spell M nodes guards op first second leftRel rightRel work}
    (inputAt : LeafInputAt spell tape input) (topological : Topological nodes.deref)
    (lhs : OperandAt tape spell M nodes guards first leftRel)
    (rhs : OperandAt tape spell M nodes guards second rightRel)
    (opened : family_spans.SpanWork.operands op first second guards.len = .ok (some work)) :
    WorkAt tape input spell M nodes guards work (applyRelation op leftRel rightRel) := by
  cases first with
  | Scoped first => exact begin_second inputAt topological lhs rhs opened
  | Ground a b =>
    unfold family_spans.SpanWork.operands at opened
    obtain ⟨reader, created, returned⟩ := returnedBind opened
    obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
    exact ⟨leftRel, rightRel, reader_operand inputAt topological lhs created, rhs, rfl⟩

private theorem reader_keeps {input before after event nodes nextNodes guards nextGuards}
    (ran : readback.Readback.step before input nodes guards = .ok (event, after, nextNodes, nextGuards)) :
    Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val := by
  obtain ⟨nodeGrowth, guardGrowth⟩ := reader_appends before after input nodes nextNodes guards nextGuards event ran
  obtain ⟨suffix, extension⟩ := nodeGrowth
  refine ⟨?_, guardGrowth.to_prefix⟩
  intro index node read
  simp only [deref_list] at read ⊢
  rwa [extension, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]

theorem arena_service {input nodes guards work event nextNodes nextGuards}
    (topological : Topological nodes.deref)
    (executed : family_spans.SpanWork.step work input nodes guards = .ok (event, nextNodes, nextGuards)) :
    Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val ∧ Topological nextNodes.deref := by
  rcases work with ⟨job⟩
  cases job <;> unfold family_spans.SpanWork.step at executed
  all_goals
    repeat' first
      | obtain ⟨value, evaluated, next⟩ := returnedBind executed
        clear executed
        rename' next => executed
      | split at executed
      | casesm _ × _
      | (conv at executed => lhs; whnf); split at executed
    all_goals
      obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed)
      first
      | exact ⟨.refl _, List.prefix_refl _, topological⟩
      | obtain ⟨kept, guardsKept⟩ := reader_keeps (by assumption)
        exact ⟨kept, guardsKept, reader_appends_topological topological (by assumption)⟩

def ServiceMeaning (tape : source.SourceTape) (input : machine.Input) (spell : Nat → Sym)
    (M : Interp) (nodes : Nodes) (guards : Guards) (rel : PRel) : family_spans.SpanWorkStep → Prop
  | .Pending work => WorkAt tape input spell M nodes guards work rel
  | .Ready row => RowAt spell M nodes guards row rel
  | .Empty => rel = ∅
  | .Unavailable | .DiscardReadback => True

theorem work_service {tape input spell M nodes guards work rel event nextNodes nextGuards}
    (atInput : LeafInputAt spell tape input) (distinct : Function.Injective spell)
    (topological : Topological nodes.deref)
    (known : WorkAt tape input spell M nodes guards work rel)
    (executed : work.step input nodes guards = .ok (event, nextNodes, nextGuards)) :
    Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val ∧
      Topological nextNodes.deref ∧ ServiceMeaning tape input spell M nextNodes nextGuards rel event := by
  rcases work with ⟨job⟩
  cases job with
  | Read reader =>
    unfold family_spans.SpanWork.step at executed
    obtain ⟨room, checked, run⟩ := returnedBind executed
    cases room with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨.refl _, List.prefix_refl _, topological, trivial⟩
    | true =>
      obtain ⟨⟨status, next, written, extra⟩, step, returned⟩ := returnedBind run
      have ⟨kept, guardPrefix⟩ := reader_keeps step
      have topo := reader_appends_topological topological step
      cases status with
      | Pending =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨kept, guardPrefix, topo, reading_step known (reader_room checked) step⟩
      | Ready row =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨kept, guardPrefix, topo, (reading_ready known (reader_room checked) step).2⟩
      | Malformed =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨kept, guardPrefix, topo, trivial⟩
  | Match unifier op first second =>
    unfold family_spans.SpanWork.step at executed
    obtain ⟨room, checked, run⟩ := returnedBind executed
    cases room with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨.refl _, List.prefix_refl _, topological, trivial⟩
    | true =>
      obtain ⟨⟨status, next⟩, step, returned⟩ := returnedBind run
      obtain ⟨pending, solved, empty⟩ := match_result (input := input) (symbols := tape.symbols)
        distinct known (Runtime.Term.match_has_room checked) step
      cases status with
      | Pending =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨.refl _, List.prefix_refl _, topological, pending rfl⟩
      | NoSolution =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨.refl _, List.prefix_refl _, topological, empty rfl⟩
      | Malformed =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨.refl _, List.prefix_refl _, topological, trivial⟩
      | Solved =>
        obtain ⟨bindings, moved, finish⟩ := returnedBind returned
        rw [Runtime.Term.bindings_exact] at moved
        obtain rfl := Result.ok_injective moved
        obtain ⟨opened, built, finish⟩ := returnedBind finish
        cases opened with
        | none =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact ⟨.refl _, List.prefix_refl _, topological, trivial⟩
        | some reader =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact ⟨.refl _, List.prefix_refl _, topological, reading_start topological (solved rfl reader built)⟩
  | ReadOperand reader op pending =>
    unfold family_spans.SpanWork.step at executed
    obtain ⟨room, checked, run⟩ := returnedBind executed
    cases room with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨.refl _, List.prefix_refl _, topological, trivial⟩
    | true =>
      obtain ⟨⟨status, next, written, extra⟩, step, returned⟩ := returnedBind run
      have ⟨kept, guardPrefix⟩ := reader_keeps step
      have topo := reader_appends_topological topological step
      have space := reader_room checked
      cases status with
      | Malformed =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨kept, guardPrefix, topo, trivial⟩
      | Pending =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        refine ⟨kept, guardPrefix, topo, ?_⟩
        cases pending with
        | Right second =>
          obtain ⟨lhs, rhs, reading, secondAt, meaning⟩ := known
          exact ⟨lhs, rhs, reading_step reading space step, secondAt.kept kept guardPrefix, meaning⟩
        | Fuse first =>
          obtain ⟨lhs, rhs, firstAt, reading, meaning⟩ := known
          exact ⟨lhs, rhs, row_kept firstAt kept guardPrefix, reading_step reading space step, meaning⟩
      | Ready row =>
        have continued {nextWork : Option family_spans.SpanWork}
            (out : (match nextWork with
              | none => ok (family_spans.SpanWorkStep.Unavailable, written, extra)
              | some job => ok (family_spans.SpanWorkStep.Pending job, written, extra)) = .ok (event, nextNodes, nextGuards))
            (semantic : ∀ job, nextWork = some job → WorkAt tape input spell M written extra job rel) :
            Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val ∧ Topological nextNodes.deref ∧
              ServiceMeaning tape input spell M nextNodes nextGuards rel event := by
          cases nextWork with
          | none =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
            exact ⟨kept, guardPrefix, topo, trivial⟩
          | some work =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
            exact ⟨kept, guardPrefix, topo, semantic work rfl⟩
        cases pending with
        | Right second =>
          obtain ⟨lhs, rhs, reading, secondAt, rfl⟩ := known
          obtain ⟨created, ran, done⟩ := returnedBind returned
          exact continued done (fun _ read => begin_second atInput topo (reading_ready reading space step).2
            (secondAt.kept kept guardPrefix) (ran.trans (congrArg Result.ok read)))
        | Fuse first =>
          obtain ⟨lhs, rhs, firstAt, reading, rfl⟩ := known
          obtain ⟨created, ran, done⟩ := returnedBind returned
          exact continued done (fun _ read => begin_scoped (row_kept firstAt kept guardPrefix)
            (reading_ready reading space step).2 (ran.trans (congrArg Result.ok read)))

/-- Actual native reader service for a source leaf, retaining its own immutable output prefix. -/
inductive SourceRun (input : machine.Input) (pc : Usize) :
    family_spans.SpanWork → Nodes → Guards → Prop where
  | start {work nodes guards} (topological : Topological nodes.deref)
      (opened : family_spans.SpanWork.source input pc guards.len = .ok (some work)) :
      SourceRun input pc work nodes guards
  | step {prior next nodes guards written extra}
      (earlier : SourceRun input pc prior nodes guards)
      (stepped : prior.step input nodes guards = .ok (.Pending next, written, extra)) :
      SourceRun input pc next written extra

theorem SourceRun.instruction {input pc work nodes guards} (ran : SourceRun input pc work nodes guards) :
    ∃ lhs rhs window, input.instructions.val[pc.val]? = some (.Span lhs rhs window) := by
  induction ran with
  | start _ opened =>
    simp only [family_spans.SpanWork.source, VecRead, bind_ok] at opened
    cases read : input.instructions.val[pc.val]? with
    | none => simp [read] at opened
    | some instruction =>
      cases instruction <;> simp [read] at opened
      exact ⟨_, _, _, rfl⟩
  | step _ _ ih => exact ih

theorem source_opened {input pc firstGuard work}
    (opened : family_spans.SpanWork.source input pc firstGuard = .ok (some work)) :
    ∃ reader, work = ⟨.Read reader⟩ := by
  unfold family_spans.SpanWork.source at opened
  obtain ⟨instruction, _, next⟩ := returnedBind opened
  cases instruction with
  | none => simp at next
  | some instruction =>
    cases instruction <;> try simp at next
    simp only [readback.GuardRange.empty, bind_ok] at next
    obtain ⟨reader, _, returned⟩ := returnedBind next
    exact ⟨reader, (Option.some.inj (Result.ok_injective returned)).symm⟩

private theorem source_reading {tape spell input pc expr work nodes guards}
    (atInput : LeafInputAt spell tape input) (typed : SourceCertificate.ExprAt tape pc expr)
    (ran : SourceRun input pc work nodes guards) (M : Interp) :
    ∃ reader, work = ⟨.Read reader⟩ ∧ ReadingAt input nodes guards reader spell M
      (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr)) := by
  induction ran with
  | start topological opened =>
    obtain ⟨reader, rfl⟩ := source_opened opened
    exact ⟨reader, rfl, reading_start topological (source_plan atInput typed opened)⟩
  | @step prior next nodes guards written extra earlier stepped ih =>
    obtain ⟨reader, rfl, typedRead⟩ := ih
    unfold family_spans.SpanWork.step at stepped
    obtain ⟨room, tested, returned⟩ := returnedBind stepped
    cases room with
    | false => simp at returned
    | true =>
      obtain ⟨⟨event, after, outNodes, outGuards⟩, executed, finish⟩ := returnedBind returned
      cases event with
      | Ready _ | Malformed => simp at finish
      | Pending =>
        obtain ⟨workAt, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        obtain rfl := family_spans.SpanWorkStep.Pending.inj workAt
        exact ⟨after, rfl, reading_step typedRead (reader_room tested) executed⟩

/-- A native source work item returns a scoped span with exactly the source denotation. -/
theorem source_ready {tape spell input pc expr work nodes guards row written extra}
    (atInput : LeafInputAt spell tape input) (typed : SourceCertificate.ExprAt tape pc expr)
    (ran : SourceRun input pc work nodes guards) (M : Interp)
    (finished : work.step input nodes guards = .ok (.Ready row, written, extra)) :
    RowAt spell M written extra row (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr)) := by
  obtain ⟨reader, rfl, readerAt⟩ := source_reading atInput typed ran M
  unfold family_spans.SpanWork.step at finished
  obtain ⟨room, tested, returned⟩ := returnedBind finished
  cases room with
  | false => simp at returned
  | true =>
    obtain ⟨⟨event, after, outNodes, outGuards⟩, executed, result⟩ := returnedBind returned
    cases event with
    | Pending | Malformed => simp at result
    | Ready actual =>
      obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      obtain rfl := family_spans.SpanWorkStep.Ready.inj same
      exact (reading_ready readerAt (reader_room tested) executed).2

/-- One scoped row fixes the two patterns and its ordered conjuncts. -/
theorem row_functional {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {row : machine.Row} {a b : Span} (first : RowSpanAt nodes spell guards row a)
    (second : RowSpanAt nodes spell guards row b) : a = b := by
  cases a with
  | mk leftA rightA guardsA =>
    cases b with
    | mk leftB rightB guardsB =>
      have left := Runtime.Term.term_unique first.left second.left
      have right := Runtime.Term.term_unique first.right second.right
      have sameLength : guardsA.length = guardsB.length := by
        have countA := first.guardCount
        have countB := second.guardCount
        simp only at countA countB
        omega
      have sameGuards : guardsA = guardsB := by
        apply List.ext_getElem sameLength
        intro i insideA insideB
        obtain ⟨idA, slotA, decodedA⟩ := first.guardAt i guardsA[i] (List.getElem?_eq_getElem insideA)
        obtain ⟨idB, slotB, decodedB⟩ := second.guardAt i guardsB[i] (List.getElem?_eq_getElem insideB)
        obtain rfl := Option.some.inj (slotA.symm.trans slotB)
        exact Runtime.Term.term_unique decodedA decodedB
      simp only at left right
      subst leftB rightB guardsB
      rfl

/-- The exact answer relation of a borrowed, scoped table row. -/
def rowDenotation (spell : Nat → Sym) (M : Interp) (arena : table.TableArena)
    (row : machine.Row) : PRel :=
  {point | ∃ span, RowSpanAt arena.nodes.deref spell arena.guards.val row span ∧ point ∈ span.denAt M}

def orientedRow (row : machine.Row) (reverse : Bool) : machine.Row :=
  if reverse then { row with left := row.right, right := row.left } else row

theorem oriented_eval (row : machine.Row) (reverse : Bool) :
    row.oriented reverse = .ok (orientedRow row reverse) := by
  cases reverse <;> rfl

theorem oriented_twice (row : machine.Row) : orientedRow (orientedRow row true) true = row := by
  cases row
  rfl

theorem swap_row {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {row : machine.Row} {span : Span} (known : RowSpanAt nodes spell guards row span) :
    RowSpanAt nodes spell guards (orientedRow row true) span.swap :=
  ⟨known.right, known.left, known.guardCount, known.guardBound, known.guardAt⟩

def orientedSpan (span : Span) (reverse : Bool) : Span :=
  if reverse then span.swap else span

theorem row_oriented {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {row : machine.Row} {span : Span} (known : RowSpanAt nodes spell guards row span) (reverse : Bool) :
    RowSpanAt nodes spell guards (orientedRow row reverse) (orientedSpan span reverse) := by
  cases reverse
  · exact known
  · exact swap_row known

theorem span_swap_denotation (span : Span) (M : Interp) : span.swap.denAt M = (span.denAt M).inv := by
  ext ⟨first, second⟩
  simp only [Span.swap, Span.denAt, PRel.inv, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨σ, a, b, guards⟩ <;> exact ⟨σ, b, a, guards⟩

theorem rowDenotation_swap (spell : Nat → Sym) (M : Interp) (arena : table.TableArena)
    (row : machine.Row) :
    rowDenotation spell M arena (orientedRow row true) = (rowDenotation spell M arena row).inv := by
  ext point
  constructor
  · rintro ⟨span, decoded, member⟩
    exact ⟨span.swap, oriented_twice row ▸ swap_row decoded, by
      rw [span_swap_denotation]
      exact member⟩
  · rintro ⟨span, decoded, member⟩
    exact ⟨span.swap, swap_row decoded, by rwa [span_swap_denotation]⟩

theorem rowDenotation_eq {spell : Nat → Sym} {M : Interp} {arena : table.TableArena}
    {row : machine.Row} {span : Span} (typed : RowSpanAt arena.nodes.deref spell arena.guards.val row span) :
    rowDenotation spell M arena row = span.denAt M := by
  ext point
  constructor
  · rintro ⟨other, decoded, member⟩
    exact row_functional decoded typed ▸ member
  · intro member
    exact ⟨span, typed, member⟩

end RwLogVerified.ScopedSpans
