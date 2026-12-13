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

/-- Actual native reader service for a source leaf, retaining its own immutable output prefix. -/
inductive SourceRun (input : machine.Input) (pc : Usize) :
    family_spans.SpanWork → Nodes → Guards → Prop where
  | start {work} (opened : family_spans.SpanWork.source input pc 0#usize = .ok (some work)) :
      SourceRun input pc work (alloc.vec.Vec.new Node) (alloc.vec.Vec.new Usize)
  | step {prior next nodes guards written extra}
      (earlier : SourceRun input pc prior nodes guards)
      (stepped : prior.step input nodes guards = .ok (.Pending next, written, extra)) :
      SourceRun input pc next written extra

theorem SourceRun.instruction {input pc work nodes guards} (ran : SourceRun input pc work nodes guards) :
    ∃ lhs rhs window, input.instructions.val[pc.val]? = some (.Span lhs rhs window) := by
  induction ran with
  | start opened =>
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
  | start opened =>
    obtain ⟨reader, rfl⟩ := source_opened opened
    refine ⟨reader, rfl, reading_start ?_ (source_plan atInput typed opened)⟩
    exact fun _ _ _ read => by simp [deref_list, alloc.vec.Vec.new] at read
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
