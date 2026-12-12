import RwLogVerified.DirectReference.CrossRun
import RwLogVerified.DirectReference.UnionRun

/-! Finite normalization over the checked source and the actual native worklist. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Gate (ReferenceRun)
open SourceCertificate (ExprAt RawExpr RawProgram RawSpan)
open RwLog.Optimized.EpochNormalize (normalize)

/-- Previously allocated products and row data survive evaluation of a frame. -/
structure NormalizationStorage (before after : machine.Reference) : Prop where
  input : after.input = before.input
  depth : after.depth = before.depth
  products : Appends before.products.val after.products.val
  heap : LeafHeapExtends before after

theorem NormalizationStorage.trans {before middle after : machine.Reference}
    (a : NormalizationStorage before middle) (b : NormalizationStorage middle after) :
    NormalizationStorage before after :=
  ⟨b.input.trans a.input, b.depth.trans a.depth, a.products.trans b.products,
    a.heap.trans b.heap⟩

abbrev RetainsArena (valid : machine.Reference → Prop) : Prop :=
  ∀ {before after : machine.Reference}, after.input = before.input →
    after.nodes = before.nodes → after.guards = before.guards → after.rows = before.rows →
    after.cached_leaves = before.cached_leaves → valid before → valid after

/-- One visited expression leaves precisely its represented value above its
caller's original stack and preserves all the caller's retained handles. -/
structure VisitedValue (row : machine.Reference → Usize → Span → Prop)
    (valid : machine.Reference → Prop)
    (before after : machine.Reference) (outer : List machine.Frame)
    (saved : List machine.Range) (value : ProductList) : Prop where
  frames : after.frames.val = outer
  phase : after.phase = .Normalize
  storage : NormalizationStorage before after
  arena : valid after
  value : ∃ range, after.values.val = saved ++ [range] ∧ RangeAt (row after) after range value

theorem RangeAt.kept_in_normalization {row : machine.Reference → Usize → Span → Prop}
    (keepRow : ∀ {before after id span}, NormalizationStorage before after →
      row before id span → row after id span)
    {before after : machine.Reference} {range : machine.Range} {value : ProductList}
    (known : RangeAt (row before) before range value) (storage : NormalizationStorage before after) :
    RangeAt (row after) after range value := by
  obtain ⟨tail, appended⟩ := storage.products
  refine ⟨known.ordered, by rw [appended, List.length_append]; have := known.bounded; omega, ?_⟩
  change List.Forall₂ (ProductAt (row after))
    (window after.products.val range.first.val range.end.val) value
  rw [appended, window_retained _ _ known.ordered known.bounded]
  exact known.exact.imp fun _ _ => ProductAt.mapRow (keepRow storage)

private theorem append_meaning {row : Usize → Span → Prop} {a b : List machine.Product}
    {p q : ProductList} (first : List.Forall₂ (ProductAt row) a p)
    (second : List.Forall₂ (ProductAt row) b q) :
    List.Forall₂ (ProductAt row) (a ++ b) (p ++ q) := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h ih

private theorem single_product {row : Usize → Span → Prop}
    {before after : machine.Reference} {product : machine.Product} {chain : Chain}
    (added : after.products.val = before.products.val ++ [product])
    (represents : ProductAt row product chain) :
    RangeAt row after ⟨before.products.len, after.products.len⟩ [chain] := by
  refine ⟨by simp [added], by simp, ?_⟩
  change List.Forall₂ (ProductAt row)
    (window after.products.val before.products.val.length after.products.val.length) [chain]
  rw [show window after.products.val before.products.val.length after.products.val.length =
    after.products.val.drop before.products.val.length by simp [window, ← List.length_drop], added]
  simpa using (List.Forall₂.cons represents .nil)

abbrev PendingFrom (start state : machine.Reference) : Prop :=
  ∃ steps, ReferenceRun start steps [] .Pending state

theorem PendingFrom.extend {start before after : machine.Reference}
    (prefixRun : PendingFrom start before) {steps : Nat}
    (run : ReferenceRun before steps [] .Pending after) : PendingFrom start after := by
  obtain ⟨old, prefixRun⟩ := prefixRun
  exact ⟨old + steps, prefixRun.append_pending run⟩

structure NormalizationRoom (state : machine.Reference) : Prop where
  frames : state.frames.val.length + 2 ≤ Usize.max
  values : state.values.val.length < Usize.max
  products : state.products.val.length < Usize.max
  union : ∀ start finish start' finish' : Nat,
    start ≤ finish → finish ≤ state.products.val.length →
    start' ≤ finish' → finish' ≤ state.products.val.length →
    state.products.val.length + ((finish - start) + (finish' - start')) < Usize.max

private theorem finish_union_value {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    (keepRow : ∀ {before after id span}, NormalizationStorage before after →
      row before id span → row after id span)
    {before : machine.Reference} {outer : List machine.Frame} {saved : List machine.Range}
    {left right : machine.Range} {leftValue rightValue : ProductList}
    (phase : before.phase = .Normalize)
    (top : before.frames.val = outer ++ [.Combine .Union])
    (values : before.values.val = saved ++ [left, right])
    (lhs : RangeAt (row before) before left leftValue)
    (rhs : RangeAt (row before) before right rightValue) (room : NormalizationRoom before) (validBefore : valid before) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      VisitedValue row valid before after outer saved (leftValue ++ rightValue) := by
  obtain ⟨⟨event, prepared⟩, preparedBy, eventIsPending, stack, frames, unchanged, work⟩ :=
    Gate.result_witness (step_top_pending_spec before outer (.Combine .Union) top phase
      (combine_union_spec before left right outer top saved values
        lhs.ordered lhs.bounded rhs.ordered rhs.bounded))
  subst event
  have ready : prepared.phase = .Normalize := by rw [unchanged]; exact phase
  have count (r : machine.Range) (ordered : r.first.val ≤ r.end.val)
      (bounded : r.end.val ≤ before.products.val.length) :
      (rangeProducts before r).length = r.end.val - r.first.val := by
    simp only [rangeProducts, window, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have productRoom : before.products.len.val +
      (rangeProducts before left ++ rangeProducts before right).length < Usize.max := by
    rw [List.length_append, count left lhs.ordered lhs.bounded, count right rhs.ordered rhs.bounded]
    exact room.union _ _ _ _ lhs.ordered lhs.bounded rhs.ordered rhs.bounded
  have valueRoom : prepared.values.val.length < Usize.max := by
    have old := room.values
    rw [values, List.length_append] at old
    rw [stack]
    omega
  obtain ⟨after, steps, range, run, frames, values, first, last, exactProducts, appended, exactState⟩ :=
    finish_union work frames ready productRoom valueRoom
  have fields : NormalizationStorage before after := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [exactState, unchanged]
    · rw [exactState, unchanged]
    · have eq : prepared.products = before.products := by rw [unchanged]
      simpa only [Appends, eq] using appended
    · rw [exactState, unchanged]; exact Appends.refl _
    · rw [exactState, unchanged]; exact Appends.refl _
    · rw [exactState, unchanged]; exact Appends.refl _
  have retained : before.products.val.length ≤ after.products.val.length := by
    obtain ⟨tail, pool⟩ := fields.products
    simp [pool]
  have main : RangeAt (row before) after range (leftValue ++ rightValue) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [first, last, alloc.vec.Vec.len_val] using retained
    · simp [last]
    · rw [exactProducts]
      exact append_meaning lhs.exact rhs.exact
  refine ⟨after, steps + 1, .pending preparedBy run,
    frames, by rw [exactState]; exact ready, fields, ?_,
    range, by rw [values, stack],
    ⟨main.ordered, main.bounded, main.exact.imp (fun _ _ => ProductAt.mapRow (keepRow fields))⟩⟩
  apply retains (before := before) (after := after) _ _ _ _ _ validBefore
  all_goals rw [exactState, unchanged]


private theorem one_step {before after : machine.Reference}
    (call : before.step = .ok (.Pending, after)) : ReferenceRun before 1 [] .Pending after :=
  .pending call (.pause _)

private theorem unchanged_storage {before after : machine.Reference}
    (exactState : after = { before with frames := after.frames }) : NormalizationStorage before after := by
  refine ⟨by rw [exactState], by rw [exactState], ?_, ⟨?_, ?_, ?_⟩⟩
  all_goals rw [exactState]; exact Appends.refl _

private theorem finish_zero {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    {before : machine.Reference} {outer : List machine.Frame} {visit : machine.Visit}
    (top : before.frames.val = outer ++ [.Visit visit]) (active : before.phase = .Normalize)
    (instruction : before.input.instructions.val[visit.instruction.val]? = some .Zero)
    (room : NormalizationRoom before) (validBefore : valid before) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      VisitedValue row valid before after outer before.values.val [] := by
  obtain ⟨⟨event, after⟩, ran, rfl, frames, values, same⟩ := Gate.result_witness
    (step_top_pending_spec before outer (.Visit visit) top active
      (visit_zero_spec before visit outer top instruction room.values))
  have keeps : NormalizationStorage before after := by
    refine ⟨by rw [same], by rw [same], ?_, ⟨?_, ?_, ?_⟩⟩
    all_goals rw [same]; exact Appends.refl _
  refine ⟨after, 1, one_step ran, frames, by rw [same]; exact active, keeps, ?_,
    ⟨before.products.len, before.products.len⟩, values, le_rfl, ?_, ?_⟩
  · apply retains (before := before) (after := after) _ _ _ _ _ validBefore
    all_goals rw [same]
  · rw [same, alloc.vec.Vec.len_val]
  · simp [rangeProducts, window]

private theorem finish_stopped_call {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    {before : machine.Reference} {outer : List machine.Frame} {visit : machine.Visit}
    (P : Program) (spelling : String) (definition : Usize)
    (top : before.frames.val = outer ++ [.Visit visit]) (active : before.phase = .Normalize)
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Call definition))
    (stopped : visit.depth = 0#usize) (room : NormalizationRoom before) (validBefore : valid before) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧ VisitedValue row valid before after
      outer before.values.val (normalize P visit.depth.val visit.converse (.call spelling)) := by
  obtain ⟨⟨event, after⟩, ran, rfl, frames, appended, values, same⟩ := Gate.result_witness
    (step_top_pending_spec before outer (.Visit visit) top active
      (visit_call_zero_spec before visit definition outer top instruction stopped room.products room.values))
  let chain : Chain := [if visit.converse then .conv (.call spelling) else .call spelling]
  have meaning : ProductAt (row after) (.Open none none) chain := by
    refine .opened ?_ ?_ ?_ <;> cases h : visit.converse <;>
      simp [chain, h, RwLog.Optimized.EpochNormalize.toRel, RelOf.calls, boundary, BoundaryAt]
  have storage : NormalizationStorage before after := by
    refine ⟨by rw [same], by rw [same], ⟨_, appended⟩, ⟨?_, ?_, ?_⟩⟩
    all_goals rw [same]; exact Appends.refl _
  have value : normalize P visit.depth.val visit.converse (.call spelling) = [chain] := by
    simp [RwLog.Optimized.EpochNormalize.normalize, chain, stopped]
  rw [value]
  refine ⟨after, 1, one_step ran, frames, by rw [same]; exact active, storage, ?_,
    ⟨before.products.len, after.products.len⟩, values, single_product appended meaning⟩
  apply retains (before := before) (after := after) _ _ _ _ _ validBefore
  all_goals rw [same]

abbrev VisitFinishes (row : machine.Reference → Usize → Span → Prop)
    (valid : machine.Reference → Prop)
    (start : machine.Reference) (visit : machine.Visit) (value : ProductList) : Prop :=
  ∀ {before : machine.Reference} {outer : List machine.Frame},
    PendingFrom start before → before.phase = .Normalize → before.frames.val = outer ++ [.Visit visit] →
    before.input = start.input → valid before →
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      VisitedValue row valid before after outer before.values.val value

abbrev CombineFinishes (row : machine.Reference → Usize → Span → Prop)
    (valid : machine.Reference → Prop)
    (start : machine.Reference) (operation : machine.Binary) : Prop :=
  ∀ {before : machine.Reference} {outer : List machine.Frame} {saved : List machine.Range}
      {a b : machine.Range} {av bv : ProductList},
    PendingFrom start before → before.phase = .Normalize →
    before.frames.val = outer ++ [.Combine operation] →
    before.values.val = saved ++ [a, b] → valid before →
    RangeAt (row before) before a av → RangeAt (row before) before b bv →
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      VisitedValue row valid before after outer saved (combineProducts operation av bv)

private theorem finish_fork {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    {start : machine.Reference}
    (capacity : ∀ {state}, PendingFrom start state → NormalizationRoom state)
    (keepRow : ∀ {before after id span}, NormalizationStorage before after →
      row before id span → row after id span)
    {visit : machine.Visit} {left right : Usize} {operation : machine.Binary}
    {instruction : source.Instruction} {av bv : ProductList}
    (fork : ForkAt visit.converse instruction operation left right)
    (inTape : start.input.instructions.val[visit.instruction.val]? = some instruction)
    (leftDone : VisitFinishes row valid start {visit with instruction := left} av)
    (rightDone : VisitFinishes row valid start {visit with instruction := right} bv)
    (combineDone : CombineFinishes row valid start operation) :
    VisitFinishes row valid start visit (combineProducts operation av bv) := by
  intro before outer reached active top input validBefore
  have read : before.input.instructions.val[visit.instruction.val]? = some instruction := by
    rwa [input]
  obtain ⟨⟨event, waiting⟩, ran, rfl, forks, unchanged⟩ := Gate.result_witness
    (step_top_pending_spec before outer (.Visit visit) top active
      (visit_fork_spec before visit outer top read fork (capacity reached).frames))
  let rightVisit : machine.Visit := { visit with instruction := right }
  let both := outer ++ [.Combine operation, .Visit rightVisit]
  have leftTop : waiting.frames.val = both ++ [.Visit {visit with instruction := left}] := by
    simpa [both, rightVisit, List.append_assoc] using forks
  have reachedWaiting := reached.extend (one_step ran)
  have validWaiting : valid waiting := by
    apply retains (before := before) (after := waiting) _ _ _ _ _ validBefore
    all_goals rw [unchanged]
  obtain ⟨leftAfter, leftSteps, leftRun, leftValue⟩ :=
    leftDone reachedWaiting (by rw [unchanged]; exact active) leftTop (by rw [unchanged, input]) validWaiting
  have reachedLeft := reachedWaiting.extend leftRun
  have rightTop : leftAfter.frames.val = (outer ++ [.Combine operation]) ++ [.Visit rightVisit] := by
    simpa [both, List.append_assoc] using leftValue.frames
  have leftInput := leftValue.storage.input.trans ((unchanged_storage unchanged).input.trans input)
  obtain ⟨rightAfter, rightSteps, rightRun, rightValue⟩ :=
    rightDone reachedLeft leftValue.phase rightTop leftInput leftValue.arena
  obtain ⟨a, aStack, aRange⟩ := leftValue.value
  obtain ⟨b, bStack, bRange⟩ := rightValue.value
  have waitingValues : waiting.values = before.values := by rw [unchanged]
  have stack : rightAfter.values.val = before.values.val ++ [a, b] := by
    rw [bStack, aStack, waitingValues, List.append_assoc]
    rfl
  obtain ⟨after, combineSteps, combined, value⟩ :=
    combineDone (reachedLeft.extend rightRun) rightValue.phase rightValue.frames stack rightValue.arena
      (aRange.kept_in_normalization (row := row) keepRow rightValue.storage) bRange
  refine ⟨after, leftSteps + rightSteps + combineSteps + 1, .pending ran
    ((leftRun.append_pending rightRun).append_pending combined), value.frames, value.phase, ?_, value.arena, value.value⟩
  exact ((unchanged_storage unchanged).trans leftValue.storage).trans
    (rightValue.storage.trans value.storage)

private theorem finish_replacement {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    {start before waiting : machine.Reference} {outer : List machine.Frame}
    {visit : machine.Visit} {value : ProductList}
    (reached : PendingFrom start before) (active : before.phase = .Normalize)
    (native : before.step = .ok (.Pending, waiting))
    (same : waiting = {before with frames := waiting.frames})
    (next : waiting.frames.val = outer ++ [.Visit visit])
    (input : before.input = start.input) (validBefore : valid before)
    (visitChild : VisitFinishes row valid start visit value) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      VisitedValue row valid before after outer before.values.val value := by
  have validWaiting : valid waiting := by
    apply retains (before := before) (after := waiting) _ _ _ _ _ validBefore
    all_goals rw [same]
  obtain ⟨after, steps, run, result⟩ :=
    visitChild (reached.extend (one_step native)) (by rw [same]; exact active) next (by rw [same, input]) validWaiting
  refine ⟨after, steps + 1, .pending native run, result.frames, result.phase,
    (unchanged_storage same).trans result.storage, result.arena, ?_⟩
  simpa only [show waiting.values = before.values by rw [same]] using result.value

/-- Execute one checked visit to its value. Each recursive visit decreases
either the call budget or the checked postorder instruction index. -/
theorem visit_finishes {row : machine.Reference → Usize → Span → Prop}
    {valid : machine.Reference → Prop} (retains : RetainsArena valid)
    {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (checked : SourceCertificate.SourceAt raw query tape) {start : machine.Reference}
    (instructions : start.input.instructions.val = tape.expressions.val)
    (bodies : start.input.bodies.val = tape.bodies.val)
    (capacity : ∀ {state}, PendingFrom start state → NormalizationRoom state)
    (keepRow : ∀ {before after id span}, NormalizationStorage before after →
      row before id span → row after id span)
    (leaf : ∀ (visit : machine.Visit) (span : RawSpan),
      ExprAt tape visit.instruction (.Span span) →
      VisitFinishes row valid start visit
        (normalize (sourceProgram raw) visit.depth.val visit.converse (sourceRel (.Span span))))
    (cross : ∀ operation, operation ≠ .Union → CombineFinishes row valid start operation)
    (visit : machine.Visit) (expr : RawExpr) (typed : ExprAt tape visit.instruction expr) :
    VisitFinishes row valid start visit (normalize (sourceProgram raw) visit.depth.val visit.converse
      (sourceRel expr)) := by
  generalize indexed : (visit.depth.val, visit.instruction.val) = rank
  induction rank using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing visit expr with
  | h rank ih =>
    have lower (child : machine.Visit) (body : RawExpr) (source : ExprAt tape child.instruction body)
        (less : Prod.Lex (· < ·) (· < ·) (child.depth.val, child.instruction.val)
          (visit.depth.val, visit.instruction.val)) :
        VisitFinishes row valid start child (normalize (sourceProgram raw) child.depth.val child.converse
          (sourceRel body)) := by
      exact ih _ (indexed ▸ less) child body source rfl
    have union : CombineFinishes row valid start .Union := by
      intro state outer saved a b av bv reached active top values validBefore left right
      exact finish_union_value (row := row) retains keepRow active top values left right (capacity reached) validBefore
    generalize atInstruction : visit.instruction = position at typed
    have below {entry : Usize} (earlier : entry < position) : entry.val < visit.instruction.val := by
      rw [atInstruction]
      exact (UScalar.lt_equiv _ _).mp earlier
    cases typed with
    | zero read =>
      intro before outer reached active top input validBefore
      have instruction : before.input.instructions.val[visit.instruction.val]? = some .Zero := by
        rw [input, instructions, atInstruction]
        exact read
      simpa [sourceRel, RwLog.Optimized.EpochNormalize.normalize] using
        finish_zero (row := row) retains top active instruction (capacity reached) validBefore
    | span read scope =>
      apply leaf
      rw [atInstruction]
      exact .span read scope
    | @or position a b l r read leftBefore rightBefore lhs rhs =>
      intro before outer reached active top input validBefore
      simp only [sourceRel, RwLog.Optimized.EpochNormalize.normalize]
      exact finish_fork (row := row) (visit := visit) retains capacity keepRow (.union a b) (by rwa [instructions, atInstruction])
        (lower {visit with instruction := a} l lhs (Prod.Lex.right _ (below leftBefore)))
        (lower {visit with instruction := b} r rhs (Prod.Lex.right _ (below rightBefore))) union reached active top input validBefore
    | @and position a b l r read leftBefore rightBefore lhs rhs =>
      intro before outer reached active top input validBefore
      simp only [sourceRel, RwLog.Optimized.EpochNormalize.normalize]
      exact finish_fork (row := row) (visit := visit) retains capacity keepRow (.meet a b) (by rwa [instructions, atInstruction])
        (lower {visit with instruction := a} l lhs (Prod.Lex.right _ (below leftBefore)))
        (lower {visit with instruction := b} r rhs (Prod.Lex.right _ (below rightBefore)))
        (cross .Meet (by intro eq; cases eq)) reached active top input validBefore
    | @seq position a b l r read leftBefore rightBefore lhs rhs =>
      intro before outer reached active top input validBefore
      simp only [sourceRel, RwLog.Optimized.EpochNormalize.normalize]
      by_cases h : visit.converse = true
      · rw [ite_eq_left h]
        have finish : VisitFinishes row valid start visit _ := finish_fork (row := row) (visit := visit) retains capacity keepRow (.converseCompose a b h)
          (by rwa [instructions, atInstruction])
          (lower {visit with instruction := b} r rhs (Prod.Lex.right _ (below rightBefore)))
          (lower {visit with instruction := a} l lhs (Prod.Lex.right _ (below leftBefore)))
          (cross .Compose (by intro eq; cases eq))
        simpa only [h, combineProducts] using finish reached active top input validBefore
      · have forward : visit.converse = false := by
          cases c : visit.converse
          · rfl
          · exact (h c).elim
        rw [ite_eq_right h]
        have finish : VisitFinishes row valid start visit _ := finish_fork (row := row) (visit := visit) retains capacity keepRow (.compose a b forward)
          (by rwa [instructions, atInstruction])
          (lower {visit with instruction := a} l lhs (Prod.Lex.right _ (below leftBefore)))
          (lower {visit with instruction := b} r rhs (Prod.Lex.right _ (below rightBefore)))
          (cross .Compose (by intro eq; cases eq))
        simpa only [forward, combineProducts] using finish reached active top input validBefore
    | @conv position entry body read childBefore child =>
      intro before outer reached active top input validBefore
      have reading : before.input.instructions.val[visit.instruction.val]? = some (.Conv entry) := by
        rwa [input, instructions, atInstruction]
      obtain ⟨⟨event, waiting⟩, ran, rfl, next, same⟩ := Gate.result_witness
        (step_top_pending_spec before outer (.Visit visit) top active
          (visit_conv_spec before visit _ outer top reading))
      simp only [sourceRel, RwLog.Optimized.EpochNormalize.normalize]
      exact finish_replacement (row := row) retains reached active ran same next input validBefore
        (lower {visit with instruction := entry, converse := !visit.converse} body child
          (Prod.Lex.right _ (below childBefore)))
    | @call position index symbol spelling read named spelled =>
      intro before outer reached active top input validBefore
      have actual : before.input.instructions.val[visit.instruction.val]? = some (.Call index) := by
        rwa [input, instructions, atInstruction]
      by_cases stopped : visit.depth = 0#usize
      · exact finish_stopped_call retains (sourceProgram raw) _ _ top active actual stopped (capacity reached) validBefore
      have atSource := ExprAt.call read named spelled
      obtain ⟨entry, body, selected, bodyAt, definition⟩ := source_call_body checked atSource read
      have bodyRead : before.input.bodies.val[index.val]? = some entry := by rwa [input, bodies]
      obtain ⟨⟨event, waiting⟩, ran, rfl, same, depth, earlier, next⟩ := Gate.result_witness
        (step_top_pending_spec before outer (.Visit visit) top active
          (visit_call_succ_spec before visit _ entry outer top actual bodyRead stopped))
      rw [sourceRel, ← earlier, RwLog.Optimized.EpochNormalize.normalize, definition]
      exact finish_replacement (row := row) retains reached active ran same next input validBefore
        (lower {visit with instruction := entry, depth} body bodyAt
          (Prod.Lex.left _ _ (by change depth.val < visit.depth.val; omega)))

end RwLogVerified.DirectReference
