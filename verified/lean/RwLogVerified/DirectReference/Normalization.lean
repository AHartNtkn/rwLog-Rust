import RwLogVerified.DirectReference.Union
import RwLogVerified.SortEncode

/-! The ordered value and continuation invariant for the native worklist. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open RwLog.Optimized.EpochNormalize
open SourceCertificate (RawTerm RawSpan RawExpr ExprAt)

abbrev Chain := List Rel
abbrev ProductList := List Chain

export SourceCertificate (sourceSpan sourceRel)

/-- Fix the trusted program interpretation to the original typed sort
declarations, including their first-match order. -/
def sourceProgram (raw : SourceCertificate.RawProgram) : Program where
  defs := raw.defs.val.map fun (key, body) => (key, sourceRel body)
  sorts := SortEncode.typedSorts raw

private theorem lookup_member {α : Type} {entries : List (String × α)}
    {key : String} {value : α}
    (unique : (entries.map Prod.fst).Nodup) (member : (key, value) ∈ entries) :
    entries.lookup key = some value := by
  induction entries with
  | nil => simp at member
  | cons first rest ih =>
    obtain ⟨firstName, firstValue⟩ := first
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at unique member
    rcases member with first | later
    · cases first
      simp
    · have different : key ≠ firstName := by
        intro equal
        subst firstName
        exact unique.1 (List.mem_map.mpr ⟨(key, value), later, rfl⟩)
      have unequal : (key == firstName) = false := by simp [different]
      simpa [List.lookup, unequal] using ih unique.2 later

/-- A live decoded call selects the body of the fixed typed program. -/
theorem source_call_body {raw : SourceCertificate.RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {position definition : Usize} {spelling : String}
    (checked : SourceCertificate.SourceAt raw query tape)
    (encoded : ExprAt tape position (.Call spelling))
    (instruction : tape.expressions.val[position.val]? = some (.Call definition)) :
    ∃ entry body, tape.bodies.val[definition.val]? = some entry ∧
      ExprAt tape entry body ∧ (sourceProgram raw).body spelling = sourceRel body := by
  obtain ⟨body, entry, declared, selected, meaning⟩ := checked.resolve_call encoded instruction
  have member : (spelling, sourceRel body) ∈ (sourceProgram raw).defs :=
    List.mem_map.mpr ⟨(spelling, body), List.mem_of_getElem? declared, rfl⟩
  have distinct : ((sourceProgram raw).defs.map Prod.fst).Nodup := by
    simpa only [sourceProgram, List.map_map, Function.comp_def] using checked.definition_names_distinct
  exact ⟨entry, body, selected, meaning, by
    simp [ProgramOf.body, lookup_member distinct member]⟩

/-- Apply one pinned binary operation to two normalized operand lists. -/
def combineProducts : machine.Binary → ProductList → ProductList → ProductList
  | .Union, left, right => left ++ right
  | .Compose, left, right => left.flatMap fun p => right.filterMap (joinSeq p)
  | .Meet, left, right => left.flatMap fun p => right.filterMap (mkAnd p)

/-- The pending continuation, from the physical top frame to the round
result. It refers only to checked source visits and pinned product algebra. -/
inductive Continuation (P : Program) (tape : source.SourceTape) :
    List machine.Frame → List ProductList → ProductList → Prop where
  | done (result : ProductList) : Continuation P tape [] [result] result
  | visit {visit : machine.Visit} {expr : RawExpr} {outer values result}
      (source : ExprAt tape visit.instruction expr)
      (next : Continuation P tape outer
        (values ++ [normalize P visit.depth.val visit.converse (sourceRel expr)]) result) :
      Continuation P tape (outer ++ [.Visit visit]) values result
  | combine {operation : machine.Binary} {outer values left right result}
      (next : Continuation P tape outer (values ++ [combineProducts operation left right]) result) :
      Continuation P tape (outer ++ [.Combine operation]) (values ++ [left, right]) result

def boundary : Option Rel → Option Span
  | some (.span s) => some s
  | _ => none

def BoundaryAt (row : Usize → Span → Prop) : Option Usize → Option Span → Prop
  | some id, some s => row id s
  | none, none => True
  | _, _ => False

theorem BoundaryAt.mapRow {left right : Usize → Span → Prop}
    (keep : ∀ {id span}, left id span → right id span)
    {id : Option Usize} {span : Option Span} (known : BoundaryAt left id span) :
    BoundaryAt right id span := by
  cases id <;> cases span
  · trivial
  · exact known
  · exact known
  · exact keep known

/-- A compressed product keeps the singleton row, or the two span boundaries
and a remaining call. Row meaning is supplied by the native readback proof. -/
inductive ProductAt (row : Usize → Span → Prop) : machine.Product → Chain → Prop where
  | closed {id s} (reads : row id s) : ProductAt row (.Closed id) [.span s]
  | opened {first last chain} (remaining : (toRel chain).calls ≠ [])
      (starts : BoundaryAt row first (boundary chain.head?))
      (ends : BoundaryAt row last (boundary chain.getLast?)) :
      ProductAt row (.Open first last) chain

theorem ProductAt.mapRow {left right : Usize → Span → Prop}
    (keep : ∀ {id span}, left id span → right id span)
    {product : machine.Product} {chain : Chain} (known : ProductAt left product chain) :
    ProductAt right product chain := by
  cases known with
  | closed reads => exact .closed (keep reads)
  | opened calls starts ends => exact .opened calls (starts.mapRow keep) (ends.mapRow keep)

structure RangeAt (row : Usize → Span → Prop) (state : machine.Reference)
    (range : machine.Range) (value : ProductList) : Prop where
  ordered : range.first.val ≤ range.end.val
  bounded : range.end.val ≤ state.products.val.length
  exact : List.Forall₂ (ProductAt row) (rangeProducts state range) value

theorem RangeAt.mapRow {left right : Usize → Span → Prop}
    (keep : ∀ {id span}, left id span → right id span) {state : machine.Reference}
    {range : machine.Range} {value : ProductList} (known : RangeAt left state range value) :
    RangeAt right state range value :=
  ⟨known.ordered, known.bounded, known.exact.imp fun _ _ product => product.mapRow keep⟩

abbrev RoundValuesAt (row : Usize → Span → Prop) (state : machine.Reference) (values : List ProductList) : Prop :=
  List.Forall₂ (RangeAt row state) state.values.val values

private theorem RangeAt.append_pool {row : Usize → Span → Prop} {before after : machine.Reference}
    {range : machine.Range} {value : ProductList} (known : RangeAt row before range value)
    {added : List machine.Product} (append : after.products.val = before.products.val ++ added) :
    RangeAt row after range value := by
  refine ⟨known.ordered, by rw [append, List.length_append]; have := known.bounded; omega, ?_⟩
  change List.Forall₂ (ProductAt row) (window after.products.val range.first.val range.end.val) value
  rw [append, window_retained _ _ known.ordered known.bounded]
  exact known.exact

private theorem RoundValuesAt.retained {row : Usize → Span → Prop} {before after : machine.Reference}
    {values : List ProductList} (known : RoundValuesAt row before values)
    {added : List machine.Product} (append : after.products.val = before.products.val ++ added)
    (stack : after.values.val = before.values.val) : RoundValuesAt row after values := by
  unfold RoundValuesAt at known ⊢
  rw [stack]
  exact known.imp fun _ _ h => h.append_pool append

/-- One invariant for the normalizing round. A union at the top contributes
one ordered value, whether still copying or already stored in a window. -/
inductive Normalizing (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    (state : machine.Reference) (result : ProductList) : Prop where
  | dispatch {values}
      (phase : state.phase = .Normalize) (stack : RoundValuesAt row state values)
      (remaining : Continuation P tape state.frames.val values result) :
      Normalizing P tape row state result
  | union {values outer left right output queued value}
      (phase : state.phase = .Normalize) (stack : RoundValuesAt row state values)
      (top : state.frames.val = outer ++ [.Union left right output])
      (work : UnionWork state left right output queued)
      (denotes : List.Forall₂ (ProductAt row) queued value)
      (remaining : Continuation P tape outer (values ++ [value]) result) :
      Normalizing P tape row state result


theorem Normalizing.mapRow {P tape state result} {left right : Usize → Span → Prop}
    (keep : ∀ {id span}, left id span → right id span) (known : Normalizing P tape left state result) :
    Normalizing P tape right state result := by
  cases known with
  | dispatch phase stack remaining =>
    exact .dispatch phase (stack.imp fun _ _ value => value.mapRow keep) remaining
  | union phase stack top work denotes remaining =>
    exact .union phase (stack.imp fun _ _ value => value.mapRow keep) top work
      (denotes.imp fun _ _ value => value.mapRow keep) remaining

theorem values_append_pool {row : Usize → Span → Prop} {before after : machine.Reference}
    {windows : List machine.Range} {values : List ProductList}
    (known : List.Forall₂ (RangeAt row before) windows values)
    {added : List machine.Product} (append : after.products.val = before.products.val ++ added) :
    List.Forall₂ (RangeAt row after) windows values :=
  known.imp fun _ _ h => h.append_pool append

theorem add_value {row : Usize → Span → Prop} {state : machine.Reference}
    {windows : List machine.Range} {values : List ProductList}
    (known : List.Forall₂ (RangeAt row state) windows values) {range : machine.Range} {value : ProductList}
    (last : RangeAt row state range value) :
    List.Forall₂ (RangeAt row state) (windows ++ [range]) (values ++ [value]) := by
  induction known with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

/-- The actual initial native worklist is committed to the pinned root
normalization for depth zero. -/
theorem new_normalizing (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    (input : machine.Input) (query : RawExpr) (source : ExprAt tape input.root query) :
    machine.Reference.new input ⦃ state =>
      Normalizing P tape row state (normalize P 0 false (sourceRel query)) ⦄ := by
  apply WP.spec_mono (new_spec input)
  intro state checked
  rcases checked with ⟨_, _, _, _, _, frames, _, values, _, phase⟩
  refine .dispatch (values := []) phase ?_ ?_
  · change List.Forall₂ (RangeAt row state) state.values.val []
    rw [values]
    exact .nil
  · rw [frames]
    exact Continuation.visit (visit := ⟨input.root, 0#usize, false⟩) (outer := []) (values := []) source (.done _)

/-- Both native union branches preserve the same pending round result. The
physical amount of work left may change while its expected value stays fixed. -/
theorem step_union_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {result value : ProductList} {values : List ProductList}
    {outer : List machine.Frame} {left right : machine.Range} {output : Usize} {queued : List machine.Product}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Union left right output])
    (work : UnionWork before left right output queued)
    (denotes : List.Forall₂ (ProductAt row) queued value)
    (remaining : Continuation P tape outer (values ++ [value]) result)
    (productRoom : before.products.val.length < Usize.max) (valueRoom : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Union left right output) top phase
  apply WP.spec_mono (union_work_spec before outer left right output queued work top productRoom valueRoom)
  rintro ⟨event, after⟩ ⟨pending, service⟩
  refine ⟨pending, ?_⟩
  cases service with
  | copied frames products same work =>
    have stackSame : after.values.val = before.values.val := by rw [same]
    have phaseSame : after.phase = .Normalize := by rw [same]; exact phase
    exact .union phaseSame (stack.retained products stackSame) frames work denotes remaining
  | finished frames stepped same report =>
    have phaseSame : after.phase = .Normalize := by rw [same]; exact phase
    have poolSame : after.products.val = before.products.val := by rw [same]
    have keepPool : after.products.val = before.products.val ++ [] := by simpa using poolSame
    have complete : RangeAt row after ⟨output, before.products.len⟩ value := by
      refine ⟨?_, ?_, ?_⟩
      · exact work.outputBound
      · simp [poolSame]
      · rw [report]
        exact denotes
    refine .dispatch (values := values ++ [value]) phaseSame ?_ ?_
    · change List.Forall₂ (RangeAt row after) after.values.val (values ++ [value])
      rw [stepped]
      exact add_value (values_append_pool stack keepPool) complete
    · rw [frames]
      exact remaining


private theorem keep_continuation {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before after : machine.Reference} {values : List ProductList} {result : ProductList}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (same : after = { before with frames := after.frames })
    (next : Continuation P tape after.frames.val values result) :
    Normalizing P tape row after result := by
  refine .dispatch (values := values) ?_ ?_ next
  · rw [same]; exact phase
  · have pool : after.products.val = before.products.val ++ [] := by rw [same]; simp
    have frame : after.values.val = before.values.val := by rw [same]
    exact stack.retained pool frame

/-- The zero visit discharges precisely its empty normalized value in the
same round invariant. -/
theorem step_zero_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {values : List ProductList} {result : ProductList}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some .Zero)
    (remaining : Continuation P tape outer (values ++ [[]]) result)
    (room : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  apply WP.spec_mono (visit_zero_spec before visit outer top instruction room)
  rintro ⟨event, after⟩ ⟨pending, frames, valuesEq, kept⟩
  refine ⟨pending, .dispatch (values := values ++ [[]]) ?_ ?_ ?_⟩
  · rw [kept]; exact phase
  · have pool : after.products.val = before.products.val ++ [] := by rw [kept]; simp
    have empty : RangeAt row after ⟨before.products.len, before.products.len⟩ [] := by
      refine ⟨le_rfl, ?_, ?_⟩
      · simp [pool]
      · simp [rangeProducts, window]
    change List.Forall₂ (RangeAt row after) after.values.val (values ++ [[]])
    rw [valuesEq]
    exact add_value (values_append_pool stack pool) empty
  · rw [frames]
    exact remaining

/-- Converse leaves the current round obligation unchanged while replacing
its top visit with the checked child in the opposite orientation. -/
theorem step_conv_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {values : List ProductList} {result : ProductList} {entry : Usize} {body : RawExpr}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Conv entry))
    (encoded : ExprAt tape entry body)
    (remaining : Continuation P tape outer
      (values ++ [normalize P visit.depth.val visit.converse (sourceRel (.Conv body))]) result) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  apply WP.spec_mono (visit_conv_spec before visit entry outer top instruction)
  rintro ⟨event, after⟩ ⟨pending, frames, same⟩
  refine ⟨pending, keep_continuation phase stack same ?_⟩
  rw [frames]
  let next : machine.Visit := { visit with instruction := entry, converse := !visit.converse }
  apply Continuation.visit (visit := next) encoded
  simpa [sourceRel, RwLog.Optimized.EpochNormalize.normalize, next] using remaining

/-- The ordered binary fork evaluates each encoded child, then uses the
pinned algebra already required by the continuation. -/
theorem step_fork_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {values : List ProductList} {result : ProductList} {instruction : source.Instruction}
    {op : machine.Binary} {left right : Usize} {l r : RawExpr}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Visit visit])
    (read : before.input.instructions.val[visit.instruction.val]? = some instruction)
    (routing : ForkAt visit.converse instruction op left right)
    (leftAt : ExprAt tape left l) (rightAt : ExprAt tape right r)
    (remaining : Continuation P tape outer (values ++ [combineProducts op
      (normalize P visit.depth.val visit.converse (sourceRel l))
      (normalize P visit.depth.val visit.converse (sourceRel r))]) result)
    (room : before.frames.val.length + 2 ≤ Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  apply WP.spec_mono (visit_fork_spec before visit outer top read routing room)
  rintro ⟨event, after⟩ ⟨pending, frames, same⟩
  refine ⟨pending, keep_continuation phase stack same ?_⟩
  let leftVisit : machine.Visit := { visit with instruction := left }
  let rightVisit : machine.Visit := { visit with instruction := right }
  let leftValue := normalize P visit.depth.val visit.converse (sourceRel l)
  let rightValue := normalize P visit.depth.val visit.converse (sourceRel r)
  have combined : Continuation P tape (outer ++ [.Combine op]) (values ++ [leftValue, rightValue]) result :=
    .combine remaining
  have rhs : Continuation P tape ((outer ++ [.Combine op]) ++ [.Visit rightVisit])
      (values ++ [leftValue]) result := by
    apply Continuation.visit (visit := rightVisit) rightAt
    simpa [rightVisit, rightValue, List.append_assoc] using combined
  have lhs := Continuation.visit (visit := leftVisit) leftAt rhs
  rw [frames]
  simpa [List.append_assoc] using lhs

private theorem open_is_not_singleton {chain : Chain} (calls : (toRel chain).calls ≠ []) :
    productSpan chain = none := by
  unfold productSpan
  split
  · exact False.elim (calls rfl)
  · rfl

/-- Meaning of the values ready for emission: exact ordered row-to-span
coverage and the same open/closed classification as the pinned products. -/
theorem collect_products {row : Usize → Span → Prop} {physical : List machine.Product}
    {logical : ProductList} (represents : List.Forall₂ (ProductAt row) physical logical) :
    List.Forall₂ row (physical.filterMap emission) (logical.filterMap productSpan) ∧
      allClosed physical = (logical.all fun p => (productSpan p).isSome) := by
  induction represents with
  | nil => exact ⟨.nil, rfl⟩
  | cons head _ ih =>
    cases head with
    | closed reads =>
      exact ⟨.cons reads ih.1, by simpa [allClosed, emission, productSpan] using ih.2⟩
    | opened calls _ _ =>
      have none := open_is_not_singleton calls
      exact ⟨by simpa [List.filterMap_cons, none, emission] using ih.1, by simp [none, allClosed, emission]⟩

/-- The public step enters observation on the exact, represented pinned
product list; completeness is governed by its checked final-round flag. -/
theorem step_enter_pinned_round {row : Usize → Span → Prop} {before : machine.Reference}
    {P : Program} {query : Rel} {range : machine.Range}
    (phase : before.phase = .Normalize) (frames : before.frames.val = [])
    (values : before.values.val = [range])
    (represented : RangeAt row before range (normalize P before.depth.val false query)) :
    before.step ⦃ event after => event = .Pending ∧ EmittingPrefix after range.first.val range true [] ∧
      List.Forall₂ row ((rangeProducts after range).filterMap emission) (roundSpans P query before.depth.val) ∧
      allClosed (rangeProducts after range) = roundFinal P query before.depth.val ⦄ := by
  apply WP.spec_mono (step_round_entry before range phase frames values represented.ordered represented.bounded)
  rintro ⟨event, after⟩ ⟨pending, _, exactState, entered⟩
  have same : after.products = before.products := by rw [exactState]
  refine ⟨pending, entered, ?_⟩
  have level := collect_products represented.exact
  rw [normalize_products, filterProductSpans_eq_roundSpans, allProductSpan_isSome_eq_roundFinal] at level
  simpa only [rangeProducts, same] using level


/-- A stopped call contributes exactly the pinned opaque call chain, with
no span boundary or emission. -/
theorem step_call_zero_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {values : List ProductList} {result : ProductList} {definition : Usize} {spelling : String}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Call definition))
    (depth : visit.depth = 0#usize)
    (remaining : Continuation P tape outer
      (values ++ [normalize P visit.depth.val visit.converse (.call spelling)]) result)
    (productRoom : before.products.val.length < Usize.max) (valueRoom : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  apply WP.spec_mono (visit_call_zero_spec before visit definition outer top instruction depth productRoom valueRoom)
  rintro ⟨_, after⟩ ⟨pending, frames, pool, stored, same⟩
  let chain : Chain := [if visit.converse then .conv (.call spelling) else .call spelling]
  have represented : ProductAt row (.Open none none) chain := by
    refine .opened ?_ ?_ ?_ <;> cases h : visit.converse <;> simp [chain, h, toRel, RelOf.calls, boundary, BoundaryAt]
  have range : RangeAt row after ⟨before.products.len, after.products.len⟩ [chain] := by
    refine ⟨by simp [pool], by simp, ?_⟩
    have selected : rangeProducts after ⟨before.products.len, after.products.len⟩ = [.Open none none] := by
      change window after.products.val before.products.len.val after.products.val.length = _
      rw [show window after.products.val before.products.len.val after.products.val.length =
        after.products.val.drop before.products.len.val by simp [window, ← List.length_drop], pool, alloc.vec.Vec.len_val, List.drop_append_of_le_length (Nat.le_refl _)]
      simp
    rw [selected]
    exact .cons represented .nil
  refine ⟨pending, .dispatch (values := values ++ [[chain]]) ?_ ?_ ?_⟩
  · rw [same]; exact phase
  · change List.Forall₂ (RangeAt row after) after.values.val (values ++ [[chain]])
    rw [stored]
    exact add_value (values_append_pool stack pool) range
  · rw [frames]
    simpa [RwLog.Optimized.EpochNormalize.normalize, depth, chain] using remaining

/-- A body selected by the source checker continues the same pinned
normalization obligation at one smaller unfolding depth. -/
theorem step_call_succ_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {values : List ProductList} {result : ProductList} {definition entry : Usize} {spelling : String} {body : RawExpr}
    (phase : before.phase = .Normalize) (stack : RoundValuesAt row before values)
    (top : before.frames.val = outer ++ [.Visit visit])
    (instruction : before.input.instructions.val[visit.instruction.val]? = some (.Call definition))
    (bodyRead : before.input.bodies.val[definition.val]? = some entry) (depth : visit.depth ≠ 0#usize)
    (encoded : ExprAt tape entry body) (bodyMeaning : P.body spelling = sourceRel body)
    (remaining : Continuation P tape outer
      (values ++ [normalize P visit.depth.val visit.converse (.call spelling)]) result) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  apply WP.spec_mono (visit_call_succ_spec before visit definition entry outer top instruction bodyRead depth)
  rintro ⟨_, _⟩ ⟨pending, same, nextDepth, earlier, frames⟩
  refine ⟨pending, keep_continuation phase stack same ?_⟩
  let next : machine.Visit := { visit with instruction := entry, depth := nextDepth }
  rw [frames]
  apply Continuation.visit (visit := next) encoded
  have unfoldOne : normalize P visit.depth.val visit.converse (.call spelling) =
      normalize P nextDepth.val visit.converse (sourceRel body) := by
    rw [← earlier, RwLog.Optimized.EpochNormalize.normalize, bodyMeaning]
  simpa [next, unfoldOne] using remaining


private theorem products_append {row : Usize → Span → Prop} {left right : List machine.Product}
    {leftValue rightValue : ProductList}
    (l : List.Forall₂ (ProductAt row) left leftValue) (r : List.Forall₂ (ProductAt row) right rightValue) :
    List.Forall₂ (ProductAt row) (left ++ right) (leftValue ++ rightValue) := by
  induction l with
  | nil => exact r
  | cons head _ ih => exact .cons head ih

/-- The actual combine step establishes the ordered union obligation from
its two already evaluated ranges. The same `Normalizing` invariant then
covers every subsequent native copy and final value transfer. -/
theorem step_union_prepare_normalizing {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {result leftValue rightValue : ProductList} {values : List ProductList}
    {outer : List machine.Frame} {saved : List machine.Range} {left right : machine.Range}
    (phase : before.phase = .Normalize) (stack : List.Forall₂ (RangeAt row before) saved values)
    (top : before.frames.val = outer ++ [.Combine .Union])
    (read : before.values.val = saved ++ [left, right])
    (lhs : RangeAt row before left leftValue) (rhs : RangeAt row before right rightValue)
    (remaining : Continuation P tape outer (values ++ [leftValue ++ rightValue]) result) :
    before.step ⦃ event after => event = .Pending ∧ Normalizing P tape row after result ⦄ := by
  apply step_top_pending_spec before outer (.Combine .Union) top phase
  apply WP.spec_mono (combine_union_spec before left right outer top saved read
    lhs.ordered lhs.bounded rhs.ordered rhs.bounded)
  rintro ⟨_, after⟩ ⟨pending, popped, frames, same, work⟩
  have phaseSame : after.phase = .Normalize := by rw [same]; exact phase
  have pool : after.products.val = before.products.val ++ [] := by rw [same]; simp
  have kept : RoundValuesAt row after values := by
    change List.Forall₂ (RangeAt row after) after.values.val values
    rw [popped]
    exact values_append_pool stack pool
  exact ⟨pending, .union phaseSame kept frames work (products_append lhs.exact rhs.exact) remaining⟩

end RwLogVerified.DirectReference
