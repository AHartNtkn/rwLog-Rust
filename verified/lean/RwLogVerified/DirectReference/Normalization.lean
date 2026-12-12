import RwLogVerified.DirectReference.Union
import RwLogVerified.SortEncode

/-! Ordered product semantics for the native worklist. -/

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

end RwLogVerified.DirectReference
