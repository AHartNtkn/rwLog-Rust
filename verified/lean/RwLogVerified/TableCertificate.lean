import RwLogVerified.GroundCertificate
import RwLogVerified.SpanEndpoints
import RwLogVerified.SpanGuards
import RwLogVerified.TableFactRules

/-! A table certificate gives both a positive derivation for each retained
row and a closed valuation for the demanded graph. -/
namespace RwLogVerified.TableCertificate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open TableScan (Pair Has HasValue DerivationsAt Accepted selected read_vec)
open TableLookup (key_equal_eval)
open SourceCertificate (SourceAt ExprAt RawProgram RawExpr SpanAt sourceRel sourceSpan returnedBind)
open DirectReference (sourceProgram source_call_body lookup_member)
open Runtime.Term (Node)
open SpanEndpoints (PatternAt PatternHeadAt)

def decode (key : Nat → GTerm) (pair : Pair) : GTerm × GTerm :=
  (key pair.1.val, key pair.2.val)

def decodedRows (key : Nat → GTerm) (rows : Slice table.Row) : PRel :=
  {point | ∃ pair, Has rows.val pair ∧ decode key pair = point}

export TableScan (valueRelation)

theorem reverse_relation (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (arena : Option table.TableArena) (value : table.RowValue) :
    valueRelation spell M key arena (TableScan.reversedValue value) =
      (valueRelation spell M key arena value).inv := by
  cases value with
  | Ground pair =>
    obtain ⟨left, right⟩ := pair
    ext ⟨a, b⟩
    simp [TableScan.reversedValue, valueRelation, PRel.inv, and_comm]
  | Span id reverse =>
    cases arena with
    | none => rfl
    | some storage =>
      cases rowAt : storage.spans.val[id.val]? with
      | none => simp [TableScan.reversedValue, valueRelation, rowAt, PRel.inv]
      | some row =>
        cases reverse with
        | false =>
          simp only [TableScan.reversedValue, Bool.not_false, valueRelation, rowAt]
          exact ScopedSpans.rowDenotation_swap spell M storage row
        | true =>
          simp only [TableScan.reversedValue, Bool.not_true, valueRelation, rowAt,
            ScopedSpans.rowDenotation_swap]
          rfl

export TableScan (relationRows)

theorem relationRows_ground {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} {rows : Slice table.Row} (ground : TableScan.AllGround rows.val) :
    relationRows spell M key arena rows = decodedRows key rows := by
  ext point
  constructor
  · rintro ⟨value, ⟨row, stored, rfl⟩, member⟩
    obtain ⟨pair, shape⟩ := ground row stored
    rw [shape, valueRelation] at member
    exact ⟨pair, ⟨row, stored, shape⟩, (Set.mem_singleton_iff.mp member).symm⟩
  · rintro ⟨pair, present, rfl⟩
    exact ⟨.Ground pair, present, rfl⟩

/-- A projected restriction keeps one endpoint of a scoped span, including
the constraints on its shared variables. -/
def EndpointAt (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (arena : Option table.TableArena) (bound : table.Endpoint) (term : GTerm) : Prop :=
  match bound with
  | .Ground id => term = key id.val
  | .Projected span right =>
    ∃ other, (if right then (other, term) else (term, other)) ∈
      valueRelation spell M key arena (.Span span false)

def Matches (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm) (arena : Option table.TableArena)
    (demand : table.DemandKey) (point : GTerm × GTerm) : Prop :=
  (∀ left, demand.left = some left → EndpointAt spell M key arena left point.1) ∧
  (∀ right, demand.right = some right → EndpointAt spell M key arena right point.2)

private theorem projection_member {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} {projection : table.SeedProjection} {term : GTerm}
    (held : EndpointAt spell M key arena (.Projected projection.span projection.endpoint_right) term) :
    TableScan.ValueTyped spell arena (TableScan.projectedValue projection) ∧
      ∃ mate, (if projection.demand_right then (term, mate) else (mate, term)) ∈
        valueRelation spell M key arena (TableScan.projectedValue projection) := by
  obtain ⟨mate, member⟩ := held
  have physical : TableScan.ValueTyped spell arena (TableScan.projectedValue projection) := by
    cases arena with
    | none => exact member.elim
    | some storage =>
      cases stored : storage.spans.val[projection.span.val]? with
      | none => simp [valueRelation, stored] at member
      | some row =>
        have decoded :
            (if projection.endpoint_right then (mate, term) else (term, mate)) ∈
              ScopedSpans.rowDenotation spell M storage row := by
          simpa [valueRelation, stored, ScopedSpans.orientedRow] using member
        obtain ⟨span, typed, _⟩ := decoded
        exact ⟨storage, row, span, rfl, stored, typed⟩
  refine ⟨physical, mate, ?_⟩
  have swapped : valueRelation spell M key arena (.Span projection.span true) =
      (valueRelation spell M key arena (.Span projection.span false)).inv :=
    reverse_relation spell M key arena (.Span projection.span false)
  rcases projection with ⟨_, endpointRight, demandRight⟩
  cases endpointRight <;> cases demandRight <;>
    simpa [TableScan.projectedValue, swapped, PRel.inv] using member

private theorem projection_witness {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} {demand : table.DemandKey} {right : Bool} {term : GTerm}
    (held : ∀ endpoint, (if right then demand.right else demand.left) = some endpoint →
      EndpointAt spell M key arena endpoint term) :
    TableScan.ProjectionTyped spell arena (TableScan.projectionAt demand right) ∧
      ∃ mate, match TableScan.projectionDenotation spell M key arena (TableScan.projectionAt demand right) with
      | none => mate = term
      | some projected => (if right then (term, mate) else (mate, term)) ∈ projected := by
  cases selected : TableScan.projectionAt demand right with
  | none => exact ⟨trivial, term, rfl⟩
  | some projection =>
    obtain ⟨side, endpoint⟩ := TableScan.projection_endpoint selected
    obtain ⟨physical, mate, oriented⟩ := projection_member (projection := projection) (held _ endpoint)
    exact ⟨physical, mate, by simpa [TableScan.projectionDenotation, side] using oriented⟩

private theorem projected_endpoint {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} {span : Usize} {flipped : Bool} {point : GTerm × GTerm}
    (member : point ∈ valueRelation spell M key arena (.Span span flipped)) (right : Bool) :
    EndpointAt spell M key arena (.Projected span (if right then !flipped else flipped))
      (if right then point.2 else point.1) := by
  cases flipped with
  | false =>
    cases right
    · exact ⟨point.2, member⟩
    · exact ⟨point.1, member⟩
  | true =>
    have swapped := reverse_relation spell M key arena (.Span span false)
    change valueRelation spell M key arena (.Span span true) =
      (valueRelation spell M key arena (.Span span false)).inv at swapped
    rw [swapped] at member
    cases right
    · exact ⟨point.2, member⟩
    · exact ⟨point.1, member⟩

def pairs (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (snapshot : table.TableClaim) (demand : table.DemandKey) : PRel :=
  match selected snapshot demand with
  | some rows => relationRows spell M key snapshot.arena rows
  | none => ∅

def unbound_pairs (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (snapshot : table.TableClaim) (instruction : Usize) : PRel :=
  pairs spell M key snapshot (TableScan.unbound instruction)

def unboundGroundPairs (key : Nat → GTerm) (snapshot : table.TableClaim) (instruction : Usize) : PRel :=
  match selected snapshot (TableScan.unbound instruction) with
  | some rows => decodedRows key rows
  | none => ∅

private theorem match_unbound {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} (instruction : Usize) (point : GTerm × GTerm) :
    Matches spell M key arena ⟨instruction, none, none⟩ point := by
  simp [Matches]

private def EndpointConflict (input : machine.Input) (arena : Option table.TableArena)
    (bound : Option table.Endpoint) (term : Usize) : Prop :=
  table.valid_bound input bound = .ok true ∧ table.endpoint_conflict input arena bound term = .ok true

private theorem tested_ground {input : machine.Input} {term : Usize}
    (run : table.is_ground input term = .ok true) : input.term_ground.val[term.val]? = some true := by
  cases atTerm : input.term_ground.val[term.val]? with
  | none => simp [table.is_ground, read_vec, atTerm, bind_ok] at run
  | some answer => cases answer <;> simp_all [table.is_ground, read_vec, bind_ok]

private theorem restricted_leaf {scope : ground.Scope} {demand : table.DemandKey}
    {arena : Option table.TableArena} {left right : Usize} {window : source.Window} {outcome : ground.Seed}
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left right window))
    (run : table.restricted_seed scope arena demand = .ok outcome) (supported : outcome ≠ .Unsupported) :
    ground.seed scope demand.instruction = .ok outcome ∨ outcome = .Empty ∧
      (EndpointConflict scope.input arena demand.left left ∨ EndpointConflict scope.input arena demand.right right) := by
  simp only [table.restricted_seed, read_vec, bind_ok, instruction] at run
  obtain ⟨validLeft, checkedLeft, tail⟩ := returnedBind run
  cases validLeft
  · exact (supported (Result.ok_injective tail).symm).elim
  simp only at tail
  obtain ⟨validRight, checkedRight, tail⟩ := returnedBind tail
  cases validRight
  · exact (supported (Result.ok_injective tail).symm).elim
  simp only at tail
  obtain ⟨badLeft, testedLeft, tail⟩ := returnedBind tail
  cases badLeft
  · obtain ⟨badRight, testedRight, tail⟩ := returnedBind tail
    cases badRight
    · exact .inl tail
    · exact .inr ⟨(Result.ok_injective tail).symm, .inr ⟨checkedRight, testedRight⟩⟩
  · exact .inr ⟨(Result.ok_injective tail).symm, .inl ⟨checkedLeft, testedLeft⟩⟩

private theorem restricted_pair {scope : ground.Scope} {arena : Option table.TableArena}
    {demand : table.DemandKey} {a b : Usize}
    (proved : table.restricted_seed scope arena demand = .ok (.Pair a b)) :
    ground.seed scope demand.instruction = .ok (.Pair a b) := by
  cases found : scope.input.instructions.val[demand.instruction.val]? with
  | none => simp [table.restricted_seed, read_vec, bind_ok, found] at proved
  | some instruction =>
    cases instruction with
    | Span _ _ _ =>
      rcases restricted_leaf found proved (by intro h; cases h) with success | ⟨impossible, _⟩
      · exact success
      · cases impossible
    | Zero | Or _ _ | And _ _ | Seq _ _ | Conv _ | Call _ =>
      simp [table.restricted_seed, read_vec, bind_ok, found] at proved

private def GroundPair (input : machine.Input) (pair : Pair) : Prop :=
  input.term_ground.val[pair.1.val]? = some true ∧
    input.term_ground.val[pair.2.val]? = some true

private theorem fact_ground {scope : ground.Scope} {arena : Option table.TableArena}
    {facts : alloc.vec.Vec table.Fact} (verified : TableScan.CheckedFacts scope arena facts)
    {index : Usize} {fact : table.Fact} (found : facts.val[index.val]? = some fact)
    {pair : Pair} (ground : fact.value = .Ground pair) : GroundPair scope.input pair := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact pair with
  | h rank ih =>
    have earlier {id : Usize} {child : table.Fact} {p : Pair}
        (old : TableFactRules.Earlier facts index id child) (value : child.value = .Ground p) :
        GroundPair scope.input p := ih id.val (by have := old.before; omega) old.stored value rfl
    rcases verified index fact found with valid | seed | fused
    · obtain ⟨_, _, rule⟩ := TableFactRules.accepted valid
      cases rule with
      | leaf tested value =>
        obtain rfl := table.RowValue.Ground.inj (ground.symm.trans value)
        exact GroundCertificate.pair_flags (restricted_pair tested)
      | disjunction old _ same | call _ old _ same =>
        exact earlier old (same.trans ground)
      | @converse _ _ previous old _ value =>
        have shape := value.trans ground
        cases prior : previous.value with
        | Ground endpoints =>
          obtain rfl := table.RowValue.Ground.inj (by simpa [prior, TableScan.reversedValue] using shape)
          exact ⟨(earlier old prior).2, (earlier old prior).1⟩
        | Span id reverse => simp [prior, TableScan.reversedValue] at shape
      | meet old _ _ _ prior _ value =>
        obtain rfl := table.RowValue.Ground.inj (ground.symm.trans value)
        exact earlier old prior
      | sequence left right _ _ first last value =>
        obtain rfl := table.RowValue.Ground.inj (ground.symm.trans value)
        exact ⟨(earlier left first).1, (earlier right last).2⟩
    · obtain ⟨_, _, _, _, _, value, _, _, _⟩ := seed
      cases ground.symm.trans value
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, value, _, _⟩ := fused
      cases ground.symm.trans value

/-- The ground portion of the table refers only to canonical ground source handles. -/
theorem row_ground {scope : ground.Scope} {snapshot : table.TableClaim} {demand : table.DemandKey}
    {rows : Slice table.Row} {pair : Pair} (verified : DerivationsAt scope snapshot)
    (selectedHere : selected snapshot demand = some rows) (present : Has rows.val pair) :
    scope.input.term_ground.val[pair.1.val]? = some true ∧
      scope.input.term_ground.val[pair.2.val]? = some true := by
  obtain ⟨row, stored, ground⟩ := present
  obtain ⟨_, facts, checked, proofs⟩ := verified.rows _ _ selectedHere
  obtain ⟨fact, placed, _, same⟩ := proofs row stored
  exact fact_ground checked placed (same.trans ground)

private theorem instruction_at {tape : source.SourceTape} {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) : ∃ instruction, tape.expressions.val[position.val]? = some instruction := by
  cases typed <;> exact ⟨_, by assumption⟩

private theorem leaf_input {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {key : Nat → GTerm} {S : Sorts} (source : GroundCertificate.ScopeAt tape scope spell key S) :
    DirectReference.LeafInputAt spell tape scope.input := by
  refine ⟨source.expressions.symm, Slice.ext _ _ ?_, source.guards.symm, source.spells⟩
  rw [Runtime.Term.deref_list, source.terms]

private theorem address_typed {tape : source.SourceTape} {demand : table.DemandKey}
    {pc : Usize} {left right : Option table.Endpoint} {expr : RawExpr}
    (same : demand = ⟨pc, left, right⟩) (typed : ExprAt tape pc expr) :
    ExprAt tape demand.instruction expr := by
  subst demand
  exact typed

private theorem binary_operands {tape : source.SourceTape} {scope : ground.Scope}
    {fact first second : table.Fact} {expr : RawExpr} {operation : machine.Binary}
    (instructions : scope.input.instructions.val = tape.expressions.val)
    (typed : ExprAt tape fact.demand.instruction expr)
    (rule : TableScan.BinaryRule scope fact first second operation) :
    ∃ lhs rhs, ExprAt tape first.demand.instruction lhs ∧ ExprAt tape second.demand.instruction rhs ∧
      ∀ M rho, denoteAt M rho (sourceRel expr) = ScopedSpans.applyRelation operation
        (denoteAt M rho (sourceRel lhs)) (denoteAt M rho (sourceRel rhs)) := by
  cases rule with
  | meet read atLeft atRight =>
    rw [instructions] at read
    cases typed with
    | and record _ _ lhs rhs =>
      obtain ⟨rfl, rfl⟩ := source.Instruction.And.inj (Option.some.inj (read.symm.trans record))
      exact ⟨_, _, atLeft.symm ▸ lhs, atRight.symm ▸ rhs, by intros; rfl⟩
    | _ => simp_all
  | sequence read atLeft atRight =>
    rw [instructions] at read
    cases typed with
    | seq record _ _ lhs rhs =>
      obtain ⟨rfl, rfl⟩ := source.Instruction.Seq.inj (Option.some.inj (read.symm.trans record))
      exact ⟨_, _, atLeft.symm ▸ lhs, atRight.symm ▸ rhs, by intros; rfl⟩
    | _ => simp_all

private theorem fact_value_typed {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {arena : Option table.TableArena} {facts : alloc.vec.Vec table.Fact}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (verified : TableScan.CheckedFacts scope arena facts)
    {index : Usize} {fact : table.Fact} (found : facts.val[index.val]? = some fact)
    {expr : RawExpr} (typed : ExprAt tape fact.demand.instruction expr) :
    TableScan.ValueTyped spell arena fact.value := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact expr with
  | h rank ih =>
    have earlier {id : Usize} {child : table.Fact} {rel : RawExpr}
        (old : TableFactRules.Earlier facts index id child)
        (typed : ExprAt tape child.demand.instruction rel) :
        TableScan.ValueTyped spell arena child.value :=
      ih id.val (by have := old.before; omega) old.stored typed rfl
    rcases verified index fact found with valid | seed | fused
    · obtain ⟨instruction, read, rule⟩ := TableFactRules.accepted valid
      rw [← groundAt.expressions] at read
      cases rule with
      | leaf _ value | meet _ _ _ _ _ _ value | sequence _ _ _ _ _ _ value =>
        rw [value]; trivial
      | disjunction old link value =>
        cases typed with
        | @or _ lpc rpc _ _ record _ _ left right =>
          obtain ⟨rfl, rfl⟩ := source.Instruction.Or.inj (Option.some.inj (read.symm.trans record))
          rw [← value]
          rcases link with onLeft | onRight
          · exact earlier old (address_typed onLeft left)
          · exact earlier old (address_typed onRight right)
        | _ => simp_all
      | @converse pc _ previous old link value =>
        cases typed with
        | @conv _ child _ record _ body =>
          obtain rfl := source.Instruction.Conv.inj (Option.some.inj (read.symm.trans record))
          have physical := earlier old (address_typed link body)
          rw [← value]
          cases prior : previous.value <;>
            simp only [prior, TableScan.reversedValue, TableScan.ValueTyped] at physical ⊢; exact physical
        | _ => simp_all
      | call bodyRead old link value =>
        cases typed with
        | @call _ definition symbol spelling record named spelled =>
          obtain rfl := source.Instruction.Call.inj (Option.some.inj (read.symm.trans record))
          obtain ⟨body, _, stored, typedBody, _⟩ :=
            source_call_body sourceAt (.call record named spelled) record
          obtain rfl := Option.some.inj (bodyRead.symm.trans (bodies ▸ stored))
          rw [← value]
          exact earlier old (address_typed link typedBody)
        | _ => simp_all
    · obtain ⟨_, storage, id, row, arenaAt, value, rowAt, _, compiled⟩ := seed
      obtain ⟨span, decoded, _⟩ := compiled (fun _ => False) (leaf_input groundAt) groundAt.distinct typed
      rw [value]
      exact ⟨storage, row, span, arenaAt, rowAt, decoded⟩
    · obtain ⟨leftId, rightId, first, second, op, storage, id, row, firstBefore, secondBefore,
        firstAt, secondAt, rule, arenaAt, value, rowAt, compiled⟩ := fused
      obtain ⟨lhs, rhs, typedLeft, typedRight, _⟩ := binary_operands groundAt.expressions.symm typed rule
      obtain ⟨span, decoded, _⟩ := compiled (fun _ => False) (leaf_input groundAt)
        (fun _ marked => GroundCertificate.ground_source groundAt marked) groundAt.distinct
        (earlier ⟨firstBefore, firstAt⟩ typedLeft) (earlier ⟨secondBefore, secondAt⟩ typedRight)
      rw [value]
      exact ⟨storage, row, span, arenaAt, rowAt, decoded⟩

private theorem selected_value_typed {raw : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {scope : ground.Scope} {snapshot : table.TableClaim}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (sourceAt : SourceAt raw query tape) (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (bodies : tape.bodies.val = scope.input.bodies.val) (verified : DerivationsAt scope snapshot)
    {demand : table.DemandKey} {expr : RawExpr} {rows : Slice table.Row} {value : table.RowValue}
    (found : selected snapshot demand = some rows) (typed : ExprAt tape demand.instruction expr)
    (present : HasValue rows.val value) :
    TableScan.ValueTyped spell snapshot.arena value := by
  obtain ⟨row, stored, atValue⟩ := present
  obtain ⟨_, facts, checked, proofs⟩ := verified.rows _ _ found
  obtain ⟨fact, placed, atDemand, same⟩ := proofs row stored
  have geometry := fact_value_typed sourceAt groundAt bodies checked placed (atDemand.symm ▸ typed)
  simpa only [same, atValue] using geometry

/-- Every symbolic table value reachable from a typed demand has a checked scoped row. -/
theorem row_span {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {S : Sorts} {demand : table.DemandKey} {expr : RawExpr} {rows : Slice table.Row} {spanId : Usize} {reverse : Bool}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand.instruction expr)
    (verified : DerivationsAt scope snapshot)
    (selectedHere : selected snapshot demand = some rows) (present : HasValue rows.val (.Span spanId reverse)) :
    ∃ storage row span, snapshot.arena = some storage ∧ storage.spans.val[spanId.val]? = some row ∧
      DirectReference.RowSpanAt storage.nodes.deref spell storage.guards.val row span := by
  exact selected_value_typed sourceAt groundAt bodies verified selectedHere typed present

private theorem seed_meaning {scope : ground.Scope} {arena : Option table.TableArena} {fact : table.Fact}
    {tape : source.SourceTape} {expr : RawExpr} {spell : Nat → Sym} {key : Nat → GTerm} {M : Interp}
    (input : DirectReference.LeafInputAt spell tape scope.input) (distinct : Function.Injective spell)
    (typed : ExprAt tape fact.demand.instruction expr)
    (checked : TableScan.CheckedSeed scope arena fact) (rho : Name → PRel) :
    valueRelation spell M key arena fact.value = denoteAt M rho (sourceRel expr) := by
  obtain ⟨_, stored, index, row, arenaAt, value, atRow, read, proof⟩ := checked
  obtain ⟨dense, decoded, meaning⟩ := proof M input distinct typed
  have physical : DirectReference.RowSpanAt stored.nodes.deref spell stored.guards.val
      (ScopedSpans.orientedRow row false) dense := decoded
  simp only [value, valueRelation, arenaAt, atRow, ScopedSpans.rowDenotation_eq physical, meaning]
  obtain ⟨lhs, rhs, guards, spanAt⟩ := read
  rw [input.instructions] at spanAt
  cases typed <;> first | rfl | simp_all

private theorem fact_sound {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {arena : Option table.TableArena} {facts : alloc.vec.Vec table.Fact}
    {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : TableScan.CheckedFacts scope arena facts)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    {index : Usize} {fact : table.Fact} (found : facts.val[index.val]? = some fact)
    {expr : RawExpr} (typed : ExprAt tape fact.demand.instruction expr) :
    valueRelation spell (sourceProgram raw).sorts.interp key arena fact.value ⊆
      (sourceProgram raw).pairs (sourceRel expr) := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact expr with
  | h rank ih =>
    have earlier {id : Usize} {child : table.Fact} {rel : RawExpr}
        (old : TableFactRules.Earlier facts index id child)
        (typed : ExprAt tape child.demand.instruction rel) :
        valueRelation spell (sourceProgram raw).sorts.interp key arena child.value ⊆
          (sourceProgram raw).pairs (sourceRel rel) :=
      ih id.val (by have := old.before; omega) old.stored typed rfl
    rcases verified index fact found with valid | seed | fused
    · obtain ⟨instruction, read, rule⟩ := TableFactRules.accepted valid
      rw [← groundAt.expressions] at read
      cases rule with
      | leaf tested value =>
        rw [value, valueRelation]
        change _ ⊆ denoteAt _ _ (sourceRel expr)
        rw [GroundCertificate.pair_meaning groundAt typed (restricted_pair tested)]
      | @disjunction a b id previous old link value =>
        cases typed with
        | @or _ lpc rpc _ _ record _ _ left right =>
          have ⟨rfl, rfl⟩ := source.Instruction.Or.inj (Option.some.inj (read.symm.trans record))
          rw [← value]
          rcases link with onLeft | onRight
          · intro point member
            exact Or.inl (earlier old (address_typed onLeft left) member)
          · intro point member
            exact Or.inr (earlier old (address_typed onRight right) member)
        | _ => simp_all
      | @converse pc id previous old link value =>
        cases typed with
        | @conv _ child _ record _ body =>
          obtain rfl := source.Instruction.Conv.inj (Option.some.inj (read.symm.trans record))
          have inside := earlier old (address_typed link body)
          rw [← value, reverse_relation]
          intro point member
          exact inside member
        | _ => simp_all
      | @call definition entry id previous bodyRead old link value =>
        cases typed with
        | @call _ index symbol spelling record named spelled =>
          obtain rfl := source.Instruction.Call.inj (Option.some.inj (read.symm.trans record))
          obtain ⟨body, rawBody, stored, typedBody, bodyAt⟩ :=
            source_call_body sourceAt (.call record named spelled) record
          obtain rfl : entry = body := Option.some.inj (bodyRead.symm.trans (bodies ▸ stored))
          rw [← value]
          intro point member
          change point ∈ (sourceProgram raw).meaningAt _ spelling
          rw [ProgramOf.meaningAt_eq, bodyAt]
          exact earlier old (address_typed link typedBody) member
        | _ => simp_all
      | @meet a b lId rId first second pair oldLeft oldRight onLeft onRight leftValue rightValue value =>
        cases typed with
        | @and _ lpc rpc _ _ record _ _ left right =>
          have ⟨rfl, rfl⟩ := source.Instruction.And.inj (Option.some.inj (read.symm.trans record))
          have firstAt := earlier oldLeft (address_typed onLeft left)
          have secondAt := earlier oldRight (address_typed onRight right)
          rw [leftValue, valueRelation] at firstAt
          rw [rightValue, valueRelation] at secondAt
          rw [value, valueRelation]
          intro point member
          exact ⟨firstAt member, secondAt member⟩
        | _ => simp_all
      | @sequence a b lId rId first second l middle r oldLeft oldRight onLeft onRight leftValue rightValue value =>
        cases typed with
        | @seq _ lpc rpc _ _ record _ _ left right =>
          have ⟨rfl, rfl⟩ := source.Instruction.Seq.inj (Option.some.inj (read.symm.trans record))
          have firstAt := earlier oldLeft (onLeft.symm ▸ left)
          have secondAt := earlier oldRight (onRight.symm ▸ right)
          rw [leftValue, valueRelation] at firstAt
          rw [rightValue, valueRelation] at secondAt
          rw [value, valueRelation]
          rintro point member
          obtain rfl := Set.mem_singleton_iff.mp member
          exact ⟨key middle.val, firstAt (Set.mem_singleton _), secondAt (Set.mem_singleton _)⟩
        | _ => simp_all
    · rw [seed_meaning (leaf_input groundAt) groundAt.distinct typed seed]
      exact Set.Subset.rfl
    · obtain ⟨leftId, rightId, first, second, op, storage, id, row, firstBefore, secondBefore,
        firstAt, secondAt, rule, arenaAt, value, rowAt, compiled⟩ := fused
      obtain ⟨lhs, rhs, typedLeft, typedRight, semantic⟩ := binary_operands groundAt.expressions.symm typed rule
      obtain ⟨span, decoded, meaning⟩ := compiled (sourceProgram raw).sorts.interp
        (leaf_input groundAt) (fun _ marked => GroundCertificate.ground_source groundAt marked)
        groundAt.distinct (fact_value_typed sourceAt groundAt bodies verified firstAt typedLeft)
        (fact_value_typed sourceAt groundAt bodies verified secondAt typedRight)
      have physical : DirectReference.RowSpanAt storage.nodes.deref spell storage.guards.val
          (ScopedSpans.orientedRow row false) span := decoded
      have lower := ScopedSpans.applyRelation_mono op (earlier ⟨firstBefore, firstAt⟩ typedLeft)
        (earlier ⟨secondBefore, secondAt⟩ typedRight)
      have valueMeaning : valueRelation spell (sourceProgram raw).sorts.interp key arena fact.value =
          ScopedSpans.applyRelation op
            (valueRelation spell (sourceProgram raw).sorts.interp key arena first.value)
            (valueRelation spell (sourceProgram raw).sorts.interp key arena second.value) := by
        simp only [value, valueRelation, arenaAt, rowAt, ScopedSpans.rowDenotation_eq physical, meaning]
      rw [valueMeaning]
      change _ ⊆ denoteAt _ _ (sourceRel expr)
      rw [semantic]
      exact lower

private theorem show_ground_row {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {arena : Option table.TableArena} {rows : Slice table.Row} {point : GTerm × GTerm} {pair : Pair}
    (present : Has rows.val pair) (meaning : decode key pair = point) :
    point ∈ relationRows spell M key arena rows :=
  ⟨.Ground pair, present, Set.mem_singleton_iff.mpr meaning.symm⟩

private def ConstructorClash (input : machine.Input) (pattern bound : Usize) : Prop :=
  ∃ fn arg, input.terms.val[pattern.val]? = some (2#u8, fn, arg) ∧
    ((∃ code rest, input.terms.val[bound.val]? = some (1#u8, code, rest)) ∨
      ∃ fixed tail a b, input.terms.val[bound.val]? = some (2#u8, fixed, tail) ∧
        input.terms.val[fn.val]? = some (1#u8, a, 0#usize) ∧
        input.terms.val[fixed.val]? = some (1#u8, b, 0#usize) ∧ a ≠ b)

private theorem constructor_clash {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {term bound : Usize} {raw : SourceCertificate.RawTerm}
    (typed : SourceCertificate.TermAt tape.symbols tape.terms term raw)
    (known : SourceIndex.GroundAt scope.input.terms.val spell bound.val (key bound.val))
    (σ : Nat → GTerm) (clash : ConstructorClash scope.input term bound) :
    (SourceCertificate.rawPattern raw).bind σ ≠ key bound.val := by
  generalize valueAt : key bound.val = value at known ⊢
  obtain ⟨patternFn, patternArg, record, reason⟩ := clash
  rw [← groundAt.terms] at record
  cases typed with
  | var stored | sym stored _ => cases Option.some.inj (stored.symm.trans record)
  | app stored beforeFn beforeArg fnAt argAt =>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ((Prod.mk.inj (Option.some.inj (stored.symm.trans record))).2)
    rcases reason with ⟨code, rest, target⟩ | ⟨fixed, tail, a, b, target, first, second, distinct⟩
    · cases known with
      | sym _ => simp [SourceCertificate.rawPattern]
      | app other _ _ _ _ => cases Option.some.inj (other.symm.trans target)
    · rw [← groundAt.terms] at first
      cases fnAt with
      | var stored | app stored _ _ _ _ => cases Option.some.inj (stored.symm.trans first)
      | @sym _ id spelling stored named =>
        have h : id = a := congrArg Prod.fst (Prod.mk.inj (Option.some.inj (stored.symm.trans first))).2
        subst a
        cases known with
        | sym other => cases Option.some.inj (other.symm.trans target)
        | app other _ _ fixedFn fixedArg =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ((Prod.mk.inj (Option.some.inj (other.symm.trans target))).2)
          cases fixedFn with
          | app stored _ _ _ _ => cases Option.some.inj (stored.symm.trans second)
          | @sym _ id' stored =>
            have h : id' = b := congrArg Prod.fst (Prod.mk.inj (Option.some.inj (stored.symm.trans second))).2
            subst b
            simp only [SourceCertificate.rawPattern, Term.bind]
            intro same
            have sameSymbol := Term.sym.inj (Term.app.inj same).1
            exact distinct (UScalar.eq_of_val_eq (groundAt.distinct ((groundAt.spells _ _ named).trans sameSymbol)))

private theorem application_taken {tag : U8} {next : Result Bool}
    (run : (match tag with | 2#uscalar => next | _ => ok false) = .ok true) :
    tag = 2#u8 ∧ next = .ok true := by
  split at run
  · exact ⟨rfl, run⟩
  · simp at run

private theorem bound_constructor_taken {tag : U8} {next : Result Bool}
    (run : (match tag with | 1#uscalar => ok true | 2#uscalar => next | _ => ok false) = .ok true) :
    tag = 1#u8 ∨ tag = 2#u8 ∧ next = .ok true := by
  split at run
  · exact .inl rfl
  · exact .inr ⟨rfl, run⟩
  · simp at run

private theorem constructor_receipt {input : machine.Input} {pattern bound : Usize}
    (ran : table.ground_conflict input bound pattern = .ok true) :
    (input.term_ground.val[pattern.val]? = some true ∧ pattern ≠ bound) ∨
    ConstructorClash input pattern bound := by
  unfold table.ground_conflict at ran
  obtain ⟨isGround, checked, tail⟩ := returnedBind ran
  cases isGround
  · simp only [Bool.false_eq_true, ite_false, read_vec, bind_ok] at tail
    cases patternAt : input.terms.val[pattern.val]? with
    | none => simp [patternAt] at tail
    | some descriptor =>
      obtain ⟨tag, fn, arg⟩ := descriptor
      simp only [patternAt] at tail
      obtain ⟨applied, actual⟩ := application_taken tail
      subst tag
      cases boundAt : input.terms.val[bound.val]? with
      | none => simp [boundAt] at actual
      | some opposite =>
        obtain ⟨tag, fixed, tailId⟩ := opposite
        simp only [boundAt] at actual
        rcases bound_constructor_taken actual with atomic | ⟨applied, compared⟩
        · subst tag
          exact .inr ⟨fn, arg, patternAt, .inl ⟨fixed, tailId, boundAt⟩⟩
        · subst tag
          obtain ⟨lhs, readLeft, unread⟩ := returnedBind compared
          obtain ⟨rhs, readRight, verdict⟩ := returnedBind unread
          cases lhs with
          | none => simp at verdict
          | some a =>
            cases rhs with
            | none => simp at verdict
            | some b =>
              exact .inr ⟨fn, arg, patternAt, .inr ⟨fixed, tailId, a, b, boundAt,
                GroundCertificate.symbol_read readLeft, GroundCertificate.symbol_read readRight,
                by simpa using verdict⟩⟩
  · exact .inl ⟨tested_ground checked, by simpa using tail⟩

private theorem projected_shape_clash {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {term : Usize} {raw : SourceCertificate.RawTerm}
    (typed : SourceCertificate.TermAt tape.symbols tape.terms term raw)
    {storage : table.TableArena} {span : Usize} {row : machine.Row} {right : Bool}
    (stored : storage.spans.val[span.val]? = some row)
    {pat : Pat} (generated : Runtime.Term.TermAt storage.nodes.deref spell row.width.val
      ⟨if right then row.right else row.left, 0#usize⟩ pat)
    (σ τ : Nat → GTerm)
    (clash : table.projected_conflict scope.input storage span right term = .ok true) :
    (SourceCertificate.rawPattern raw).bind σ ≠ pat.bind τ := by
  have selected : (if right then .ok row.right else .ok row.left : Result Usize) =
      .ok (if right then row.right else row.left) := by cases right <;> rfl
  simp only [table.projected_conflict, read_vec, stored, bind_ok, selected] at clash
  cases generated with
  | var root =>
    obtain ⟨_, record, _, _⟩ := root
    simp only [Runtime.Term.deref_list] at record
    rw [record] at clash
    cases field : scope.input.terms.val[term.val]? <;> simp [field] at clash
  | @sym _ actual root =>
    simp only [Runtime.Term.HeadAt, Runtime.Term.deref_list] at root
    rw [root] at clash
    cases typed with
    | var field =>
      rw [groundAt.terms] at field
      simp only [field] at clash
      with_unfolding_all change (.ok false : Result Bool) = .ok true at clash
      simp at clash
    | @sym _ observed label field spelled =>
      rw [groundAt.terms] at field
      simp only [field] at clash
      simp only [SourceCertificate.rawPattern, Term.bind]
      intro equal
      have same := Term.sym.inj equal
      have indices := UScalar.eq_of_val_eq (groundAt.distinct ((groundAt.spells _ _ spelled).trans same))
      subst observed
      with_unfolding_all change ok (actual != actual) = .ok true at clash
      simp at clash
    | app _ _ _ _ _ => simp [SourceCertificate.rawPattern]
  | @app _ first second lhs rhs root firstAt secondAt =>
    obtain ⟨record, _, _, _, _⟩ := root
    simp only [Runtime.Term.deref_list] at record
    rw [record] at clash
    cases typed with
    | var field =>
      rw [groundAt.terms] at field
      simp only [field] at clash
      with_unfolding_all change (.ok false : Result Bool) = .ok true at clash
      simp at clash
    | sym _ _ => simp [SourceCertificate.rawPattern]
    | @app _ f _ _ _ field _ _ function _ =>
      rw [groundAt.terms] at field
      simp only [field] at clash
      with_unfolding_all change (do
        let result ← ground.symbol scope.input f
        match storage.nodes.val[first.term.val]? with
        | none => ok false
        | some node =>
          match result with
          | none => ok false
          | some code => match node with
            | .Var _ => ok false
            | .Sym actual => ok (actual != code)
            | .App _ _ => ok false) = .ok true at clash
      obtain ⟨found, read, verdict⟩ := returnedBind clash
      cases found with
      | none =>
        cases atFn : storage.nodes.val[first.term.val]? <;> simp [atFn] at verdict
      | some other =>
        cases firstAt with
        | var root =>
          obtain ⟨_, atFn, _, _⟩ := root
          simp only [Runtime.Term.deref_list] at atFn
          simp [atFn] at verdict
        | app root _ _ =>
          obtain ⟨atFn, _, _, _, _⟩ := root
          simp only [Runtime.Term.deref_list] at atFn
          simp [atFn] at verdict
        | @sym _ actual root =>
          simp only [Runtime.Term.HeadAt, Runtime.Term.deref_list] at root
          simp only [root] at verdict
          have atSymbol := GroundCertificate.symbol_read read
          rw [← groundAt.terms] at atSymbol
          cases function with
          | var atFn | app atFn _ _ _ _ => cases Option.some.inj (atFn.symm.trans atSymbol)
          | @sym _ observed label atFn spelled =>
            have code : observed = other :=
              congrArg Prod.fst (Prod.mk.inj (Option.some.inj (atFn.symm.trans atSymbol))).2
            subst other
            simp only [SourceCertificate.rawPattern, Term.bind]
            intro equal
            have same := Term.sym.inj (Term.app.inj equal).1
            have indices := UScalar.eq_of_val_eq (groundAt.distinct ((groundAt.spells _ _ spelled).trans same))
            subst observed
            simp at verdict

private theorem projected_impossible {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {term : Usize} {raw : SourceCertificate.RawTerm}
    (typed : SourceCertificate.TermAt tape.symbols tape.terms term raw) (σ : Nat → GTerm)
    {storage : table.TableArena} {span : Usize} {right : Bool}
    (clash : table.projected_conflict scope.input storage span right term = .ok true)
    (satisfies : EndpointAt spell S.interp key (some storage) (.Projected span right)
      ((SourceCertificate.rawPattern raw).bind σ)) : False := by
  obtain ⟨other, member⟩ := satisfies
  cases found : storage.spans.val[span.val]? with
  | none => simp [valueRelation, found] at member
  | some row =>
    simp only [valueRelation, found, ScopedSpans.orientedRow, Bool.false_eq_true, ite_false] at member
    obtain ⟨pat, rowAt, τ, left, rightAt, _⟩ := member
    cases right
    · exact projected_shape_clash groundAt typed (right := false) found rowAt.left σ τ clash left
    · exact projected_shape_clash groundAt typed (right := true) found rowAt.right σ τ clash rightAt

private theorem impossible_endpoint {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {term : Usize} {raw : SourceCertificate.RawTerm}
    (typed : SourceCertificate.TermAt tape.symbols tape.terms term raw) (σ : Nat → GTerm)
    {arena : Option table.TableArena} {bound : Option table.Endpoint}
    (conflict : EndpointConflict scope.input arena bound term)
    (same : ∀ required, bound = some required →
      EndpointAt spell S.interp key arena required ((SourceCertificate.rawPattern raw).bind σ)) : False := by
  obtain ⟨valid, excluded⟩ := conflict
  cases bound with
  | none => simp [table.endpoint_conflict] at excluded
  | some required =>
    cases required with
    | Ground required =>
      have known := (groundAt.keys required.val).mp (tested_ground (by simpa [table.valid_bound] using valid))
      have verdict : table.ground_conflict scope.input required term = .ok true := excluded
      have equal : (SourceCertificate.rawPattern raw).bind σ = key required.val := same (.Ground required) rfl
      rcases constructor_receipt verdict with ⟨flag, unequal⟩ | distinct
      · have fixed := GroundCertificate.ground_pattern groundAt.spells typed
          (groundAt.terms.symm ▸ (groundAt.keys _).mp flag) σ
        exact unequal (UScalar.eq_of_val_eq (groundAt.key_injective (fixed.symm.trans equal)))
      · exact constructor_clash groundAt typed known σ distinct equal
    | Projected span right =>
      cases arena with
      | none => simp [table.endpoint_conflict] at excluded
      | some storage => exact projected_impossible groundAt typed σ excluded (same (.Projected span right) rfl)

private theorem span_conflict {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (shape : SourceCertificate.SpanAt tape span left right window)
    {arena : Option table.TableArena} {demand : table.DemandKey} {point : GTerm × GTerm}
    (matched : Matches spell S.interp key arena demand point)
    (member : point ∈ (sourceSpan span).denAt S.interp)
    (conflict : EndpointConflict scope.input arena demand.left left ∨
      EndpointConflict scope.input arena demand.right right) : False := by
  obtain ⟨σ, lhs, rhs, _⟩ := member
  rcases conflict with left | right
  · exact impossible_endpoint groundAt shape.lhs σ left fun required bound =>
      lhs ▸ matched.1 required bound
  · exact impossible_endpoint groundAt shape.rhs σ right fun required bound =>
      rhs ▸ matched.2 required bound

private def PortPattern (tape : source.SourceTape) (input : machine.Input)
    (spell : Nat → Sym) (arena : Option table.TableArena) : table.PatternPort → Pat → Prop
  | .Source id, pat => PatternAt tape spell (.Source input.terms.deref) id pat
  | .Arena id, pat => ∃ stored, arena = some stored ∧ PatternAt tape spell (.Generated stored.nodes.deref) id pat

private inductive PortHead (tape : source.SourceTape) (input : machine.Input)
    (spell : Nat → Sym) (arena : Option table.TableArena) (port : table.PatternPort) : Node → Pat → Prop where
  | var (slot : Usize) : PortHead tape input spell arena port (.Var slot) (.var slot.val)
  | sym (code : Usize) : PortHead tape input spell arena port (.Sym code) (.sym (spell code.val))
  | app {f a : Usize} {lhs rhs : Pat} {left right : table.PatternPort}
      (function : port.child f = .ok left) (functionAt : PortPattern tape input spell arena left lhs)
      (argument : port.child a = .ok right) (argumentAt : PortPattern tape input spell arena right rhs) :
      PortHead tape input spell arena port (.App f a) (.app lhs rhs)

private theorem port_head_readback {tape : source.SourceTape} {input : machine.Input}
    {spell : Nat → Sym} {arena : Option table.TableArena} {port : table.PatternPort}
    {pattern : span_match.PatternArena} {node : Node} {pat : Pat}
    (head : PatternHeadAt tape spell pattern node pat)
    (child : ∀ id value, PatternAt tape spell pattern id value →
      ∃ next, port.child id = .ok next ∧ PortPattern tape input spell arena next value) :
    PortHead tape input spell arena port node pat := by
  cases head with
  | var slot => exact .var slot
  | sym code => exact .sym code
  | app lhs rhs =>
    obtain ⟨_, left, function⟩ := child _ _ lhs
    obtain ⟨_, right, argument⟩ := child _ _ rhs
    exact .app left function right argument

private theorem port_head {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {port : table.PatternPort} {pat : Pat} (known : GroundCertificate.ScopeAt tape scope spell key S)
    (typed : PortPattern tape scope.input spell arena port pat) :
    ∃ node, port.node scope.input arena = .ok (some node) ∧ PortHead tape scope.input spell arena port node pat := by
  cases port with
  | Source id =>
    obtain ⟨node, seen, head⟩ := SpanEndpoints.pattern_head known typed
    exact ⟨node, seen, port_head_readback head fun n _ term => ⟨.Source n, rfl, term⟩⟩
  | Arena id =>
    obtain ⟨storage, held, typed⟩ := typed
    obtain ⟨node, seen, head⟩ := SpanEndpoints.pattern_head known typed
    exact ⟨node, by simpa only [table.PatternPort.node, held] using seen,
      port_head_readback head fun n _ term => ⟨.Arena n, rfl, storage, held, term⟩⟩

private def PatternEquality (tape : source.SourceTape) (input : machine.Input)
    (spell : Nat → Sym) (arena : Option table.TableArena) (σ τ : Nat → GTerm) (pair : table.PatternPair) : Prop :=
  ∃ (lhs rhs : Pat), PatternAt tape spell (.Source input.terms.deref) pair.source lhs ∧
    PortPattern tape input spell arena pair.bound rhs ∧ lhs.bind σ = rhs.bind τ

private def StepMeaning (holds : table.PatternPair → Prop) : table.PatternStep → Prop
  | .Stop => True
  | .Clash => False
  | .Branch first second => holds first ∧ holds second

private theorem pattern_step {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {σ τ : Nat → GTerm} {pair : table.PatternPair} {step : table.PatternStep}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (same : PatternEquality tape scope.input spell arena σ τ pair)
    (ran : pair.compare scope.input arena = .ok step) :
    StepMeaning (PatternEquality tape scope.input spell arena σ τ) step := by
  obtain ⟨lhs, rhs, leftAt, rightAt, aligned⟩ := same
  obtain ⟨left, read, leftHead⟩ := SpanEndpoints.pattern_head known leftAt
  obtain ⟨right, readRight, rightHead⟩ := port_head known rightAt
  have readLeft : (table.PatternPort.Source pair.source).node scope.input arena = .ok (some left) := read
  simp only [table.PatternPair.compare, readLeft, readRight, bind_ok] at ran
  have stopped (done : (.ok .Stop : Result table.PatternStep) = .ok step) :
      StepMeaning (PatternEquality tape scope.input spell arena σ τ) step := by
    obtain rfl := (Result.ok_injective done).symm
    trivial
  cases leftHead with
  | var _ => exact stopped ran
  | sym a =>
    cases rightHead with
    | var _ => exact stopped ran
    | sym b =>
      have equal : a = b := UScalar.eq_of_val_eq (known.distinct (Term.sym.inj aligned))
      subst b
      exact stopped (by simpa using ran)
    | app _ _ _ _ => cases aligned
  | app fn arg =>
    cases rightHead with
    | var _ => exact stopped ran
    | sym _ => cases aligned
    | app leftChild leftPattern rightChild rightPattern =>
      dsimp only at ran
      split at ran
      · split at ran
        · obtain ⟨_, _, branch⟩ := returnedBind ran
          split at branch
          · split at branch
            · simp only [leftChild, rightChild, bind_ok] at branch
              obtain rfl := (Result.ok_injective branch).symm
              have subterms := Term.app.inj aligned
              exact ⟨⟨_, _, fn, leftPattern, subterms.1⟩, ⟨_, _, arg, rightPattern, subterms.2⟩⟩
            · exact stopped branch
          · exact stopped branch
        · exact stopped ran
      · exact stopped ran

private theorem pattern_path {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {σ τ : Nat → GTerm} {root leaf : table.PatternPair}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (same : PatternEquality tape scope.input spell arena σ τ root)
    (path : TableScan.PatternPath scope.input arena root leaf) :
    PatternEquality tape scope.input spell arena σ τ leaf := by
  induction path with
  | root => exact same
  | function _ read ih => exact (pattern_step known ih read).1
  | argument _ read ih => exact (pattern_step known ih read).2

private theorem projection_pattern {tape : source.SourceTape} {spell : Nat → Sym}
    {M : Interp} {key : Nat → GTerm} {storage : table.TableArena}
    {span : Usize} {right : Bool} {row : machine.Row} {term : GTerm}
    (stored : storage.spans.val[span.val]? = some row)
    (satisfies : EndpointAt spell M key (some storage) (.Projected span right) term) :
    ∃ (pat : Pat) (τ : Nat → GTerm) (guards : List Pat),
      SpanEndpoints.PatternAt tape spell (.Generated storage.nodes.deref)
        (if right then row.right else row.left) pat ∧ pat.bind τ = term ∧
      SpanGuards.WindowAt (.Generated storage.nodes.deref) tape spell storage.guards.deref
        ⟨row.first_guard, row.end_guard⟩ guards ∧ ∀ guard ∈ guards, guard.bind τ ∈ M := by
  obtain ⟨other, member⟩ := satisfies
  simp only [valueRelation, stored, ScopedSpans.orientedRow, Bool.false_eq_true, ite_false] at member
  obtain ⟨pattern, rowAt, τ, left, rightAt, holds⟩ := member
  have window : SpanGuards.WindowAt (.Generated storage.nodes.deref) tape spell storage.guards.deref
       ⟨row.first_guard, row.end_guard⟩ pattern.c := by
    refine ⟨rowAt.guardCount, by simpa only [Runtime.Term.deref_list] using rowAt.guardBound, ?_⟩
    intro index pat expected
    obtain ⟨handle, atHandle, typed⟩ := rowAt.guardAt index pat expected
    exact ⟨handle, by simpa only [Runtime.Term.deref_list] using atHandle, .generated typed⟩
  cases right
  · exact ⟨_, τ, _, .generated rowAt.left, left.symm, window, holds⟩
  · exact ⟨_, τ, _, .generated rowAt.right, rightAt.symm, window, holds⟩

private def ProjectedGuardsAt (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (arena : Option table.TableArena) (demand : table.DemandKey) (right : Bool) (τ : Nat → GTerm) : Prop :=
  ∀ {storage endpoint}, arena = some storage →
    table.EndpointGuards.projected storage demand right = .ok (some endpoint) →
    ∃ guards, SpanGuards.WindowAt (.Generated storage.nodes.deref) tape spell storage.guards.deref
      endpoint.window guards ∧ ∀ guard ∈ guards, guard.bind τ ∈ M

private theorem chosen_endpoint (demand : table.DemandKey) (right : Bool) :
    (if right then ok demand.right else ok demand.left) =
      (ok (if right then demand.right else demand.left) : Result (Option table.Endpoint)) := by
  cases right <;> rfl

private theorem pattern_started {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {demand : table.DemandKey} {left last : Usize} {window : source.Window} {right : Bool}
    {raw : SourceCertificate.RawTerm} {σ : Nat → GTerm} {pair : table.PatternPair}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left last window))
    (typed : SourceCertificate.TermAt tape.symbols tape.terms (if right then last else left) raw)
    (satisfies : ∀ bound, (if right then demand.right else demand.left) = some bound →
      EndpointAt spell S.interp key arena bound ((SourceCertificate.rawPattern raw).bind σ))
    (ran : table.PatternPair.new scope.input arena demand right = .ok (some pair)) :
    ∃ τ : Nat → GTerm, PatternEquality tape scope.input spell arena σ τ pair ∧
      ProjectedGuardsAt tape spell S.interp arena demand right τ := by
  have chosen : (if right then ok (last, demand.right) else ok (left, demand.left) :
      Result (Usize × Option table.Endpoint)) =
        ok (if right then last else left, if right then demand.right else demand.left) := by cases right <;> rfl
  simp only [table.PatternPair.new, read_vec, bind_ok, instruction, chosen] at ran
  cases selected : (if right then demand.right else demand.left) with
  | none => simp [selected] at ran
  | some bound =>
    simp only [selected] at ran
    cases bound with
    | Ground id =>
      obtain ⟨checked, marked, finished⟩ := returnedBind ran
      cases checked with
      | false => simp at finished
      | true =>
        obtain rfl := (Option.some.inj (Result.ok_injective finished)).symm
        obtain ⟨other, fixed, rendered⟩ := GroundCertificate.ground_source known (tested_ground marked)
        refine ⟨σ, ⟨_, _, .source (by simp only [Runtime.Term.deref_list, known.terms]) typed,
          .source (by simp only [Runtime.Term.deref_list, known.terms]) fixed,
          (satisfies (.Ground id) selected).trans (rendered σ).symm⟩, ?_⟩
        intro storage endpoint _ opened
        simp [table.EndpointGuards.projected, chosen_endpoint, bind_ok, selected] at opened
    | Projected span side =>
      cases arena with
      | none => simp at ran
      | some storage =>
        dsimp only at ran
        cases stored : storage.spans.val[span.val]? with
        | none => simp [stored] at ran
        | some row =>
          obtain ⟨pat, τ, guards, read, equal, windowAt, holds⟩ := projection_pattern (tape := tape) stored
            (satisfies (.Projected span side) selected)
          have readEndpoint : table.EndpointGuards.projected storage demand right =
              .ok (some ⟨if side then row.right else row.left, ⟨row.first_guard, row.end_guard⟩⟩) := by
            cases side <;> simp [table.EndpointGuards.projected, chosen_endpoint, selected, read_vec, bind_ok, stored]
          have guarded : ProjectedGuardsAt tape spell S.interp (some storage) demand right τ := by
            intro other endpoint arenaAt opened
            obtain rfl := (Option.some.inj arenaAt).symm
            obtain rfl := Option.some.inj (Result.ok_injective (opened.symm.trans readEndpoint))
            exact ⟨guards, windowAt, holds⟩
          cases side <;> simp [stored] at ran <;> subst pair <;>
            exact ⟨τ, ⟨_, pat, .source (by simp only [Runtime.Term.deref_list, known.terms]) typed,
              ⟨storage, rfl, read⟩, equal.symm⟩, guarded⟩

private theorem refuted_span {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    {demand : table.DemandKey} {point : GTerm × GTerm}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left right window))
    (shape : SpanAt tape span left right window) (matched : Matches spell S.interp key arena demand point)
    (member : point ∈ (sourceSpan span).denAt S.interp)
    (refuted : TableScan.SeedRefutation scope.input arena demand) : False := by
  obtain ⟨chooseRight, root, leaf, started, path, clash⟩ := refuted
  obtain ⟨σ, lhs, rhs, _⟩ := member
  cases chooseRight with
  | false =>
    obtain ⟨_, equal, _⟩ := pattern_started (right := false) known instruction shape.lhs
      (fun bound selected => lhs ▸ matched.1 bound selected) started
    exact pattern_step known (pattern_path known equal path) clash
  | true =>
    obtain ⟨_, equal, _⟩ := pattern_started (right := true) known instruction shape.rhs
      (fun bound selected => rhs ▸ matched.2 bound selected) started
    exact pattern_step known (pattern_path known equal path) clash

private def ColumnHolds (tape : source.SourceTape) (scope : ground.Scope) (S : Sorts)
    (column : Usize) (term : GTerm) : Prop :=
  ∃ (code : Usize) (label : Sym), tape.symbols.val[code.val]? = some label ∧
    ground.sort_column scope.automaton code = .ok (some column) ∧ S.Mem label term

private theorem column_rejects {tape scope spell S stateAt state column term}
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (accepted : ColumnHolds tape scope S column term) (actual : stateAt state term)
    (rejected : ground.column_member scope.automaton column state = .ok (some false)) : False := by
  obtain ⟨_, _, named, selected, member⟩ := accepted
  exact Bool.false_ne_true ((model.column named selected actual rejected).mpr member)

private theorem endpoint_column_read {automaton : ground.Automaton} {pattern : span_match.PatternArena}
    {endpoint : table.EndpointGuards} {handles : Slice Usize} {offset column : Usize}
    (ran : table.EndpointGuards.column endpoint automaton pattern handles offset = .ok (some column)) :
    ∃ (index guard : Usize), endpoint.window.first.val ≤ index.val ∧ index.val < endpoint.window.end.val ∧
      handles.val[index.val]? = some guard ∧
      span_match.sort_requirement automaton pattern guard = .ok (some (endpoint.term, column)) := by
  unfold table.EndpointGuards.column at ran
  obtain ⟨found, requirement, ran⟩ := returnedBind ran
  cases found with
  | none => simp at ran
  | some pair =>
    obtain ⟨term, foundColumn⟩ := pair
    by_cases equal : term = endpoint.term
    · subst term
      have same : foundColumn = column := by simpa using ran
      subst foundColumn
      simp only [table.EndpointGuards.requirement, lift, TableScan.read_slice, bind_ok] at requirement
      cases added : Usize.checked_add endpoint.window.first offset with
      | none => simp [added] at requirement
      | some index =>
        simp only [added] at requirement
        have sum := Usize.checked_add_bv_spec endpoint.window.first offset
        rw [added] at sum
        split at requirement
        · simp at requirement
        · rename_i within
          change ¬ endpoint.window.end.val ≤ index.val at within
          cases stored : handles.val[index.val]? with
          | none => simp [stored] at requirement
          | some guard =>
            simp only [stored] at requirement
            exact ⟨index, guard, by omega, Nat.lt_of_not_ge within, stored, requirement⟩
    · simp [equal] at ran

private theorem endpoint_column_holds {tape scope spell key S stateAt pattern endpoint handles guards pat σ offset column}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (window : SpanGuards.WindowAt pattern tape spell handles endpoint.window guards)
    (typed : PatternAt tape spell pattern endpoint.term pat)
    (satisfies : ∀ guard ∈ guards, guard.bind σ ∈ S.interp)
    (ran : table.EndpointGuards.column endpoint scope.automaton pattern handles offset = .ok (some column)) :
    ColumnHolds tape scope S column (pat.bind σ) := by
  obtain ⟨_, _, afterStart, beforeEnd, stored, recognized⟩ := endpoint_column_read ran
  obtain ⟨_, member, shape⟩ := SpanGuards.window_pattern_at window afterStart beforeEnd stored
  obtain ⟨code, label, other, typedArg, spelling, selected, rfl⟩ :=
    SpanGuards.sort_requirement_at known model shape recognized
  obtain rfl := PatternAt.functional typedArg typed
  exact ⟨code, label, spelling, selected,
    by simpa only [Term.bind, Sorts.sort_mem_interp] using satisfies _ member⟩

private def ProbeHolds (tape : source.SourceTape) (scope : ground.Scope) (S : Sorts)
    (key : Nat → GTerm) (term : GTerm) : table.SortProbe → Prop
  | .Ground column id => ColumnHolds tape scope S column term ∧
      scope.input.term_ground.val[id.val]? = some true ∧ term = key id.val
  | .Projected first second _ limit => ColumnHolds tape scope S first term ∧ ColumnHolds tape scope S second term ∧
      ground.column_size scope.automaton first = .ok (some limit)

private theorem projected_column_for_holds {tape scope spell key S stateAt arena demand right τ port pat offset column}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (projected : ProjectedGuardsAt tape spell S.interp arena demand right τ)
    (typed : PortPattern tape scope.input spell arena port pat)
    (ran : table.SortProbe.projected_column_for scope arena demand right port offset = .ok (some column)) :
    ColumnHolds tape scope S column (pat.bind τ) := by
  unfold table.SortProbe.projected_column_for at ran
  cases port with
  | Source _ => simp at ran
  | Arena id =>
    obtain ⟨storage, rfl, childAt⟩ := typed
    obtain ⟨loc, opened, ran⟩ := returnedBind ran
    cases loc with
    | none => simp at ran
    | some endpoint =>
      obtain ⟨_, windowAt, holds⟩ := projected rfl opened
      exact endpoint_column_holds (endpoint := {endpoint with term := id})
        known model windowAt childAt holds ran

private theorem against_bound_holds {tape scope spell key S stateAt arena demand right τ port pat term first guard probe}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (projected : ProjectedGuardsAt tape spell S.interp arena demand right τ)
    (bound : PortPattern tape scope.input spell arena port pat) (equal : term = pat.bind τ)
    (firstAt : ColumnHolds tape scope S first term)
    (ran : table.SortProbe.against_bound scope arena demand right port first guard = .ok (some probe)) :
    ProbeHolds tape scope S key term probe := by
  unfold table.SortProbe.against_bound at ran
  cases guard with
  | none =>
    cases port with
    | Arena _ => simp at ran
    | Source id =>
      obtain ⟨checked, isGround, ran⟩ := returnedBind ran
      cases checked with
      | false => simp at ran
      | true =>
        obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        have marked := tested_ground isGround
        obtain ⟨raw, fixed, rendered⟩ := GroundCertificate.ground_source known marked
        have fixedAt : PatternAt tape spell (.Source scope.input.terms.deref) id
            (SourceCertificate.rawPattern raw) := .source (by simp only [Runtime.Term.deref_list, known.terms]) fixed
        rw [PatternAt.functional bound fixedAt, rendered τ] at equal
        exact ⟨firstAt, marked, equal⟩
  | some offset =>
    obtain ⟨second, readBound, ran⟩ := returnedBind ran
    cases second with
    | none => simp at ran
    | some second =>
      obtain ⟨size, sized, ran⟩ := returnedBind ran
      cases size with
      | none => simp at ran
      | some limit =>
        obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        exact ⟨firstAt, equal.symm ▸ projected_column_for_holds known model projected bound readBound, sized⟩

private theorem sort_started {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {stateAt : Usize → GTerm → Prop}
    {arena : Option table.TableArena} {demand : table.DemandKey} {left last : Usize} {window : source.Window}
    {right : Bool} {span : SourceCertificate.RawSpan} {σ τ : Nat → GTerm} {probe : table.SortProbe}
    {pair : table.PatternPair}
    {sourceGuard : Usize} {boundGuard : Option Usize}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left last window))
    (shape : SpanAt tape span left last window)
    (guards : ∀ guard ∈ (sourceSpan span).c, guard.bind σ ∈ S.interp)
    (projected : ProjectedGuardsAt tape spell S.interp arena demand right τ)
    (equal : PatternEquality tape scope.input spell arena σ τ pair)
    (ran : table.SortProbe.new scope arena demand right pair sourceGuard boundGuard = .ok (some probe)) :
    ∃ term, ProbeHolds tape scope S key term probe := by
  obtain ⟨lhs, rhs, leftAt, rightAt, aligned⟩ := equal
  let source : table.EndpointGuards := ⟨if right then last else left, window⟩
  have opened : table.EndpointGuards.source scope.input demand right = .ok (some source) := by
    cases right <;> simp [table.EndpointGuards.source, read_vec, bind_ok, instruction, source]
  simp only [table.SortProbe.new, opened, bind_ok] at ran
  obtain ⟨sourceColumn, readSource, ran⟩ := returnedBind ran
  cases sourceColumn with
  | none => simp at ran
  | some first =>
    have firstAt : ColumnHolds tape scope S first (lhs.bind σ) :=
      endpoint_column_holds known model (SpanGuards.source_window_at known shape) leftAt guards readSource
    exact ⟨lhs.bind σ, against_bound_holds known model projected rightAt aligned firstAt ran⟩

private theorem shared_sort_started {tape scope spell key S stateAt arena demand right σ τ₁ τ₂ first second
    firstGuard secondGuard probe}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (firstEq : PatternEquality tape scope.input spell arena σ τ₁ first)
    (secondEq : PatternEquality tape scope.input spell arena σ τ₂ second)
    (firstProjected : ProjectedGuardsAt tape spell S.interp arena demand right τ₁)
    (secondProjected : ProjectedGuardsAt tape spell S.interp arena demand (!right) τ₂)
    (ran : table.SortProbe.shared scope arena demand right first second firstGuard secondGuard = .ok (some probe)) :
    ∃ term, ProbeHolds tape scope S key term probe := by
  by_cases same : first.source = second.source
  · simp [table.SortProbe.shared, same] at ran
    obtain ⟨firstPat, _, firstAt, firstBound, firstAligned⟩ := firstEq
    obtain ⟨secondPat, _, secondAt, secondBound, secondAligned⟩ := secondEq
    have samePattern := PatternAt.functional firstAt (same.symm ▸ secondAt)
    subst secondPat
    obtain ⟨readFirst, checked, ran⟩ := returnedBind ran
    cases readFirst with
    | none => simp at ran
    | some column =>
      have accepted : ColumnHolds tape scope S column (firstPat.bind σ) :=
        firstAligned.symm ▸ projected_column_for_holds known model firstProjected firstBound checked
      exact ⟨firstPat.bind σ, against_bound_holds known model secondProjected secondBound secondAligned accepted ran⟩
  · simp [table.SortProbe.shared, same] at ran

private theorem sort_conflict_false {tape scope spell key S stateAt term probe}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : ProbeHolds tape scope S key term probe)
    (refuted : TableScan.SortConflict scope.automaton probe) : False := by
  cases probe with
  | Ground column id =>
    obtain ⟨accepted, marked, rfl⟩ := typed
    obtain ⟨state, cached, rejected⟩ := refuted
    have ground := (known.keys id.val).mp marked
    rw [← known.terms] at ground
    exact column_rejects model accepted (model.source_ground ground cached) rejected
  | Projected first second _ limit =>
    obtain ⟨firstAt, secondAt, sized⟩ := typed
    obtain ⟨_, _, named, selected, accepted⟩ := firstAt
    obtain ⟨state, _, actual, read⟩ := model.column_total named selected term
    have within := SpanGuards.column_limit sized read
    rcases refuted state within with rejected | rejected
    · exact column_rejects model ⟨_, _, named, selected, accepted⟩ actual rejected
    · exact column_rejects model secondAt actual rejected

private theorem refuted_sort_span {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {arena : Option table.TableArena}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    {demand : table.DemandKey} {point : GTerm × GTerm}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left right window))
    (shape : SpanAt tape span left right window) (matched : Matches spell S.interp key arena demand point)
    (member : point ∈ (sourceSpan span).denAt S.interp)
    (refuted : TableScan.SeedSortRefutation scope arena demand) : False := by
  obtain ⟨_, model⟩ := automaton
  obtain ⟨probe, tracked, conflict⟩ := refuted
  obtain ⟨σ, lhs, rhs, guards⟩ := member
  have along_path {chooseRight root leaf}
      (opened : table.PatternPair.new scope.input arena demand chooseRight = .ok (some root))
      (path : TableScan.PatternPath scope.input arena root leaf) :
      ∃ τ, PatternEquality tape scope.input spell arena σ τ leaf ∧
        ProjectedGuardsAt tape spell S.interp arena demand chooseRight τ := by
    cases chooseRight with
    | false =>
      obtain ⟨τ, equal, projected⟩ := pattern_started (right := false) known instruction shape.lhs
        (fun bound selected => lhs ▸ matched.1 bound selected) opened
      exact ⟨τ, pattern_path known equal path, projected⟩
    | true =>
      obtain ⟨τ, equal, projected⟩ := pattern_started (right := true) known instruction shape.rhs
        (fun bound selected => rhs ▸ matched.2 bound selected) opened
      exact ⟨τ, pattern_path known equal path, projected⟩
  cases tracked with
  | single opened path started =>
    obtain ⟨_, equal, projected⟩ := along_path opened path
    obtain ⟨_, typed⟩ := sort_started known model instruction shape guards projected equal started
    exact sort_conflict_false known model typed conflict
  | shared firstOpened firstPath secondOpened secondPath started =>
    obtain ⟨_, firstEq, firstProjected⟩ := along_path firstOpened firstPath
    obtain ⟨_, secondEq, secondProjected⟩ := along_path secondOpened secondPath
    obtain ⟨_, typed⟩ := shared_sort_started known model firstEq secondEq firstProjected secondProjected started
    exact sort_conflict_false known model typed conflict

private theorem refuted_projected_seed {tape scope spell key M arena demand expr point}
    (inputAt : DirectReference.LeafInputAt spell tape scope.input)
    (typed : ExprAt tape demand.instruction expr)
    (grounded : TableScan.GroundInputs scope tape key)
    (distinct : Function.Injective spell)
    (sorts : TableScan.SortReductionAt scope spell M)
    (disequality : TableScan.DisequalityAt scope spell M)
    (matched : Matches spell M key arena demand point)
    (member : point ∈ denoteAt M (fun _ => ∅) (sourceRel expr))
    (refuted : TableScan.ProjectedSeedRefutation scope arena demand) : False := by
  obtain ⟨leftTyped, leftMate, incoming⟩ :=
    projection_witness (demand := demand) (right := false) (fun _ selected => matched.1 _ selected)
  obtain ⟨rightTyped, rightMate, outgoing⟩ :=
    projection_witness (demand := demand) (right := true) (fun _ selected => matched.2 _ selected)
  let left := TableScan.projectionDenotation spell M key arena (TableScan.projectionAt demand false)
  let right := TableScan.projectionDenotation spell M key arena (TableScan.projectionAt demand true)
  let source := denoteAt M (fun _ => ∅) (sourceRel expr)
  change (match left with
    | none => leftMate = point.1
    | some projected => (leftMate, point.1) ∈ projected) at incoming
  change (match right with
    | none => rightMate = point.2
    | some projected => (point.2, rightMate) ∈ projected) at outgoing
  have leftJoined : (leftMate, point.2) ∈ TableScan.withLeft left source := by
    cases found : left with
    | none =>
      simp only [found] at incoming
      simpa [TableScan.withLeft, incoming] using member
    | some projected =>
      simp only [found] at incoming
      exact ⟨point.1, incoming, member⟩
  have joined : (leftMate, rightMate) ∈ TableScan.projectedRelation left source right := by
    unfold TableScan.projectedRelation
    cases found : right with
    | none =>
      simp only [found] at outgoing
      simpa [TableScan.withRight, outgoing] using leftJoined
    | some projected =>
      simp only [found] at outgoing
      exact ⟨point.2, leftJoined, outgoing⟩
  rw [refuted inputAt typed grounded distinct leftTyped rightTyped sorts disequality] at joined
  exact joined.elim

/-- Each table restricts only points that match its demand. A definition
without a matching stored demand places no restriction on that point. -/
private def upper (raw : RawProgram) (tape : source.SourceTape) (snapshot : table.TableClaim)
    (spell : Nat → Sym) (key : Nat → GTerm) (label : Name) : PRel :=
  {point | ∀ (j : Nat) (body : RawExpr) (demand : table.DemandKey) (rows : Slice table.Row),
    raw.defs.val[j]? = some (label, body) →
    tape.bodies.val[j]? = some demand.instruction → selected snapshot demand = some rows →
    Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point →
    point ∈ relationRows spell (sourceProgram raw).sorts.interp key snapshot.arena rows}

private theorem covers_source {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    {position : Usize} {expr : RawExpr} (typed : ExprAt tape position expr)
    {demand : table.DemandKey} (address : demand.instruction = position)
    {output : Slice table.Row} (selectedHere : selected snapshot demand = some output) :
    {point | point ∈ denoteAt (sourceProgram raw).sorts.interp (upper raw tape snapshot spell key)
      (sourceRel expr) ∧ Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point} ⊆
    relationRows spell (sourceProgram raw).sorts.interp key snapshot.arena output := by
  have sourceInput := leaf_input groundAt
  have groundInputs : TableScan.GroundInputs scope tape key :=
    fun _ marked => GroundCertificate.ground_source groundAt marked
  have sortReduction : TableScan.SortReductionAt scope spell (sourceProgram raw).sorts.interp := by
    obtain ⟨_, model⟩ := automaton
    exact model.sort_reduction groundAt
  induction typed generalizing demand output with
  | zero => simp [sourceRel, denoteAt]
  | span instruction shape =>
    have read := address.symm ▸ (groundAt.expressions ▸ instruction)
    intro point ⟨member, matched⟩
    rcases verified.closure _ _ _ selectedHere read with
      ⟨candidate, tested, covered⟩ | refuted | refuted | refuted | refuted
    · cases candidate with
      | Unsupported =>
        obtain ⟨span, evidence⟩ := covered
        obtain ⟨row, stored, value⟩ := evidence
        obtain ⟨_, facts, checked, rows⟩ := verified.toDerivationsAt.rows _ _ selectedHere
        obtain ⟨fact, placed, atKey, atValue⟩ := rows row stored
        have seed : TableScan.CheckedSeed scope snapshot.arena fact := by
          rcases checked row.fact fact placed with derived | seed | fused
          · obtain ⟨actual, actualAt, rule⟩ := TableFactRules.accepted derived
            have same := Option.some.inj (actualAt.symm.trans (atKey.symm ▸ read))
            subst actual
            cases rule with
            | leaf _ ground => cases (atValue.trans value).symm.trans ground
          · exact seed
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rule, _, _, _, _⟩ := fused
            have tested := atKey.symm ▸ read
            cases rule with
            | meet found _ _ | sequence found _ _ => cases Option.some.inj (found.symm.trans tested)
        have meaning := seed_meaning (key := key) (M := (sourceProgram raw).sorts.interp) (leaf_input groundAt) groundAt.distinct (atKey.symm ▸ address.symm ▸
          ExprAt.span instruction shape) seed (upper raw tape snapshot spell key)
        exact ⟨.Span span false, ⟨row, stored, value⟩, by rwa [← value, ← atValue, meaning]⟩
      | Empty =>
        obtain seed | ⟨_, conflict⟩ := restricted_leaf read tested (by intro h; cases h)
        · have empty := GroundCertificate.empty_meaning groundAt (.span instruction shape)
            (address ▸ seed) (upper raw tape snapshot spell key)
          rw [empty] at member
          exact member.elim
        · exact (span_conflict groundAt shape matched member conflict).elim
      | Pair a b =>
        obtain seed | ⟨impossible, _⟩ := restricted_leaf read tested (by intro h; cases h)
        · have same := GroundCertificate.pair_meaning groundAt (.span instruction shape)
            (address ▸ seed) (upper raw tape snapshot spell key)
          rw [same] at member
          exact show_ground_row covered (Set.mem_singleton_iff.mp member).symm
        · cases impossible
    · exact (refuted_span groundAt read shape matched member refuted).elim
    · exact (refuted_sort_span groundAt automaton read shape matched member refuted).elim
    · have typed := address.symm ▸ ExprAt.span instruction shape
      have empty := refuted sourceInput typed sortReduction groundAt.disequality
      simp only [sourceRel, denoteAt] at empty member
      rw [empty] at member
      exact member.elim
    · have typed := address.symm ▸ ExprAt.span instruction shape
      exact (refuted_projected_seed sourceInput typed groundInputs groundAt.distinct sortReduction
        groundAt.disequality matched member refuted).elim
  | or instruction _ _ _ _ left right =>
    obtain ⟨a, b, aAt, bAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    rcases member with member | member
    · obtain ⟨value, present, meaning⟩ := left rfl aAt ⟨member, matched⟩
      exact ⟨value, covered value (.inl present), meaning⟩
    · obtain ⟨value, present, meaning⟩ := right rfl bAt ⟨member, matched⟩
      exact ⟨value, covered value (.inr present), meaning⟩
  | and instruction _ _ typedLeft typedRight left right =>
    obtain ⟨a, b, aAt, bAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    change point ∈ _ ∩ _ at member
    obtain ⟨first, firstStored, firstAt⟩ := left rfl aAt ⟨member.1, matched⟩
    obtain ⟨second, secondStored, secondAt⟩ := right rfl bAt ⟨member.2, matched⟩
    exact covered first second firstStored secondStored _ sourceInput groundInputs groundAt.disequality sortReduction
      groundAt.distinct groundAt.key_injective
      (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt aAt typedLeft firstStored)
      (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt bAt typedRight secondStored)
      ⟨firstAt, secondAt⟩
  | @seq _ lpc rpc _ _ instruction _ _ typedLeft typedRight left right =>
    obtain ⟨reverse, a, aAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    rintro point ⟨⟨middle, first, second⟩, matched⟩
    cases reverse with
    | false =>
      change selected snapshot ⟨lpc, demand.left, none⟩ = some a at aAt
      obtain ⟨outer, outerStored, outerAt⟩ := left rfl aAt ⟨first, matched.1, by simp⟩
      obtain ⟨b, bAt, joined⟩ := covered outer outerStored
      let next := TableScan.sequenceTarget demand rpc outer false
      change selected snapshot next = some b at bAt
      have nextAt : next.instruction = rpc := by cases outer <;> rfl
      have nextMatches : Matches spell (sourceProgram raw).sorts.interp key snapshot.arena next (middle, point.2) := by
        cases outer with
        | Ground pair =>
          refine ⟨?_, matched.2⟩
          intro expected bound
          have same : table.Endpoint.Ground pair.2 = expected := Option.some.inj bound
          subst expected
          change (point.1, middle) ∈ ({decode key pair} : PRel) at outerAt
          exact congrArg Prod.snd (Set.mem_singleton_iff.mp outerAt)
        | Span id flipped =>
          refine ⟨?_, matched.2⟩
          intro expected bound
          have same : table.Endpoint.Projected id (!flipped) = expected := Option.some.inj bound
          subst expected
          exact projected_endpoint outerAt true
      obtain ⟨inner, innerStored, innerAt⟩ := right nextAt bAt ⟨second, nextMatches⟩
      exact joined inner innerStored _ sourceInput groundInputs groundAt.disequality sortReduction
        groundAt.distinct groundAt.key_injective
        (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt aAt typedLeft outerStored)
        (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt bAt
          (nextAt.symm ▸ typedRight) innerStored)
        ⟨middle, outerAt, innerAt⟩
    | true =>
      change selected snapshot ⟨rpc, none, demand.right⟩ = some a at aAt
      obtain ⟨outer, outerStored, outerAt⟩ := right rfl aAt ⟨second, by simp, matched.2⟩
      obtain ⟨b, bAt, joined⟩ := covered outer outerStored
      let next := TableScan.sequenceTarget demand lpc outer true
      change selected snapshot next = some b at bAt
      have nextAt : next.instruction = lpc := by cases outer <;> rfl
      have nextMatches : Matches spell (sourceProgram raw).sorts.interp key snapshot.arena next (point.1, middle) := by
        cases outer with
        | Ground pair =>
          refine ⟨matched.1, ?_⟩
          intro expected bound
          have same : table.Endpoint.Ground pair.1 = expected := Option.some.inj bound
          subst expected
          change (middle, point.2) ∈ ({decode key pair} : PRel) at outerAt
          exact congrArg Prod.fst (Set.mem_singleton_iff.mp outerAt)
        | Span id flipped =>
          refine ⟨matched.1, ?_⟩
          intro expected bound
          have same : table.Endpoint.Projected id flipped = expected := Option.some.inj bound
          subst expected
          exact projected_endpoint outerAt false
      obtain ⟨inner, innerStored, innerAt⟩ := left nextAt bAt ⟨first, nextMatches⟩
      exact joined inner innerStored _ sourceInput groundInputs groundAt.disequality sortReduction
        groundAt.distinct groundAt.key_injective
        (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt bAt
          (nextAt.symm ▸ typedLeft) innerStored)
        (selected_value_typed sourceAt groundAt bodies verified.toDerivationsAt aAt typedRight outerStored)
        ⟨middle, innerAt, outerAt⟩
  | conv instruction _ _ body =>
    obtain ⟨rows, found, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    obtain ⟨value, present, meaning⟩ := body rfl found ⟨member, matched.2, matched.1⟩
    exact ⟨TableScan.reversedValue value, covered value present,
      by rwa [reverse_relation]⟩
  | @call position definition symbol spelling instruction named spelled =>
    obtain ⟨body, resolved, declared, bodyAt, _⟩ :=
      sourceAt.resolve_call (.call instruction named spelled) instruction
    obtain ⟨entry, rows, entryAt, found, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    have same : entry = resolved := Option.some.inj (entryAt.symm.trans (bodies ▸ bodyAt))
    subst entry
    intro point ⟨member, matched⟩
    have tableMember := member definition.val body ⟨resolved, demand.left, demand.right⟩ rows
      declared bodyAt found matched
    obtain ⟨value, present, meaning⟩ := tableMember
    exact ⟨value, covered value present, meaning⟩

private theorem upper_closed {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val) :
    (sourceProgram raw).stepAt (sourceProgram raw).sorts.interp (upper raw tape snapshot spell key) ≤
      upper raw tape snapshot spell key := by
  intro label point premise j body demand rows definition atAddress found matched
  obtain ⟨_, entry, _, _, stored, typed⟩ := sourceAt.declarations j label body definition
  have address := Option.some.inj (atAddress.symm.trans stored)
  have member : (label, sourceRel body) ∈ (sourceProgram raw).defs :=
    List.mem_map.mpr ⟨(label, body), List.mem_of_getElem? definition, rfl⟩
  have unique : ((sourceProgram raw).defs.map Prod.fst).Nodup := by
    simpa only [sourceProgram, List.map_map, Function.comp_def] using sourceAt.definition_names_distinct
  have readsBody : (sourceProgram raw).body label = sourceRel body := by
    simp [ProgramOf.body, lookup_member unique member]
  change point ∈ denoteAt _ _ ((sourceProgram raw).body label) at premise
  rw [readsBody] at premise
  exact covers_source sourceAt verified groundAt automaton bodies typed address found ⟨premise, matched⟩

/-- A demand restricts the relation of its retained rows. The shared span
can keep open slots while the demand fixes an endpoint. -/
theorem lower_restricted_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {demand : table.DemandKey} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand.instruction expr) (checked : DerivationsAt scope snapshot) :
    (pairs spell (sourceProgram raw).sorts.interp key snapshot demand ∩
      {point | Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point}) ⊆
      {point | point ∈ (sourceProgram raw).pairs (sourceRel expr) ∧
        Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point} := by
  cases found : selected snapshot demand with
  | none => simp [pairs, found]
  | some rows =>
    rw [pairs, found]
    rintro point ⟨⟨value, ⟨row, member, sameValue⟩, meaning⟩, matched⟩
    obtain ⟨_, facts, verified, proofs⟩ := checked.rows _ _ found
    obtain ⟨fact, placed, atDemand, same⟩ := proofs row member
    have sound := fact_sound sourceAt verified groundAt bodies placed (atDemand.symm ▸ typed)
    exact ⟨sound (by rwa [same, sameValue]), matched⟩

/-- A partial table can publish its checked query rows before closure. -/
theorem lower_pairs {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val) (checked : DerivationsAt scope snapshot) :
    unbound_pairs spell (sourceProgram raw).sorts.interp key snapshot tape.root ⊆ (sourceProgram raw).pairs (sourceRel query) :=
  fun point member => (lower_restricted_pairs sourceAt groundAt bodies sourceAt.queryAt checked
    ⟨member, match_unbound tape.root point⟩).1

/-- Indexed closure checks establish an upper valuation for arbitrary cycles.
Every row exposed by a table also has a finite, source-checked derivation. -/
theorem exact_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {demand : table.DemandKey}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand.instruction expr)
    (verified : Accepted scope snapshot) (present : (selected snapshot demand).isSome) :
    (pairs spell (sourceProgram raw).sorts.interp key snapshot demand ∩
      {point | Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point}) =
      {point | point ∈ (sourceProgram raw).pairs (sourceRel expr) ∧
        Matches spell (sourceProgram raw).sorts.interp key snapshot.arena demand point} := by
  refine Set.Subset.antisymm
    (lower_restricted_pairs sourceAt groundAt bodies typed verified.toDerivationsAt) ?_
  cases found : selected snapshot demand with
  | none => simp [found] at present
  | some rows =>
    rw [pairs, found]
    have model := upper_closed sourceAt verified groundAt automaton bodies
    have below : (sourceProgram raw).meaningAt (sourceProgram raw).sorts.interp ≤ upper raw tape snapshot spell key :=
      OrderHom.lfp_le _ model
    intro point ⟨member, matched⟩
    exact ⟨covers_source sourceAt verified groundAt automaton bodies typed rfl found
      ⟨denoteAt_mono _ below _ member, matched⟩, matched⟩

theorem exact_unbound_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {instruction : Usize} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape instruction expr)
    (verified : Accepted scope snapshot) (present : (selected snapshot (TableScan.unbound instruction)).isSome) :
    unbound_pairs spell (sourceProgram raw).sorts.interp key snapshot instruction = (sourceProgram raw).pairs (sourceRel expr) := by
  ext point
  have restricted := Set.ext_iff.mp (exact_pairs sourceAt groundAt automaton bodies typed verified present) point
  simpa only [unbound_pairs, Set.mem_inter_iff, Set.mem_ofPred_eq,
    match_unbound (spell := spell) (M := (sourceProgram raw).sorts.interp) (key := key)
      (arena := snapshot.arena) instruction point,
    and_true] using restricted

end RwLogVerified.TableCertificate
