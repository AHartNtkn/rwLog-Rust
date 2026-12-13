import RwLogVerified.GroundCertificate

/-! A table certificate gives both a positive derivation for each retained
row and a closed valuation for the demanded graph. -/
namespace RwLogVerified.TableCertificate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open TableScan (Pair Has DerivationsAt Accepted selected read_vec read_slice equal_eval)
open TableLookup (key_equal_eval)
open SourceCertificate (SourceAt ExprAt RawProgram RawExpr SpanAt sourceRel sourceSpan returnedBind)
open DirectReference (sourceProgram source_call_body lookup_member)

def decode (key : Nat → GTerm) (pair : Pair) : GTerm × GTerm :=
  (key pair.1.val, key pair.2.val)

def decodedRows (key : Nat → GTerm) (rows : Slice table.Row) : PRel :=
  {point | ∃ pair, Has rows.val pair ∧ decode key pair = point}

/-- Membership in a demand's endpoint restrictions. The instruction
identifies the relation but does not restrict the two terms. -/
def Matches (key : Nat → GTerm) (demand : table.DemandKey) (point : GTerm × GTerm) : Prop :=
  (∀ left, demand.left = some left → point.1 = key left.val) ∧
  (∀ right, demand.right = some right → point.2 = key right.val)

def pairs (key : Nat → GTerm) (snapshot : table.TableClaim) (demand : table.DemandKey) : PRel :=
  match selected snapshot demand with
  | some rows => decodedRows key rows
  | none => ∅

def unbound_pairs (key : Nat → GTerm) (snapshot : table.TableClaim) (instruction : Usize) : PRel :=
  pairs key snapshot (TableScan.unbound instruction)

private theorem decode_injective {key : Nat → GTerm} (distinct : Function.Injective key) :
    Function.Injective (decode key) := by
  intro a b eq
  have fields := Prod.mk.inj eq
  exact Prod.ext (UScalar.eq_of_val_eq (distinct fields.1))
    (UScalar.eq_of_val_eq (distinct fields.2))

private theorem match_unbound (key : Nat → GTerm) (instruction : Usize) (point : GTerm × GTerm) :
    Matches key ⟨instruction, none, none⟩ point := by
  simp [Matches]

private theorem earlier_read {facts : Slice table.Fact} {index premise : Usize} {fact : table.Fact}
    (accepted : table.earlier facts index premise = .ok (some fact)) :
    premise.val < index.val ∧ facts.val[premise.val]? = some fact := by
  simp only [table.earlier, read_slice, bind_ok] at accepted
  split at accepted
  · simp at accepted
  · rename_i prior
    have before : premise.val < index.val := by scalar_tac
    cases actual : facts.val[premise.val]? with
    | none => simp [actual] at accepted
    | some row =>
      have same : row = fact := by simpa [actual] using accepted
      exact ⟨before, congrArg some same⟩

private def EndpointConflict (input : machine.Input) (bound : Option Usize) (term : Usize) : Prop :=
  input.term_ground.val[term.val]? = some true ∧ ∃ required, bound = some required ∧ required ≠ term

private theorem tested_ground {input : machine.Input} {term : Usize}
    (run : table.is_ground input term = .ok true) : input.term_ground.val[term.val]? = some true := by
  cases atTerm : input.term_ground.val[term.val]? with
  | none => simp [table.is_ground, read_vec, atTerm, bind_ok] at run
  | some answer => cases answer <;> simp_all [table.is_ground, read_vec, bind_ok]

private theorem tested_conflict {input : machine.Input} {bound : Option Usize} {term : Usize}
    (ground : table.is_ground input term = .ok true)
    (different : table.matches_endpoint bound term = .ok false) : EndpointConflict input bound term := by
  refine ⟨tested_ground ground, ?_⟩
  cases bound with
  | none => simp [table.matches_endpoint] at different
  | some required => exact ⟨required, rfl, by simpa [table.matches_endpoint] using different⟩

private theorem restricted_leaf {scope : ground.Scope} {demand : table.DemandKey}
    {left right : Usize} {window : source.Window} {outcome : ground.Seed}
    (instruction : scope.input.instructions.val[demand.instruction.val]? = some (.Span left right window))
    (run : table.restricted_seed scope demand = .ok outcome) (supported : outcome ≠ .Unsupported) :
    ground.seed scope demand.instruction = .ok outcome ∨ outcome = .Empty ∧
      (EndpointConflict scope.input demand.left left ∨ EndpointConflict scope.input demand.right right) := by
  have finishRight (remaining : (do
      let available ← table.is_ground scope.input right
      if available then
        let matched ← table.matches_endpoint demand.right right
        if matched then ground.seed scope demand.instruction else ok ground.Seed.Empty
      else ground.seed scope demand.instruction) = .ok outcome) :
      ground.seed scope demand.instruction = .ok outcome ∨ outcome = .Empty ∧
        EndpointConflict scope.input demand.right right := by
    obtain ⟨available, tested, tail⟩ := returnedBind remaining
    cases available with
    | false => exact .inl tail
    | true =>
      simp only at tail
      obtain ⟨matched, testedMatch, tail⟩ := returnedBind tail
      cases matched with
      | true => exact .inl tail
      | false => exact .inr ⟨(Result.ok_injective tail).symm, tested_conflict tested testedMatch⟩
  simp only [table.restricted_seed, read_vec, bind_ok, instruction] at run
  obtain ⟨validLeft, _, tail⟩ := returnedBind run
  cases validLeft
  · exact (supported (Result.ok_injective tail).symm).elim
  simp only at tail
  obtain ⟨validRight, _, tail⟩ := returnedBind tail
  cases validRight
  · exact (supported (Result.ok_injective tail).symm).elim
  simp only at tail
  obtain ⟨available, tested, tail⟩ := returnedBind tail
  have liftRight (result : ground.seed scope demand.instruction = .ok outcome ∨ outcome = .Empty ∧
      EndpointConflict scope.input demand.right right) :
      ground.seed scope demand.instruction = .ok outcome ∨ outcome = .Empty ∧
        (EndpointConflict scope.input demand.left left ∨ EndpointConflict scope.input demand.right right) :=
    result.imp_right (fun ⟨empty, conflict⟩ => ⟨empty, .inr conflict⟩)
  cases available
  · exact liftRight (finishRight tail)
  simp only at tail
  obtain ⟨matched, testedMatch, tail⟩ := returnedBind tail
  cases matched
  · exact .inr ⟨(Result.ok_injective tail).symm, .inl (tested_conflict tested testedMatch)⟩
  · exact liftRight (finishRight tail)

private theorem restricted_pair {scope : ground.Scope} {demand : table.DemandKey} {a b : Usize}
    (proved : table.restricted_seed scope demand = .ok (.Pair a b)) :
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

private theorem matching_point (key : Nat → GTerm) {demand : table.DemandKey} {pair : Pair}
    (checked : table.DemandKey.accepts demand pair = .ok true) : Matches key demand (decode key pair) := by
  obtain ⟨instruction, left, right⟩ := demand
  rcases pair with ⟨a, b⟩
  cases left <;> cases right <;>
    simp_all [table.DemandKey.accepts, table.matches_endpoint, bind_ok, Matches, decode, eq_comm]
  split at checked <;> simp_all

private def GroundPair (input : machine.Input) (pair : Pair) : Prop :=
  input.term_ground.val[pair.1.val]? = some true ∧
    input.term_ground.val[pair.2.val]? = some true

private theorem fact_ground {scope : ground.Scope} {facts : alloc.vec.Vec table.Fact}
    (verified : TableScan.CheckedFacts scope facts) (index : Usize) (fact : table.Fact)
    (found : facts.val[index.val]? = some fact) :
    GroundPair scope.input fact.pair := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact with
  | h rank ih =>
    have fromEarlier {premise : Usize} {child : table.Fact}
        (earlier : table.earlier facts.deref index premise = .ok (some child)) :
        GroundPair scope.input child.pair := by
      obtain ⟨before, read⟩ := earlier_read earlier
      rw [Runtime.Term.deref_list] at read
      exact ih premise.val (by omega) premise child read rfl
    have checked := verified index fact found
    unfold table.derived at checked
    obtain ⟨matched, _, checked⟩ := returnedBind checked
    cases matched
    · simp at checked
    simp only [read_vec, bind_ok] at checked
    cases source : scope.input.instructions.val[fact.demand.instruction.val]? with
    | none => simp [source] at checked
    | some instruction =>
      simp only [source] at checked
      cases reason : fact.reason with
      | Leaf =>
        rw [reason] at checked
        obtain ⟨candidate, tested, same⟩ := returnedBind checked
        cases candidate with
        | Unsupported | Empty => simp at same
        | Pair a b =>
          have pair : fact.pair = (a, b) := by simpa [equal_eval] using same
          rw [pair]
          exact GroundCertificate.pair_flags (restricted_pair tested)
      | One previous =>
        rw [reason] at checked
        obtain ⟨candidate, tested, same⟩ := returnedBind checked
        cases candidate with
        | none => simp at same
        | some old =>
          have ground := fromEarlier tested
          cases instruction with
          | Or left right =>
            simp only [table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at same
            by_cases onLeft : old.demand = ⟨left, fact.demand.left, fact.demand.right⟩
            · have pair : old.pair = fact.pair := by simpa [onLeft, equal_eval] using same
              exact pair ▸ ground
            · by_cases onRight : old.demand = ⟨right, fact.demand.left, fact.demand.right⟩
              · have pair : old.pair = fact.pair := by simpa [onLeft, onRight, equal_eval] using same
                exact pair ▸ ground
              · simp [onLeft, onRight] at same
          | Conv body =>
            simp only [table.DemandKey.converse_at, bind_ok, key_equal_eval, decide_eq_true_eq] at same
            obtain ⟨demand, ⟨left, right⟩, _⟩ := old
            by_cases onBody : demand = ⟨body, fact.demand.right, fact.demand.left⟩
            · have pair : (right, left) = fact.pair := by simpa [onBody, equal_eval] using same
              rw [← pair]
              exact ⟨ground.2, ground.1⟩
            · simp [onBody] at same
          | Call definition =>
            simp only [bind_ok, table.DemandKey.at, key_equal_eval, decide_eq_true_eq] at same
            cases body : scope.input.bodies.val[definition.val]? with
            | none => simp [body] at same
            | some entry =>
              by_cases onBody : old.demand = ⟨entry, fact.demand.left, fact.demand.right⟩
              · have pair : old.pair = fact.pair := by simpa [body, onBody, equal_eval] using same
                exact pair ▸ ground
              · simp [body, onBody] at same
          | Zero | Span _ _ _ | And _ _ | Seq _ _ => simp at same
      | Both left right =>
        rw [reason] at checked
        obtain ⟨leftCandidate, checkedLeft, leftOk⟩ := returnedBind checked
        cases leftCandidate with
        | none => simp at leftOk
        | some first =>
          obtain ⟨rightCandidate, checkedRight, rightOk⟩ := returnedBind leftOk
          cases rightCandidate with
          | none => simp at rightOk
          | some second =>
            have leftGround := fromEarlier checkedLeft
            have rightGround := fromEarlier checkedRight
            cases instruction with
            | And _ _ =>
              simp only [table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at rightOk
              split at rightOk
              · split at rightOk
                · simp only [equal_eval, bind_ok] at rightOk
                  split at rightOk
                  · have pair : second.pair = fact.pair := by simpa using rightOk
                    exact pair ▸ rightGround
                  · simp at rightOk
                · simp at rightOk
              · simp at rightOk
            | Seq leftPc rightPc =>
              rcases first with ⟨firstKey, ⟨a, middle⟩, _⟩
              rcases second with ⟨secondKey, ⟨other, c⟩, _⟩
              change (if firstKey.instruction = leftPc then
                if secondKey.instruction = rightPc then
                  if middle = other then table.equal (a, c) fact.pair else ok false
                else ok false
              else ok false) = ok true at rightOk
              split at rightOk
              · split at rightOk
                · by_cases middleAt : middle = other
                  · have pair : (a, c) = fact.pair := by simpa [middleAt, equal_eval] using rightOk
                    rw [← pair]
                    exact ⟨leftGround.1, rightGround.2⟩
                  · simp [middleAt] at rightOk
                · simp at rightOk
              · simp at rightOk
            | Zero | Span _ _ _ | Or _ _ | Conv _ | Call _ => simp at rightOk

/-- Every retained row with checked derivations came from ground source
endpoints. -/
theorem row_ground {scope : ground.Scope} {snapshot : table.TableClaim} {demand : table.DemandKey}
    {rows : Slice table.Row} {pair : Pair} (verified : DerivationsAt scope snapshot)
    (selectedHere : selected snapshot demand = some rows) (present : Has rows.val pair) :
    scope.input.term_ground.val[pair.1.val]? = some true ∧
      scope.input.term_ground.val[pair.2.val]? = some true := by
  obtain ⟨row, stored, rfl⟩ := present
  obtain ⟨_, facts, checked, proofs⟩ := verified.rows _ _ selectedHere
  obtain ⟨fact, placed, _, same⟩ := proofs row stored
  exact same ▸ fact_ground checked row.fact fact placed

private theorem instruction_at {tape : source.SourceTape} {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) : ∃ instruction, tape.expressions.val[position.val]? = some instruction := by
  cases typed <;> exact ⟨_, by assumption⟩

private theorem fact_sound {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {facts : alloc.vec.Vec table.Fact} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : TableScan.CheckedFacts scope facts)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (index : Usize) (fact : table.Fact) (found : facts.val[index.val]? = some fact)
    {expr : RawExpr} (typed : ExprAt tape fact.demand.instruction expr) :
    decode key fact.pair ∈ (sourceProgram raw).pairs (sourceRel expr) := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact expr with
  | h rank ih =>
    have checked := verified index fact found
    have fromEarlier {premise : Usize} {child : table.Fact} {rel : RawExpr}
        (earlier : table.earlier facts.deref index premise = .ok (some child))
        (typed : ExprAt tape child.demand.instruction rel) :
        decode key child.pair ∈ (sourceProgram raw).pairs (sourceRel rel) := by
      obtain ⟨before, read⟩ := earlier_read earlier
      rw [Runtime.Term.deref_list] at read
      exact ih premise.val (by omega) premise child read typed rfl
    obtain ⟨instruction, atInstruction⟩ := instruction_at typed
    unfold table.derived at checked
    obtain ⟨matched, _, checked⟩ := returnedBind checked
    cases matched
    · simp at checked
    simp only [read_vec, bind_ok, ← groundAt.expressions, atInstruction] at checked
    cases reason : fact.reason with
    | Leaf =>
      rw [reason] at checked
      obtain ⟨candidate, tested, verified⟩ := returnedBind checked
      cases candidate with
      | Unsupported | Empty => simp at verified
      | Pair a b =>
        have same : fact.pair = (a, b) := by simpa [equal_eval] using verified
        have shape := GroundCertificate.pair_meaning groundAt typed (restricted_pair tested)
          ((sourceProgram raw).meaningAt (sourceProgram raw).sorts.interp)
        change decode key fact.pair ∈ denoteAt _ _ (sourceRel expr)
        simp [shape, same, decode]
    | One previous =>
      rw [reason] at checked
      obtain ⟨candidate, tested, verified⟩ := returnedBind checked
      cases candidate with
      | none => simp at verified
      | some old =>
        cases typed with
        | @or _ a b _ _ record _ _ left right =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp only [shape, table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at verified
          by_cases onLeft : old.demand = ⟨a, fact.demand.left, fact.demand.right⟩
          · have same : old.pair = fact.pair := by simpa [onLeft, equal_eval] using verified
            have atLeft : old.demand.instruction = a := congrArg table.DemandKey.instruction onLeft
            have inside := fromEarlier tested (atLeft.symm ▸ left)
            exact Or.inl (same ▸ inside)
          · by_cases onRight : old.demand = ⟨b, fact.demand.left, fact.demand.right⟩
            · have same : old.pair = fact.pair := by simpa [onLeft, onRight, equal_eval] using verified
              have atRight : old.demand.instruction = b := congrArg table.DemandKey.instruction onRight
              have inside := fromEarlier tested (atRight.symm ▸ right)
              exact Or.inr (same ▸ inside)
            · simp [onLeft, onRight] at verified
        | @conv _ child _ record _ body =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp only [shape, table.DemandKey.converse_at, bind_ok, key_equal_eval, decide_eq_true_eq] at verified
          split at verified
          · rename_i sameBody
            have same : (old.pair.2, old.pair.1) = fact.pair := by
              rcases old with ⟨_, ⟨_, _⟩, _⟩
              simpa [equal_eval] using verified
            have atBody : old.demand.instruction = child := congrArg table.DemandKey.instruction sameBody
            have inside := fromEarlier tested (atBody.symm ▸ body)
            rw [← same]
            simpa [sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt, PRel.inv, decode] using inside
          · simp at verified
        | @call _ definition symbol spelling record named spelled =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp only [shape] at verified
          obtain ⟨body, rawBody, bodyRead, typedBody, bodyAt⟩ :=
            source_call_body sourceAt (.call record named spelled) record
          simp only [bind_ok, ← bodies, bodyRead, table.DemandKey.at, key_equal_eval,
            decide_eq_true_eq] at verified
          by_cases sameBody : old.demand = ⟨body, fact.demand.left, fact.demand.right⟩
          · have same : old.pair = fact.pair := by simpa [sameBody, equal_eval] using verified
            have atBody : old.demand.instruction = body := congrArg table.DemandKey.instruction sameBody
            have inside := fromEarlier tested (atBody.symm ▸ typedBody)
            change decode key fact.pair ∈ (sourceProgram raw).meaningAt _ spelling
            rw [ProgramOf.meaningAt_eq, bodyAt, ← same]
            exact inside
          · simp [sameBody] at verified
        | zero record | span record _ | and record _ _ _ _ | seq record _ _ _ _ =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp [shape] at verified
    | Both leftId rightId =>
      rw [reason] at checked
      obtain ⟨leftCandidate, checkedLeft, leftOk⟩ := returnedBind checked
      cases leftCandidate with
      | none => simp at leftOk
      | some first =>
        obtain ⟨rightCandidate, checkedRight, rightOk⟩ := returnedBind leftOk
        cases rightCandidate with
        | none => simp at rightOk
        | some second =>
          cases typed with
          | @and _ a b _ _ record _ _ left right =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            simp only [shape, table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at rightOk
            split at rightOk
            · rename_i firstAt
              split at rightOk
              · rename_i secondAt
                simp only [equal_eval, bind_ok] at rightOk
                split at rightOk
                · rename_i leftPair
                  have rightPair : second.pair = fact.pair := by simpa using rightOk
                  have atLeft : first.demand.instruction = a := congrArg table.DemandKey.instruction firstAt
                  have atRight : second.demand.instruction = b := congrArg table.DemandKey.instruction secondAt
                  have l := fromEarlier checkedLeft (atLeft.symm ▸ left)
                  have r := fromEarlier checkedRight (atRight.symm ▸ right)
                  exact ⟨of_decide_eq_true leftPair ▸ l, rightPair ▸ r⟩
                · simp at rightOk
              · simp at rightOk
            · simp at rightOk
          | @seq _ _ _ _ _ record _ _ left right =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            rcases first with ⟨_, ⟨a, middle⟩, _⟩
            rcases second with ⟨_, ⟨same, c⟩, _⟩
            simp only [shape] at rightOk
            split at rightOk
            · rename_i atLeft
              split at rightOk
              · rename_i atRight
                have l := fromEarlier checkedLeft (atLeft.symm ▸ left)
                have r := fromEarlier checkedRight (atRight.symm ▸ right)
                by_cases middleAt : middle = same
                · have outer : (a, c) = fact.pair := by simpa [middleAt, equal_eval] using rightOk
                  rw [← outer]
                  exact ⟨key middle.val, l, middleAt.symm ▸ r⟩
                · simp [middleAt] at rightOk
              · simp at rightOk
            · simp at rightOk
          | zero record | span record _ | or record _ _ _ _ | conv record _ _ | call record _ _ =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            simp [shape] at rightOk

private theorem copied {key : Nat → GTerm} {output input : Slice table.Row}
    (covered : ∀ pair, Has input.val pair → Has output.val pair) :
    decodedRows key input ⊆ decodedRows key output := by
  rintro point ⟨pair, found, meaning⟩
  exact ⟨pair, covered pair found, meaning⟩

private theorem reversed {key : Nat → GTerm} {output input : Slice table.Row}
    (covered : ∀ pair, Has input.val pair → Has output.val (pair.2, pair.1)) :
    (decodedRows key input).inv ⊆ decodedRows key output := by
  rintro point ⟨pair, found, meaning⟩
  exact ⟨pair.swap, covered pair found, by
    simpa [decode, Prod.swap_swap] using congrArg Prod.swap meaning⟩

private theorem intersected {key : Nat → GTerm} {output left right : Slice table.Row}
    (distinct : Function.Injective key)
    (covered : ∀ pair, Has left.val pair → Has right.val pair → Has output.val pair) :
    decodedRows key left ∩ decodedRows key right ⊆ decodedRows key output := by
  rintro point ⟨⟨a, here, aAt⟩, ⟨b, there, bAt⟩⟩
  obtain rfl : a = b := decode_injective distinct (aAt.trans bAt.symm)
  exact ⟨a, covered a here there, aAt⟩

private theorem span_conflict {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (shape : SourceCertificate.SpanAt tape span left right window)
    {demand : table.DemandKey} {point : GTerm × GTerm}
    (matched : Matches key demand point) (member : point ∈ (sourceSpan span).denAt S.interp)
    (conflict :
      (scope.input.term_ground.val[left.val]? = some true ∧
        ∃ required, demand.left = some required ∧ required ≠ left) ∨
      (scope.input.term_ground.val[right.val]? = some true ∧
        ∃ required, demand.right = some required ∧ required ≠ right)) : False := by
  obtain ⟨σ, lhs, rhs, _⟩ := member
  rcases conflict with ⟨flag, required, bound, different⟩ | ⟨flag, required, bound, different⟩
  · have fixed := GroundCertificate.ground_pattern groundAt.spells shape.lhs
      (groundAt.terms.symm ▸ (groundAt.keys _).mp flag) σ
    exact different (UScalar.eq_of_val_eq (groundAt.key_injective
      ((matched.1 required bound).symm.trans (lhs.trans fixed))))
  · have fixed := GroundCertificate.ground_pattern groundAt.spells shape.rhs
      (groundAt.terms.symm ▸ (groundAt.keys _).mp flag) σ
    exact different (UScalar.eq_of_val_eq (groundAt.key_injective
      ((matched.2 required bound).symm.trans (rhs.trans fixed))))

/-- Each table restricts only points that match its demand. A definition
without a matching stored demand places no restriction on that point. -/
private def upper (raw : RawProgram) (tape : source.SourceTape) (snapshot : table.TableClaim)
    (key : Nat → GTerm) (label : Name) : PRel :=
  {point | ∀ (j : Nat) (body : RawExpr) (demand : table.DemandKey) (rows : Slice table.Row),
    raw.defs.val[j]? = some (label, body) →
    tape.bodies.val[j]? = some demand.instruction → selected snapshot demand = some rows →
    Matches key demand point → point ∈ decodedRows key rows}

private theorem covers_source {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    {position : Usize} {expr : RawExpr} (typed : ExprAt tape position expr)
    {demand : table.DemandKey} (address : demand.instruction = position)
    {output : Slice table.Row} (selectedHere : selected snapshot demand = some output) :
    {point | point ∈ denoteAt (sourceProgram raw).sorts.interp (upper raw tape snapshot key)
      (sourceRel expr) ∧ Matches key demand point} ⊆ decodedRows key output := by
  induction typed generalizing demand output with
  | zero => simp [sourceRel, denoteAt]
  | span instruction shape =>
    have read := address.symm ▸ (groundAt.expressions ▸ instruction)
    obtain ⟨candidate, tested, covered⟩ := verified.closure _ _ _ selectedHere read
    intro point ⟨member, matched⟩
    cases candidate with
    | Unsupported => exact covered.elim
    | Empty =>
      obtain seed | ⟨_, conflict⟩ := restricted_leaf read tested (by intro h; cases h)
      · have empty := GroundCertificate.empty_meaning groundAt (.span instruction shape)
          (address ▸ seed) (upper raw tape snapshot key)
        rw [empty] at member
        exact member.elim
      · exact (span_conflict groundAt shape matched member conflict).elim
    | Pair a b =>
      obtain seed | ⟨impossible, _⟩ := restricted_leaf read tested (by intro h; cases h)
      · have same := GroundCertificate.pair_meaning groundAt (.span instruction shape)
          (address ▸ seed) (upper raw tape snapshot key)
        rw [same] at member
        exact ⟨(a, b), covered, (Set.mem_singleton_iff.mp member).symm⟩
      · cases impossible
  | or instruction _ _ _ _ left right =>
    obtain ⟨a, b, aAt, bAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    rcases member with member | member
    · exact copied (fun pair held => covered pair (.inl held)) (left rfl aAt ⟨member, matched⟩)
    · exact copied (fun pair held => covered pair (.inr held)) (right rfl bAt ⟨member, matched⟩)
  | and instruction _ _ _ _ left right =>
    obtain ⟨a, b, aAt, bAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    change point ∈ _ ∩ _ at member
    exact intersected groundAt.key_injective covered
      ⟨left rfl aAt ⟨member.1, matched⟩, right rfl bAt ⟨member.2, matched⟩⟩
  | seq instruction _ _ _ _ left right =>
    obtain ⟨reverse, a, aAt, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    rintro point ⟨⟨middle, first, second⟩, matched⟩
    cases reverse with
    | false =>
      simp [TableScan.sequenceStart] at aAt
      obtain ⟨p, found, pAt⟩ := left rfl aAt ⟨first, matched.1, by simp⟩
      obtain ⟨b, bAt, joined⟩ := covered p found
      simp [TableScan.sequenceFollow] at bAt
      have matchedMiddle (expected : Usize) (bound : some p.2 = some expected) :
          middle = key expected.val := by
        obtain rfl : p.2 = expected := Option.some.inj bound
        exact (congrArg Prod.snd pAt).symm
      obtain ⟨q, retained, qAt⟩ := right rfl bAt ⟨second, matchedMiddle, matched.2⟩
      have firstAt := congrArg Prod.fst pAt
      have secondAt := congrArg Prod.snd qAt
      exact ⟨(p.1, q.2), joined q retained, Prod.ext firstAt secondAt⟩
    | true =>
      simp [TableScan.sequenceStart] at aAt
      obtain ⟨p, found, pAt⟩ := right rfl aAt ⟨second, by simp, matched.2⟩
      obtain ⟨b, bAt, joined⟩ := covered p found
      simp [TableScan.sequenceFollow] at bAt
      have matchedMiddle (expected : Usize) (bound : some p.1 = some expected) :
          middle = key expected.val := by
        obtain rfl : p.1 = expected := Option.some.inj bound
        exact (congrArg Prod.fst pAt).symm
      obtain ⟨q, retained, qAt⟩ := left rfl bAt ⟨first, matched.1, matchedMiddle⟩
      have firstAt := congrArg Prod.fst qAt
      have secondAt := congrArg Prod.snd pAt
      exact ⟨(q.1, p.2), joined q retained, Prod.ext firstAt secondAt⟩
  | conv instruction _ _ body =>
    obtain ⟨rows, found, covered⟩ :=
      verified.closure _ _ _ selectedHere (address.symm ▸ (groundAt.expressions ▸ instruction))
    intro point ⟨member, matched⟩
    exact reversed covered (body rfl found ⟨member, matched.2, matched.1⟩)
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
    exact copied covered tableMember

private theorem upper_closed {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val) :
    (sourceProgram raw).stepAt (sourceProgram raw).sorts.interp (upper raw tape snapshot key) ≤
      upper raw tape snapshot key := by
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
  exact covers_source sourceAt verified groundAt bodies typed address found ⟨premise, matched⟩

/-- Every retained row has a finite source derivation and matches its demand,
even when the certificate only contains part of the table. -/
theorem lower_restricted_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {demand : table.DemandKey} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand.instruction expr) (checked : DerivationsAt scope snapshot) :
    pairs key snapshot demand ⊆ {point | point ∈ (sourceProgram raw).pairs (sourceRel expr) ∧
      Matches key demand point} := by
  cases found : selected snapshot demand with
  | none => simp [pairs, found]
  | some rows =>
    rw [pairs, found]
    rintro point ⟨pair, ⟨row, member, rfl⟩, rfl⟩
    obtain ⟨_, facts, verified, proofs⟩ := checked.rows _ _ found
    obtain ⟨fact, placed, atDemand, same⟩ := proofs row member
    exact ⟨same ▸ fact_sound sourceAt verified groundAt bodies row.fact fact placed
      (atDemand.symm ▸ typed), matching_point key (checked.matching _ _ found row member)⟩

/-- A partial table can publish its checked query rows before closure. -/
theorem lower_pairs {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val) (checked : DerivationsAt scope snapshot) :
    unbound_pairs key snapshot tape.root ⊆ (sourceProgram raw).pairs (sourceRel query) :=
  fun _ member => (lower_restricted_pairs sourceAt groundAt bodies sourceAt.queryAt checked member).1

/-- Indexed closure checks establish an upper valuation for arbitrary cycles.
Every row exposed by a table also has a finite, source-checked derivation. -/
theorem exact_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {demand : table.DemandKey}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand.instruction expr)
    (verified : Accepted scope snapshot) (present : (selected snapshot demand).isSome) :
    pairs key snapshot demand = {point | point ∈ (sourceProgram raw).pairs (sourceRel expr) ∧
      Matches key demand point} := by
  refine Set.Subset.antisymm
    (lower_restricted_pairs sourceAt groundAt bodies typed verified.toDerivationsAt) ?_
  cases found : selected snapshot demand with
  | none => simp [found] at present
  | some rows =>
    rw [pairs, found]
    have model := upper_closed sourceAt verified groundAt bodies
    have below : (sourceProgram raw).meaningAt (sourceProgram raw).sorts.interp ≤ upper raw tape snapshot key :=
      OrderHom.lfp_le _ model
    intro point ⟨member, matched⟩
    exact covers_source sourceAt verified groundAt bodies typed rfl found
      ⟨denoteAt_mono _ below _ member, matched⟩

theorem exact_unbound_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {key : Nat → GTerm}
    {instruction : Usize} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell key (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape instruction expr)
    (verified : Accepted scope snapshot) (present : (selected snapshot (TableScan.unbound instruction)).isSome) :
    unbound_pairs key snapshot instruction = (sourceProgram raw).pairs (sourceRel expr) := by
  rw [unbound_pairs, exact_pairs sourceAt groundAt bodies typed verified present]
  ext point
  exact and_iff_left (match_unbound key instruction point)

end RwLogVerified.TableCertificate
