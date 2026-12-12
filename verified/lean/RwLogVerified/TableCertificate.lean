import RwLogVerified.GroundCertificate

/-! A table certificate gives both a positive derivation for each retained
row and a closed valuation for the demanded graph. -/
namespace RwLogVerified.TableCertificate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open TableScan (Pair Has Accepted selected read_vec read_slice rows_eval equal_eval)
open SourceCertificate (SourceAt ExprAt RawProgram RawExpr SpanAt sourceRel sourceSpan returnedBind)
open DirectReference (sourceProgram source_call_body lookup_member)

def decode (spell : Nat → Sym) (pair : Pair) : GTerm × GTerm :=
  (.sym (spell pair.1.val), .sym (spell pair.2.val))

def decodedRows (spell : Nat → Sym) (rows : Slice table.Row) : PRel :=
  {point | ∃ pair, Has rows.val pair ∧ decode spell pair = point}

def pairs (spell : Nat → Sym) (snapshot : table.TableClaim) (demand : Usize) : PRel :=
  match selected snapshot demand with
  | some rows => decodedRows spell rows
  | none => ∅

private theorem decode_injective {spell : Nat → Sym} (distinct : Function.Injective spell) :
    Function.Injective (decode spell) := by
  intro a b eq
  have fields := Prod.mk.inj eq
  exact Prod.ext (UScalar.eq_of_val_eq (distinct (Term.sym.inj fields.1)))
    (UScalar.eq_of_val_eq (distinct (Term.sym.inj fields.2)))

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

private theorem instruction_at {tape : source.SourceTape} {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) : ∃ instruction, tape.expressions.val[position.val]? = some instruction := by
  cases typed <;> exact ⟨_, by assumption⟩

private theorem fact_sound {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (index : Usize) (fact : table.Fact) (found : snapshot.facts.val[index.val]? = some fact)
    {expr : RawExpr} (typed : ExprAt tape fact.demand expr) :
    decode spell fact.pair ∈ (sourceProgram raw).pairs (sourceRel expr) := by
  generalize size : index.val = rank
  induction rank using Nat.strong_induction_on generalizing index fact expr with
  | h rank ih =>
    have checked := verified.facts index fact found
    have fromEarlier {premise : Usize} {child : table.Fact} {rel : RawExpr}
        (earlier : table.earlier snapshot.facts.deref index premise = .ok (some child))
        (typed : ExprAt tape child.demand rel) :
        decode spell child.pair ∈ (sourceProgram raw).pairs (sourceRel rel) := by
      obtain ⟨before, read⟩ := earlier_read earlier
      rw [Runtime.Term.deref_list] at read
      exact ih premise.val (by omega) premise child read typed rfl
    obtain ⟨instruction, atInstruction⟩ := instruction_at typed
    simp only [table.derived, read_vec, bind_ok, ← groundAt.expressions, atInstruction] at checked
    cases reason : fact.reason with
    | Leaf =>
      rw [reason] at checked
      obtain ⟨candidate, tested, verified⟩ := returnedBind checked
      cases candidate with
      | Unsupported | Empty => simp at verified
      | Pair a b =>
        have same : fact.pair = (a, b) := by simpa [equal_eval] using verified
        have shape := GroundCertificate.pair_meaning groundAt typed tested
          ((sourceProgram raw).meaningAt (sourceProgram raw).sorts.interp)
        change decode spell fact.pair ∈ denoteAt _ _ (sourceRel expr)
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
          simp only [shape] at verified
          by_cases onLeft : old.demand = a
          · have same : old.pair = fact.pair := by simpa [onLeft, equal_eval] using verified
            have inside := fromEarlier tested (onLeft.symm ▸ left)
            exact Or.inl (same ▸ inside)
          · by_cases onRight : old.demand = b
            · have same : old.pair = fact.pair := by simpa [onLeft, onRight, equal_eval] using verified
              have inside := fromEarlier tested (onRight.symm ▸ right)
              exact Or.inr (same ▸ inside)
            · simp [onLeft, onRight] at verified
        | conv record _ body =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp only [shape] at verified
          split at verified
          · rename_i sameBody
            have same : (old.pair.2, old.pair.1) = fact.pair := by
              rcases old with ⟨_, ⟨_, _⟩, _⟩
              simpa [equal_eval] using verified
            have inside := fromEarlier tested (sameBody.symm ▸ body)
            rw [← same]
            simpa [sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt, PRel.inv, decode] using inside
          · simp at verified
        | @call _ definition symbol spelling record named spelled =>
          have shape := Option.some.inj (atInstruction.symm.trans record)
          simp only [shape] at verified
          obtain ⟨body, rawBody, bodyRead, typedBody, bodyAt⟩ :=
            source_call_body sourceAt (.call record named spelled) record
          simp only [← bodies, bodyRead] at verified
          by_cases sameBody : body = old.demand
          · have same : old.pair = fact.pair := by simpa [sameBody, equal_eval] using verified
            have inside := fromEarlier tested (sameBody ▸ typedBody)
            change decode spell fact.pair ∈ (sourceProgram raw).meaningAt _ spelling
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
          | and record _ _ left right =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            simp only [shape] at rightOk
            split at rightOk
            · rename_i firstAt
              split at rightOk
              · rename_i secondAt
                simp only [equal_eval, bind_ok] at rightOk
                split at rightOk
                · rename_i leftPair
                  have rightPair : second.pair = fact.pair := by simpa using rightOk
                  have l := fromEarlier checkedLeft (firstAt.symm ▸ left)
                  have r := fromEarlier checkedRight (secondAt.symm ▸ right)
                  exact ⟨of_decide_eq_true leftPair ▸ l, rightPair ▸ r⟩
                · simp at rightOk
              · simp at rightOk
            · simp at rightOk
          | seq record _ _ left right =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            simp only [shape] at rightOk
            split at rightOk
            · rename_i firstAt
              split at rightOk
              · rename_i secondAt
                have l := fromEarlier checkedLeft (firstAt.symm ▸ left)
                have r := fromEarlier checkedRight (secondAt.symm ▸ right)
                rcases first with ⟨_, ⟨a, middle⟩, _⟩
                rcases second with ⟨_, ⟨same, c⟩, _⟩
                dsimp only at rightOk
                by_cases middleAt : middle = same
                · have outer : (a, c) = fact.pair := by simpa [middleAt, equal_eval] using rightOk
                  rw [← outer]
                  exact ⟨.sym (spell middle.val), l, middleAt.symm ▸ r⟩
                · simp [middleAt] at rightOk
              · simp at rightOk
            · simp at rightOk
          | zero record | span record _ | or record _ _ _ _ | conv record _ _ | call record _ _ =>
            have shape := Option.some.inj (atInstruction.symm.trans record)
            simp [shape] at rightOk

private theorem selected_rows {snapshot : table.TableClaim} {demand : Usize}
    {proceed : Slice table.Row → Result Bool}
    (closed : Std.bind (table.rows snapshot demand) (fun
      | none => .ok false
      | some rows => proceed rows) = .ok true) :
    ∃ rows, selected snapshot demand = some rows ∧ proceed rows = .ok true := by
  rw [rows_eval, bind_ok] at closed
  cases seen : selected snapshot demand with
  | none => simp [seen] at closed
  | some rows => exact ⟨rows, rfl, by simpa [seen] using closed⟩

private theorem copied {spell : Nat → Sym} {output input : Slice table.Row}
    (sorted : TableScan.Sorted output.val) (covered : table.copy_covers output input false = .ok true) :
    decodedRows spell input ⊆ decodedRows spell output := by
  rintro point ⟨pair, found, meaning⟩
  exact ⟨pair, TableScan.copy_accepted sorted covered found, meaning⟩

private theorem reversed {spell : Nat → Sym} {output input : Slice table.Row}
    (sorted : TableScan.Sorted output.val) (covered : table.copy_covers output input true = .ok true) :
    (decodedRows spell input).inv ⊆ decodedRows spell output := by
  rintro point ⟨pair, found, meaning⟩
  exact ⟨pair.swap, TableScan.copy_accepted sorted covered found, by
    simpa [decode, Prod.swap_swap] using congrArg Prod.swap meaning⟩

private theorem intersected {spell : Nat → Sym} {output left right : Slice table.Row}
    (distinct : Function.Injective spell) (outSorted : TableScan.Sorted output.val)
    (rightSorted : TableScan.Sorted right.val) (covered : table.meet_covers output left right = .ok true) :
    decodedRows spell left ∩ decodedRows spell right ⊆ decodedRows spell output := by
  rintro point ⟨⟨a, here, aAt⟩, ⟨b, there, bAt⟩⟩
  obtain rfl : a = b := decode_injective distinct (aAt.trans bAt.symm)
  exact ⟨a, TableScan.meet_accepted outSorted rightSorted covered here there, aAt⟩

private theorem joined {spell : Nat → Sym} {output left right : Slice table.Row}
    (distinct : Function.Injective spell) (outSorted : TableScan.Sorted output.val)
    (rightSorted : TableScan.Sorted right.val) (covered : table.join_covers output left right = .ok true) :
    (decodedRows spell left).comp (decodedRows spell right) ⊆ decodedRows spell output := by
  rintro point ⟨middle, ⟨a, here, aAt⟩, ⟨b, there, bAt⟩⟩
  have middleAt : a.2 = b.1 := UScalar.eq_of_val_eq (distinct (Term.sym.inj
    ((congrArg Prod.snd aAt).trans (congrArg Prod.fst bAt).symm)))
  refine ⟨(a.1, b.2), TableScan.join_accepted outSorted rightSorted covered here there middleAt, ?_⟩
  have firstAt := congrArg (fun p : GTerm × GTerm => p.1) aAt
  have secondAt := congrArg (fun p : GTerm × GTerm => p.2) bAt
  exact Prod.ext firstAt secondAt

/-- The certificate only has to close its demanded component. A label with
no checked body table contributes no restriction to this upper valuation. -/
private def upper (raw : RawProgram) (tape : source.SourceTape) (snapshot : table.TableClaim)
    (spell : Nat → Sym) (label : Name) : PRel :=
  {point | ∀ (j : Nat) (body : RawExpr) (address : Usize) (rows : Slice table.Row),
    raw.defs.val[j]? = some (label, body) →
    tape.bodies.val[j]? = some address → selected snapshot address = some rows →
    point ∈ decodedRows spell rows}

private theorem covers_source {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    {demand : Usize} {expr : RawExpr} (typed : ExprAt tape demand expr)
    {output : Slice table.Row} (selectedHere : selected snapshot demand = some output) :
    denoteAt (sourceProgram raw).sorts.interp (upper raw tape snapshot spell) (sourceRel expr) ⊆
      decodedRows spell output := by
  induction typed generalizing output with
  | zero => simp [sourceRel, denoteAt]
  | span instruction shape =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction] at closed
    obtain ⟨candidate, tested, rest⟩ := returnedBind closed
    cases candidate with
    | Unsupported => simp at rest
    | Empty =>
      rw [GroundCertificate.empty_meaning groundAt (.span instruction shape) tested]
      exact Set.empty_subset _
    | Pair a b =>
      have same := GroundCertificate.pair_meaning groundAt (.span instruction shape) tested
        (upper raw tape snapshot spell)
      have member := (TableScan.contains_at sorted rest).mp rfl
      rw [same]
      exact fun point pointAt => ⟨(a, b), member, (Set.mem_singleton_iff.mp pointAt).symm⟩
  | or instruction _ _ _ _ left right =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction] at closed
    obtain ⟨a, aAt, next⟩ := selected_rows closed
    obtain ⟨b, bAt, done⟩ := selected_rows next
    obtain ⟨accepted, copiedLeft, copiedRight⟩ := returnedBind done
    cases accepted with
    | false => simp at copiedRight
    | true =>
      apply Set.union_subset
      · exact (left aAt).trans (copied sorted copiedLeft)
      · exact (right bAt).trans (copied sorted (by simpa using copiedRight))
  | and instruction _ _ _ _ left right =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction] at closed
    obtain ⟨a, aAt, next⟩ := selected_rows closed
    obtain ⟨b, bAt, done⟩ := selected_rows next
    intro point member
    change point ∈ _ ∩ _ at member
    have both := And.intro (left aAt member.1) (right bAt member.2)
    split at done
    · exact intersected groundAt.distinct sorted (verified.rows _ _ bAt).1 done both
    · exact intersected groundAt.distinct sorted (verified.rows _ _ aAt).1 done ⟨both.2, both.1⟩
  | seq instruction _ _ _ _ left right =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction] at closed
    obtain ⟨a, aAt, next⟩ := selected_rows closed
    obtain ⟨b, bAt, joinedRows⟩ := selected_rows next
    rintro point ⟨middle, earlier, later⟩
    exact joined groundAt.distinct sorted (verified.rows _ _ bAt).1 joinedRows
      ⟨middle, left aAt earlier, right bAt later⟩
  | conv instruction _ _ body =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction] at closed
    obtain ⟨rows, found, copiedRows⟩ := selected_rows closed
    exact fun point member => reversed sorted copiedRows (body found member)
  | @call demand definition symbol spelling instruction named spelled =>
    have sorted := (verified.rows _ _ selectedHere).1
    have closed := verified.closure _ _ selectedHere
    obtain ⟨body, address, declared, bodyAt, _⟩ :=
      sourceAt.resolve_call (.call instruction named spelled) instruction
    simp only [table.closed, read_vec, bind_ok, ← groundAt.expressions, instruction, ← bodies, bodyAt] at closed
    obtain ⟨rows, found, copiedRows⟩ := selected_rows closed
    intro point member
    have tableMember := member definition.val body address rows declared bodyAt found
    exact copied sorted copiedRows tableMember

private theorem upper_closed {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym}
    (sourceAt : SourceAt raw query tape) (verified : Accepted scope snapshot)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val) :
    (sourceProgram raw).stepAt (sourceProgram raw).sorts.interp (upper raw tape snapshot spell) ≤
      upper raw tape snapshot spell := by
  intro label point premise j body address rows definition atAddress found
  obtain ⟨_, entry, _, _, stored, typed⟩ := sourceAt.declarations j label body definition
  have same := Option.some.inj (stored.symm.trans atAddress)
  subst entry
  have member : (label, sourceRel body) ∈ (sourceProgram raw).defs :=
    List.mem_map.mpr ⟨(label, body), List.mem_of_getElem? definition, rfl⟩
  have unique : ((sourceProgram raw).defs.map Prod.fst).Nodup := by
    simpa only [sourceProgram, List.map_map, Function.comp_def] using sourceAt.definition_names_distinct
  have readsBody : (sourceProgram raw).body label = sourceRel body := by
    simp [ProgramOf.body, lookup_member unique member]
  change point ∈ denoteAt _ _ ((sourceProgram raw).body label) at premise
  rw [readsBody] at premise
  exact covers_source sourceAt verified groundAt bodies typed found premise

/-- Indexed closure checks establish an upper valuation for arbitrary cycles.
Every row exposed by a table also has a finite, source-checked derivation. -/
theorem exact_pairs {raw : RawProgram} {query expr : RawExpr} {tape : source.SourceTape}
    {scope : ground.Scope} {snapshot : table.TableClaim} {spell : Nat → Sym} {demand : Usize}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ExprAt tape demand expr)
    (accepted : table.check scope snapshot = .ok true) (present : (selected snapshot demand).isSome) :
    pairs spell snapshot demand = (sourceProgram raw).pairs (sourceRel expr) := by
  have verified := TableScan.accepted accepted
  cases found : selected snapshot demand with
  | none => simp [found] at present
  | some rows =>
    rw [pairs, found]
    apply Set.Subset.antisymm
    · rintro point ⟨pair, ⟨row, member, rfl⟩, rfl⟩
      obtain ⟨fact, placed, atDemand, same⟩ := (verified.rows _ _ found).2 row member
      exact same ▸ fact_sound sourceAt verified groundAt bodies row.fact fact placed
        (atDemand.symm ▸ typed)
    · have model := upper_closed sourceAt verified groundAt bodies
      have below : (sourceProgram raw).meaningAt (sourceProgram raw).sorts.interp ≤ upper raw tape snapshot spell :=
        OrderHom.lfp_le _ model
      exact (denoteAt_mono _ below _).trans
        (covers_source sourceAt verified groundAt bodies typed found)

end RwLogVerified.TableCertificate
