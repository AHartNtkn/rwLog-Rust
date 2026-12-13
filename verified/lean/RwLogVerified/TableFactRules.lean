import RwLogVerified.TableScan

/-! Every accepted table fact identifies its source instruction and the earlier facts it used. -/
namespace RwLogVerified.TableFactRules

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open TableLookup (key_equal_eval)
open TableScan (Pair equal_eval read_slice read_vec value_equal_eval)

structure Earlier (facts : alloc.vec.Vec table.Fact) (index premise : Usize)
    (fact : table.Fact) : Prop where
  before : premise.val < index.val
  stored : facts.val[premise.val]? = some fact

private theorem earlier_of_read {facts : alloc.vec.Vec table.Fact} {index premise : Usize}
    {fact : table.Fact} (checked : table.earlier facts.deref index premise = .ok (some fact)) :
    Earlier facts index premise fact := by
  simp only [table.earlier, read_vec, bind_ok] at checked
  split at checked
  · simp at checked
  · rename_i earlier
    have before : premise.val < index.val := by scalar_tac
    cases read : facts.val[premise.val]? with
    | none => simp [read] at checked
    | some found =>
      simp only [read, Result.ok.injEq, Option.some.injEq] at checked
      exact ⟨before, checked ▸ read⟩

inductive Rule (scope : ground.Scope) (facts : alloc.vec.Vec table.Fact) (index : Usize)
    (fact : table.Fact) : source.Instruction → Prop where
  | leaf {instruction : source.Instruction} {a b : Usize}
      (tested : table.restricted_seed scope fact.demand = .ok (.Pair a b))
      (value : fact.value = .Ground (a, b)) : Rule scope facts index fact instruction
  | disjunction {a b premise : Usize} {previous : table.Fact}
      (earlier : Earlier facts index premise previous)
      (key : previous.demand = ⟨a, fact.demand.left, fact.demand.right⟩ ∨
        previous.demand = ⟨b, fact.demand.left, fact.demand.right⟩)
      (value : previous.value = fact.value) : Rule scope facts index fact (.Or a b)
  | converse {body premise : Usize} {previous : table.Fact} {a b : Usize}
      (earlier : Earlier facts index premise previous)
      (key : previous.demand = ⟨body, fact.demand.right, fact.demand.left⟩)
      (priorValue : previous.value = .Ground (a, b)) (value : fact.value = .Ground (b, a)) :
      Rule scope facts index fact (.Conv body)
  | call {definition body premise : Usize} {previous : table.Fact}
      (bodyRead : scope.input.bodies.val[definition.val]? = some body)
      (earlier : Earlier facts index premise previous)
      (key : previous.demand = ⟨body, fact.demand.left, fact.demand.right⟩)
      (value : previous.value = fact.value) : Rule scope facts index fact (.Call definition)
  | meet {a b leftId rightId : Usize} {left right : table.Fact} {pair : Pair}
      (earlierLeft : Earlier facts index leftId left) (earlierRight : Earlier facts index rightId right)
      (keyLeft : left.demand = ⟨a, fact.demand.left, fact.demand.right⟩)
      (keyRight : right.demand = ⟨b, fact.demand.left, fact.demand.right⟩)
      (leftValue : left.value = .Ground pair) (rightValue : right.value = .Ground pair)
      (value : fact.value = .Ground pair) : Rule scope facts index fact (.And a b)
  | sequence {a b leftId rightId : Usize} {left right : table.Fact} {first middle last : Usize}
      (earlierLeft : Earlier facts index leftId left) (earlierRight : Earlier facts index rightId right)
      (leftInstruction : left.demand.instruction = a) (rightInstruction : right.demand.instruction = b)
      (leftValue : left.value = .Ground (first, middle)) (rightValue : right.value = .Ground (middle, last))
      (value : fact.value = .Ground (first, last)) : Rule scope facts index fact (.Seq a b)

/-- Read the local derivation rule checked by the extracted table function. -/
theorem accepted {scope : ground.Scope} {facts : alloc.vec.Vec table.Fact} {index : Usize}
    {fact : table.Fact} (checked : table.derived scope facts.deref index fact = .ok true) :
    ∃ instruction, scope.input.instructions.val[fact.demand.instruction.val]? = some instruction ∧
      Rule scope facts index fact instruction := by
  unfold table.derived at checked
  obtain ⟨matching, _, decision⟩ := returnedBind checked
  cases matching
  · simp at decision
  simp only [read_vec, bind_ok] at decision
  cases read : scope.input.instructions.val[fact.demand.instruction.val]? with
  | none => simp [read] at decision
  | some instruction =>
    rw [read] at decision
    refine ⟨instruction, rfl, ?_⟩
    cases reason : fact.reason with
    | Leaf =>
      rw [reason] at decision
      obtain ⟨seed, tested, result⟩ := returnedBind decision
      cases seed with
      | Unsupported | Empty => simp at result
      | Pair a b =>
        exact .leaf tested (by simpa [value_equal_eval] using result)
    | One premise =>
      rw [reason] at decision
      obtain ⟨found, tested, result⟩ := returnedBind decision
      cases found with
      | none => simp at result
      | some previous =>
        have earlier := earlier_of_read tested
        cases instruction with
        | Zero | Span _ _ _ | And _ _ | Seq _ _ => simp at result
        | Or a b =>
          simp only [table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at result
          split at result
          · rename_i key
            exact .disjunction earlier (.inl key) (by simpa [value_equal_eval] using result)
          · split at result
            · rename_i key
              exact .disjunction earlier (.inr key) (by simpa [value_equal_eval] using result)
            · simp at result
        | Conv body =>
          cases priorValue : previous.value with
          | Span _ => simp [priorValue] at result
          | Ground pair =>
            obtain ⟨a, b⟩ := pair
            simp only [priorValue, table.DemandKey.converse_at, bind_ok, key_equal_eval,
              decide_eq_true_eq] at result
            split at result
            · rename_i key
              have value : table.RowValue.Ground (b, a) = fact.value := by
                simpa [value_equal_eval] using result
              exact .converse earlier key priorValue value.symm
            · simp at result
        | Call definition =>
          cases bodyRead : scope.input.bodies.val[definition.val]? with
          | none => simp [bodyRead] at result
          | some body =>
            simp only [bodyRead, table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq] at result
            split at result
            · rename_i key
              exact .call bodyRead earlier key (by simpa [value_equal_eval] using result)
            · simp at result
    | Both leftId rightId =>
      rw [reason] at decision
      obtain ⟨leftFact, testedLeft, next⟩ := returnedBind decision
      cases leftFact with
      | none => simp at next
      | some left =>
        obtain ⟨rightFact, testedRight, result⟩ := returnedBind next
        cases rightFact with
        | none => simp at result
        | some right =>
          have earlierLeft := earlier_of_read testedLeft
          have earlierRight := earlier_of_read testedRight
          cases leftValue : left.value <;> cases rightValue : right.value <;>
            cases value : fact.value <;>
            simp only [leftValue, rightValue, value, table.RowValue.ground, bind_ok] at result <;>
            try exact (Bool.false_ne_true (Result.ok_injective result)).elim
          rename_i first second pair
          cases instruction with
          | Zero | Span _ _ _ | Or _ _ | Conv _ | Call _ => simp at result
          | And a b =>
            simp only [table.DemandKey.at, bind_ok, key_equal_eval, decide_eq_true_eq, equal_eval]
              at result
            split at result
            · rename_i keyLeft
              split at result
              · rename_i keyRight
                split at result
                · rename_i sameLeft
                  have sameRight : second = pair := by simpa using result
                  exact .meet earlierLeft earlierRight keyLeft keyRight
                    (by simpa [sameLeft] using leftValue) (by simpa [sameRight] using rightValue) value
                · simp at result
              · simp at result
            · simp at result
          | Seq a b =>
            obtain ⟨first, middle⟩ := first
            obtain ⟨next, last⟩ := second
            change (if left.demand.instruction = a then
              if right.demand.instruction = b then
                if middle = next then table.equal (first, last) pair else ok false
              else ok false else ok false) = ok true at result
            by_cases leftInstruction : left.demand.instruction = a
            · by_cases rightInstruction : right.demand.instruction = b
              · by_cases sameMiddle : middle = next
                · have samePair : (first, last) = pair := by
                    simpa [leftInstruction, rightInstruction, sameMiddle, equal_eval] using result
                  exact .sequence earlierLeft earlierRight leftInstruction rightInstruction
                    leftValue (by simpa [sameMiddle] using rightValue) (by simpa [samePair] using value)
                · simp [leftInstruction, rightInstruction, sameMiddle] at result
              · simp [leftInstruction, rightInstruction] at result
            · simp [leftInstruction] at result

theorem of_derived {scope : ground.Scope} {facts : alloc.vec.Vec table.Fact} {index : Usize}
    {fact : table.Fact} {instruction : source.Instruction}
    (read : scope.input.instructions.val[fact.demand.instruction.val]? = some instruction)
    (checked : table.derived scope facts.deref index fact = .ok true) :
    Rule scope facts index fact instruction := by
  obtain ⟨found, observed, rule⟩ := accepted checked
  exact Option.some.inj (observed.symm.trans read) ▸ rule

end RwLogVerified.TableFactRules
