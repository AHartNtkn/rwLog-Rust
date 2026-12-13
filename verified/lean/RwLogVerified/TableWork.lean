import RwLogVerified.TableReplay
import RwLogVerified.TableFactRules

/-! Interpret the actual native work opened for a symbolic fact. -/
namespace RwLogVerified.TableWork

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (read_vec read_slice)

private def SourceInstruction (scope : ground.Scope) (fact : table.Fact) : Prop :=
  ∃ left right guards, scope.input.instructions.val[fact.demand.instruction.val]? =
    some (.Span left right guards)

/-- A native work item carries the denotation of its source or checked input rows. -/
def Meaning (scope : ground.Scope) (snapshot : table.TableClaim) (index : Usize) (fact : table.Fact)
    (holds : source.SourceTape → (Nat → Sym) → Interp → PRel → Prop) : Prop :=
  (fact.reason = .Leaf ∧ fact.demand.left = none ∧ fact.demand.right = none ∧ SourceInstruction scope fact ∧
    ∀ {tape spell expr} (M : Interp),
      DirectReference.LeafInputAt spell tape scope.input → Function.Injective spell →
      SourceCertificate.ExprAt tape fact.demand.instruction expr →
      holds tape spell M (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr))) ∨
  (∃ firstIndex secondIndex first second operation,
    TableFactRules.Earlier snapshot.facts index firstIndex first ∧
    TableFactRules.Earlier snapshot.facts index secondIndex second ∧
    TableScan.BinaryRule scope fact first second operation ∧
    ∀ {tape spell key} (M : Interp),
      DirectReference.LeafInputAt spell tape scope.input → TableScan.GroundInputs scope tape key →
      Function.Injective spell → TableScan.ValueTyped spell snapshot.arena first.value →
      TableScan.ValueTyped spell snapshot.arena second.value →
      holds tape spell M (ScopedSpans.applyRelation operation
        (TableScan.valueRelation spell M key snapshot.arena first.value)
        (TableScan.valueRelation spell M key snapshot.arena second.value)))

theorem Meaning.map {scope snapshot index fact previous following} (meaning : Meaning scope snapshot index fact previous)
    (lift : ∀ tape spell M rel, DirectReference.LeafInputAt spell tape scope.input →
      Function.Injective spell → previous tape spell M rel → following tape spell M rel) :
    Meaning scope snapshot index fact following := by
  rcases meaning with ⟨reason, left, right, instruction, source⟩ | ⟨l, r, first, second, op, leftAt, rightAt, rule, combined⟩
  · exact .inl ⟨reason, left, right, instruction, fun M input distinct typed =>
      lift _ _ M _ input distinct (source M input distinct typed)⟩
  · exact .inr ⟨l, r, first, second, op, leftAt, rightAt, rule, fun M input grounds distinct lhs rhs =>
      lift _ _ M _ input distinct (combined M input grounds distinct lhs rhs)⟩

def Pending (scope : ground.Scope) (snapshot : table.TableClaim) (index : Usize) (fact : table.Fact)
    (replay : table.Replay) (work : family_spans.SpanWork) : Prop :=
  Meaning scope snapshot index fact
    (fun tape spell M rel => ScopedSpans.WorkAt tape scope.input spell M replay.nodes replay.guards work rel)

def Returned (scope : ground.Scope) (snapshot : table.TableClaim) (index : Usize) (fact : table.Fact)
    (replay : table.Replay) (row : machine.Row) : Prop :=
  Meaning scope snapshot index fact
    (fun _ spell M rel => ScopedSpans.RowAt spell M replay.nodes replay.guards row rel)

private theorem pair_opened {scope snapshot index fact replay l r first second op work}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (leftAt : TableFactRules.Earlier snapshot.facts index l first)
    (rightAt : TableFactRules.Earlier snapshot.facts index r second)
    (rule : TableScan.BinaryRule scope fact first second op)
    (ran : (do
      let a ← table.Replay.operand replay scope.input first.value
      let b ← table.Replay.operand replay scope.input second.value
      match a with
      | none => ok none
      | some a => match b with
        | none => ok none
        | some b => family_spans.SpanWork.operands op a b replay.guards.len) = .ok (some work)) :
    Pending scope snapshot index fact replay work := by
  obtain ⟨a?, readLeft, onward⟩ := returnedBind ran
  obtain ⟨b?, readRight, handed⟩ := returnedBind onward
  cases a? with
  | none => simp at handed
  | some a =>
    cases b? with
    | none => simp at handed
    | some b =>
      refine .inr ⟨l, r, first, second, op, leftAt, rightAt, rule, ?_⟩
      intro tape spell key M inputAt ground _ lhs rhs
      exact ScopedSpans.operands_begin inputAt atReplay.topological
        (TableReplay.operand_at atReplay ground lhs readLeft)
        (TableReplay.operand_at atReplay ground rhs readRight) handed

theorem opened {scope snapshot index fact replay work}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (ran : table.fact_work scope snapshot.facts.deref index fact replay = .ok (some work)) :
    Pending scope snapshot index fact replay work := by
  unfold table.fact_work at ran
  cases left : fact.demand.left with
  | some _ => simp [left, core.option.Option.is_some] at ran
  | none =>
    cases right : fact.demand.right with
    | some _ => simp [left, right, core.option.Option.is_some] at ran
    | none =>
      simp only [left, right, core.option.Option.is_some] at ran
      cases reason : fact.reason with
      | Leaf =>
        simp only [reason] at ran
        have sourceRun : ScopedSpans.SourceRun scope.input fact.demand.instruction work
            replay.nodes replay.guards := .start atReplay.topological ran
        obtain ⟨reader, rfl⟩ := ScopedSpans.source_opened ran
        refine .inl ⟨reason, left, right, sourceRun.instruction, ?_⟩
        intro tape spell expr M inputAt distinct typed
        exact ScopedSpans.reading_start atReplay.topological (ScopedSpans.source_plan inputAt typed ran)
      | One _ => simp [reason] at ran
      | Both l r =>
        simp only [reason] at ran
        obtain ⟨first?, readFirst, onward⟩ := returnedBind ran
        cases first? with
        | none => simp at onward
        | some first =>
          obtain ⟨second?, readSecond, onward⟩ := returnedBind onward
          cases second? with
          | none => simp at onward
          | some second =>
            have leftAt := TableFactRules.earlier_of_read readFirst
            have rightAt := TableFactRules.earlier_of_read readSecond
            simp only [read_vec, bind_ok] at onward
            cases read : scope.input.instructions.val[fact.demand.instruction.val]? with
            | none => simp [read] at onward
            | some instruction =>
              simp only [read] at onward
              cases instruction with
              | And a b =>
                simp only [table.DemandKey.at, bind_ok, TableLookup.key_equal_eval, decide_eq_true_eq] at onward
                split at onward
                · rename_i lhs
                  split at onward
                  · rename_i rhs
                    exact pair_opened atReplay leftAt rightAt
                      (.meet read (congrArg table.DemandKey.instruction lhs)
                        (congrArg table.DemandKey.instruction rhs)) onward
                  · simp at onward
                · simp at onward
              | Seq a b =>
                dsimp only at onward
                split at onward
                · rename_i lhs
                  split at onward
                  · rename_i rhs
                    exact pair_opened atReplay leftAt rightAt (.sequence read lhs rhs) onward
                  · simp at onward
                · simp at onward
              | Zero | Span _ _ _ | Or _ _ | Conv _ | Call _ => simp at onward

def Advanced (scope : ground.Scope) (snapshot : table.TableClaim) (index : Usize) (fact : table.Fact)
    (replay : table.Replay) (event : family_spans.SpanWorkStep) : Prop :=
  Meaning scope snapshot index fact
    (fun tape spell M rel => ScopedSpans.ServiceMeaning tape scope.input spell M replay.nodes replay.guards rel event)

theorem advance {scope snapshot index fact replay work event written}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (pending : Pending scope snapshot index fact replay work)
    (executed : table.Replay.step replay scope.input work = .ok (event, written)) :
    TableReplay.ReplayAt scope snapshot written ∧ Advanced scope snapshot index fact written event := by
  unfold table.Replay.step at executed
  obtain ⟨⟨observed, nodes, guards⟩, ran, returned⟩ := returnedBind executed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  obtain ⟨nodesKept, guardsKept, topo⟩ := ScopedSpans.arena_service arena.topological ran
  refine ⟨arena.kept nodesKept topo guardsKept rfl, pending.map ?_⟩
  intro tape spell M rel inputAt distinct model
  exact (ScopedSpans.work_service inputAt distinct arena.topological model ran).2.2.2

theorem completed {scope snapshot index fact replay normalized offered advertised handle}
    (held : snapshot.arena = some advertised) (stored : advertised.spans.val[handle.val]? = some offered)
    (symbolic : fact.value = .Span handle false)
    (ran : Returned scope snapshot index fact replay normalized)
    (transfer : ∀ {spell span},
      DirectReference.RowSpanAt replay.nodes.deref spell replay.guards.val normalized span →
      DirectReference.RowSpanAt advertised.nodes.deref spell advertised.guards.val offered span) :
    TableScan.CheckedSeed scope snapshot.arena fact ∨
      TableScan.CheckedFusion scope snapshot.arena snapshot.facts index fact := by
  rcases ran with ⟨reason, left, right, instruction, source⟩ |
      ⟨l, r, first, second, op, leftAt, rightAt, rule, combined⟩
  · refine .inl ⟨reason, left, right, advertised, handle, offered, held, symbolic, stored, instruction, ?_⟩
    intro tape spell expr M inputAt distinct typed
    obtain ⟨span, physical, exactSpan⟩ := source M inputAt distinct typed
    exact ⟨span, transfer physical, exactSpan⟩
  · refine .inr ⟨l, r, first, second, op, advertised, handle, offered, leftAt.before, rightAt.before,
      leftAt.stored, rightAt.stored, rule, held, symbolic, stored, ?_⟩
    intro tape spell key M inputAt grounds distinct a b
    obtain ⟨span, physical, exactSpan⟩ := combined M inputAt grounds distinct a b
    exact ⟨span, transfer physical, exactSpan⟩

end RwLogVerified.TableWork
