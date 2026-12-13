import RwLogVerified.SortReductionSearch
import RwLogVerified.TableReplay

/-! A source span is replayed in the checked arena before reducing its guards. -/
namespace RwLogVerified.TableSeedGuards

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)

private def RowAt (scope : ground.Scope) (key : table.DemandKey) (replay : table.Replay)
    (row : machine.Row) : Prop :=
  ∀ {tape spell expr M}, DirectReference.LeafInputAt spell tape scope.input →
    SourceCertificate.ExprAt tape key.instruction expr →
    ScopedSpans.RowAt spell M replay.nodes replay.guards row
      (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr))

def At (scope : ground.Scope) (key : table.DemandKey) (demand : Usize) (replay : table.Replay) :
    table.Scan → Prop
  | .ReadSeedGuards current _ work => current = demand ∧
    ScopedSpans.SourceRun scope.input key.instruction work replay.nodes replay.guards
  | .ReduceSeedGuards current row work => current = demand ∧ RowAt scope key replay row ∧
    SortReductionSearch.Invariant scope replay.nodes replay.guards row work
  | _ => False

theorem opened {scope snapshot key demand replay next}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (ran : table.begin_seed_guards scope key demand replay = .ok next) :
    At scope key demand replay next ∨ next = .Rejected := by
  unfold table.begin_seed_guards at ran
  obtain ⟨work, started, done⟩ := returnedBind ran
  cases work with
  | none => exact .inr (Result.ok_injective done).symm
  | some work =>
    obtain rfl := (Result.ok_injective done).symm
    exact .inl ⟨rfl, .start arena.topological started⟩

private theorem arena_step {scope snapshot replay work event after}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (ran : table.Replay.step replay scope.input work = .ok (event, after)) :
    TableReplay.ReplayAt scope snapshot after ∧
      work.step scope.input replay.nodes replay.guards = .ok (event, after.nodes, after.guards) := by
  unfold table.Replay.step at ran
  obtain ⟨⟨observed, nodes, guards⟩, stepped, returned⟩ := returnedBind ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  obtain ⟨nodesKept, guardsKept, topological⟩ := ScopedSpans.arena_service arena.topological stepped
  exact ⟨arena.kept nodesKept topological guardsKept rfl, stepped⟩

theorem step {scope snapshot key demand replay state next written}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (known : At scope key demand replay state)
    (executed : table.check_scan scope snapshot state replay = .ok (next, written)) :
    TableReplay.ReplayAt scope snapshot written ∧
      (At scope key demand written next ∨ next = .Rejected ∨
        ∃ resumed, (demand + 1#usize : Result Usize) = .ok resumed ∧ next = .Closure resumed ∧
          TableScan.SeedGuardRefutation scope key) := by
  cases state <;> try exact False.elim known
  case ReadSeedGuards current firstNode work =>
    obtain ⟨rfl, source⟩ := known
    simp only [table.check_scan, table.read_seed_guards] at executed
    obtain ⟨⟨result, after⟩, ran, returned⟩ := returnedBind executed
    obtain ⟨kept, progressed⟩ := arena_step arena ran
    cases result with
    | Pending work =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨kept, .inl ⟨rfl, .step source progressed⟩⟩
    | Ready row =>
      obtain ⟨reduction, started, done⟩ := returnedBind returned
      cases reduction with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        exact ⟨kept, .inr (.inl rfl)⟩
      | some reduction =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        refine ⟨kept, .inl ⟨rfl, ?_, SortReductionSearch.initial started⟩⟩
        intro tape spell expr M inputAt typed
        exact ScopedSpans.source_ready inputAt typed source M progressed
    | Empty | Unavailable | DiscardReadback =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨kept, .inr (.inl rfl)⟩
  case ReduceSeedGuards current row work =>
    obtain ⟨rfl, interpreted, checked⟩ := known
    simp only [table.check_scan] at executed
    obtain ⟨scan, reduced, returned⟩ := returnedBind executed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
    refine ⟨arena, ?_⟩
    unfold table.reduce_seed_guards at reduced
    obtain ⟨⟨status, after⟩, ran, continued⟩ := returnedBind reduced
    have advanced := SortReductionSearch.step checked ran
    cases status with
    | Pending =>
      obtain rfl := (Result.ok_injective continued).symm
      exact .inl ⟨rfl, interpreted, advanced⟩
    | Refuted =>
      obtain ⟨resumed, moved, done⟩ := returnedBind continued
      obtain rfl := (Result.ok_injective done).symm
      refine .inr (.inr ⟨resumed, moved, rfl, ?_⟩)
      intro tape spell expr M inputAt typed sorts disequality
      exact advanced sorts disequality (interpreted inputAt typed)
    | Possible =>
      exact .inr (.inl (Result.ok_injective continued).symm)

end RwLogVerified.TableSeedGuards
