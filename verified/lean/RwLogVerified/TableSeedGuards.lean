import RwLogVerified.TableProjectedSeed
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

private def ProjectedAt (scope : ground.Scope) (snapshot : table.TableClaim) (key : table.DemandKey)
    (replay : table.Replay) (work : table.ProjectedSeedWork) : Prop :=
  ∀ {tape spell expr M decode}, DirectReference.LeafInputAt spell tape scope.input →
    SourceCertificate.ExprAt tape key.instruction expr → TableScan.GroundInputs scope tape decode →
    Function.Injective spell → TableScan.ProjectionTyped spell snapshot.arena (TableScan.projectionAt key false) →
    TableScan.ProjectionTyped spell snapshot.arena (TableScan.projectionAt key true) →
    TableProjectedSeed.At scope tape spell M replay.nodes replay.guards work
      (TableScan.projectedRelation
        (TableScan.projectionDenotation spell M decode snapshot.arena (TableScan.projectionAt key false))
        (denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr))
        (TableScan.projectionDenotation spell M decode snapshot.arena (TableScan.projectionAt key true)))

def At (scope : ground.Scope) (snapshot : table.TableClaim) (key : table.DemandKey)
    (demand : Usize) (replay : table.Replay) :
    table.Scan → Prop
  | .ReadSeedGuards current _ work => current = demand ∧
    ScopedSpans.SourceRun scope.input key.instruction work replay.nodes replay.guards
  | .ReduceSeedGuards current row work => current = demand ∧ RowAt scope key replay row ∧
    SortReductionSearch.Invariant scope replay.nodes replay.guards row work
  | .CheckProjectedSeed current work => current = demand ∧ ProjectedAt scope snapshot key replay work
  | _ => False

theorem opened {scope snapshot key demand replay next}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (ran : table.begin_seed_guards scope key demand replay = .ok next) :
    At scope snapshot key demand replay next ∨ next = .Rejected := by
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

private theorem projected_operand {scope snapshot replay key side operand tape spell M decode}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (grounded : TableScan.GroundInputs scope tape decode)
    (typed : TableScan.ProjectionTyped spell snapshot.arena (TableScan.projectionAt key side))
    (ran : replay.projected_operand scope.input key side = .ok (some operand)) :
    TableProjectedSeed.optionalOperandAt tape spell M replay.nodes replay.guards operand
      (TableScan.projectionDenotation spell M decode snapshot.arena (TableScan.projectionAt key side)) := by
  simp only [table.Replay.projected_operand, TableScan.projection_at_eval, bind_ok] at ran
  cases selected : TableScan.projectionAt key side with
  | none =>
    obtain rfl : (none : Option family_spans.Operand) = operand :=
      Option.some.inj (Result.ok_injective (by simpa only [selected] using ran))
    simp [TableScan.projectionDenotation, TableProjectedSeed.optionalOperandAt]
  | some projection =>
    simp only [selected, TableScan.projection_operand, bind_ok] at ran
    obtain ⟨found, read, returned⟩ := returnedBind ran
    cases found with
    | none => simp at returned
    | some value =>
      obtain rfl := Option.some.inj (Result.ok_injective returned)
      simp only [TableScan.projectionDenotation, TableProjectedSeed.optionalOperandAt]
      exact TableReplay.operand_at arena grounded
        (by simpa only [selected, TableScan.ProjectionTyped] using typed) read

private theorem projected_opened {scope snapshot demand replay row next} {entry : table.DemandRows}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (stored : snapshot.demands.val[demand.val]? = some entry)
    (source : RowAt scope entry.demand replay row)
    (ran : table.begin_projected_seed scope snapshot replay demand row = .ok next) :
    At scope snapshot entry.demand demand replay next ∨ next = .Rejected := by
  simp only [table.begin_projected_seed, TableScan.read_vec, bind_ok, stored] at ran
  obtain ⟨left, readLeft, ran⟩ := returnedBind ran
  cases left with
  | none => exact .inr (Result.ok_injective ran).symm
  | some left =>
    obtain ⟨right, readRight, ran⟩ := returnedBind ran
    cases right with
    | none => exact .inr (Result.ok_injective ran).symm
    | some right =>
      obtain ⟨started, opened, ran⟩ := returnedBind ran
      cases started with
      | none => exact .inr (Result.ok_injective ran).symm
      | some work =>
        obtain rfl := (Result.ok_injective ran).symm
        refine .inl ⟨rfl, ?_⟩
        intro tape spell expr M decode inputAt typed grounded _ leftAt rightAt
        exact TableProjectedSeed.initial inputAt arena.topological (source inputAt typed)
          (projected_operand arena grounded leftAt readLeft)
          (projected_operand arena grounded rightAt readRight) opened

theorem step {scope snapshot demand replay state next written} {entry : table.DemandRows}
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (stored : snapshot.demands.val[demand.val]? = some entry)
    (known : At scope snapshot entry.demand demand replay state)
    (executed : table.check_scan scope snapshot state replay = .ok (next, written)) :
    TableReplay.ReplayAt scope snapshot written ∧
      (At scope snapshot entry.demand demand written next ∨ next = .Rejected ∨
        ∃ resumed, (demand + 1#usize : Result Usize) = .ok resumed ∧ next = .Closure resumed ∧
          (TableScan.SeedGuardRefutation scope entry.demand ∨
            TableScan.ProjectedSeedRefutation scope snapshot.arena entry.demand)) := by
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
        obtain ⟨resumed, checked, returned⟩ := returnedBind done
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        have rowAt : RowAt scope entry.demand after row := by
          intro tape spell expr M inputAt typed
          exact ScopedSpans.source_ready inputAt typed source M progressed
        rcases projected_opened kept stored rowAt checked with pending | refused
        · exact ⟨kept, .inl pending⟩
        · exact ⟨kept, .inr (.inl refused)⟩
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
      refine .inr (.inr ⟨resumed, moved, rfl, .inl ?_⟩)
      intro tape spell expr M inputAt typed sorts disequality
      exact advanced sorts disequality (interpreted inputAt typed)
    | Possible =>
      rcases projected_opened arena stored interpreted continued with pending | refused
      · exact .inl pending
      · exact .inr (.inl refused)
  case CheckProjectedSeed current work =>
    obtain ⟨rfl, interpreted⟩ := known
    simp only [table.check_scan, table.check_projected_seed] at executed
    obtain ⟨⟨result, nodes, guards⟩, observed, continued⟩ := returnedBind executed
    obtain ⟨nodesKept, guardsKept, topological, advanced⟩ := TableProjectedSeed.step arena.topological observed
    cases result with
    | Pending work =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective continued)
      refine ⟨arena.kept nodesKept topological guardsKept rfl, .inl ⟨rfl, ?_⟩⟩
      intro tape spell expr M decode inputAt typed groundAt injective leftAt rightAt
      exact advanced inputAt injective (interpreted inputAt typed groundAt injective leftAt rightAt)
    | Refuted =>
      obtain ⟨resumed, moved, returned⟩ := returnedBind continued
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      refine ⟨arena.kept nodesKept topological guardsKept rfl,
        .inr (.inr ⟨resumed, moved, rfl, .inr ?_⟩)⟩
      intro tape spell expr M decode inputAt typed groundAt injective leftAt rightAt sortAt disequality
      exact advanced inputAt injective (interpreted inputAt typed groundAt injective leftAt rightAt) sortAt disequality
    | Possible =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective continued)
      exact ⟨arena.kept nodesKept topological guardsKept rfl, .inr (.inl rfl)⟩

end RwLogVerified.TableSeedGuards
