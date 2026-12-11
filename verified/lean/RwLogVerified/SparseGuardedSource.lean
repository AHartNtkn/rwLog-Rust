import RwLogVerified.SparseGuardedService
import RwLogVerified.GuardedSource

/-! A closed sparse table publishes the checked guarded source relation. -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog
open RwLog.Optimized.FiniteJoinPlan (GroundRows)
open RwLog.Optimized.GuardedClosure (Recognized)
open RwLogVerified.FiniteClosure (Fact decodeFact)
open RwLogVerified.FinitePlan (VerticesAt FactsAt decode)

namespace RwLogVerified.SparseGuarded

private def closedDenseTable (table : NativeTable) : guarded_closure.Table :=
  ⟨table.vertices, table.guard, table.seen, table.queue, table.pivot, 0#usize⟩

private theorem TableAt.dense_at_completion {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (done : table.pivot.val = table.queue.val.length) :
    GuardedClosure.TableAt vertices seeds guards (closedDenseTable table) := by
  refine ⟨h.width, h.mask, h.queue, h.bound, by simp [closedDenseTable], by simp [closedDenseTable],
    h.sound, h.seeded, ?_⟩
  intro i j left right pair hl hr _ hPair
  have hClosed : Closed guards table.queue.val table.queue.val := by
    simpa [processed, done] using h.closed
  exact hClosed left (List.mem_of_getElem? hl) right (List.mem_of_getElem? hr) pair hPair

theorem source_exact {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} {P : Program} {query : Rel} {table : NativeTable}
    (hv : VerticesAt nm nodes handles terms) (hSeed : FactsAt terms seeds base)
    (hGuard : FactsAt terms guards filter) (hSource : Recognized P query base filter)
    (hTable : TableAt handles.length seeds guards table)
    (hComplete : table.pivot.val = table.queue.val.length) :
    {p | p ∈ table.queue.val.map (decodeFact (decode terms))} = P.pairs query :=
  GuardedSource.table_source_exact hv hSeed hGuard hSource (hTable.dense_at_completion hComplete) hComplete


theorem advance_source_spec {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} {P : Program} {query : Rel} (table : NativeTable) (limit : Usize)
    (hv : VerticesAt nm nodes handles terms) (hSeed : FactsAt terms seeds base)
    (hGuard : FactsAt terms guards filter) (hSource : Recognized P query base filter)
    (hTable : TableAt handles.length seeds guards table) :
    table.advance limit ⦃ out => ProgressAt handles.length seeds guards table limit.val out ∧
      (out.complete = true →
        {p | p ∈ out.table.queue.val.map (decodeFact (decode terms))} = P.pairs query) ⦄ := by
  refine WP.spec_mono (advance_spec table limit hTable) fun out hp => ⟨hp, ?_⟩
  intro done
  exact source_exact hv hSeed hGuard hSource hp.table (hp.complete.mp done)

theorem published_source_spec {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} {P : Program} {query : Rel} (table : NativeTable)
    (hv : VerticesAt nm nodes handles terms) (hSeed : FactsAt terms seeds base)
    (hGuard : FactsAt terms guards filter) (hSource : Recognized P query base filter)
    (hTable : TableAt handles.length seeds guards table)
    (hComplete : table.pivot.val = table.queue.val.length) :
    table.published ⦃ out =>
      {p | p ∈ out.val.map (decodeFact (decode terms))} = P.pairs query ⦄ := by
  refine WP.spec_mono (published_spec table) fun out h => ?_
  rw [h]
  exact source_exact hv hSeed hGuard hSource hTable hComplete

end RwLogVerified.SparseGuarded
