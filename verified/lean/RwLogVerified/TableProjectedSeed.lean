import RwLogVerified.SortReductionSearch

/-! The projected operand uses the same checked composition and guard reducer as the table products. -/
namespace RwLogVerified.TableProjectedSeed

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open DirectReference (Keeps LeafInputAt Topological)
open ScopedSpans (Guards Nodes)

def composed (right : Bool) (source projected : PRel) : PRel :=
  if right then ScopedSpans.applyRelation .Compose source projected
  else ScopedSpans.applyRelation .Compose projected source

def At (scope : ground.Scope) (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (work : table.ProjectedSeedWork) (rel : PRel) : Prop :=
  match work.stage with
  | .Fuse fusion _ => ScopedSpans.WorkAt tape scope.input spell M nodes guards fusion rel
  | .Reduce reduction => ScopedSpans.RowAt spell M nodes guards reduction.row rel ∧
      SortReductionSearch.Invariant scope nodes guards reduction.row reduction

def Meaning (scope : ground.Scope) (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (event : table.ProjectedSeedStep) (rel : PRel) : Prop :=
  match event with
  | .Pending work => At scope tape spell M nodes guards work rel
  | .Refuted => TableScan.SortReductionAt scope spell M → TableScan.DisequalityAt scope spell M → rel = ∅
  | .Possible => True

theorem initial {scope tape spell M nodes guards source projected right firstNode sourceRel projectedRel work}
    (inputAt : LeafInputAt spell tape scope.input) (topological : Topological nodes.deref)
    (sourceAt : ScopedSpans.RowAt spell M nodes guards source sourceRel)
    (projectedAt : ScopedSpans.OperandAt tape spell M nodes guards projected projectedRel)
    (ran : table.ProjectedSeedWork.new source projected right firstNode guards.len = .ok (some work)) :
    At scope tape spell M nodes guards work (composed right sourceRel projectedRel) := by
  have sourceOperand : ScopedSpans.OperandAt tape spell M nodes guards (.Scoped source) sourceRel := sourceAt
  cases right <;> simp [table.ProjectedSeedWork.new, bind_ok] at ran
  all_goals
    obtain ⟨candidate, opened, done⟩ := returnedBind ran
    cases candidate with
    | none => simp at done
    | some fusion =>
      obtain rfl := (Option.some.inj (Result.ok_injective done)).symm
      first
      | exact ScopedSpans.operands_begin inputAt topological projectedAt sourceOperand opened
      | exact ScopedSpans.operands_begin inputAt topological sourceOperand projectedAt opened

theorem step {scope nodes guards work event nextNodes nextGuards}
    (topological : Topological nodes.deref)
    (ran : table.ProjectedSeedWork.step work scope nodes guards = .ok (event, nextNodes, nextGuards)) :
    Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val ∧ Topological nextNodes.deref ∧
      ∀ {tape spell M rel}, LeafInputAt spell tape scope.input → Function.Injective spell →
        At scope tape spell M nodes guards work rel → Meaning scope tape spell M nextNodes nextGuards event rel := by
  obtain ⟨stage⟩ := work
  cases stage with
  | Fuse fusion firstNode =>
    simp only [table.ProjectedSeedWork.step] at ran
    obtain ⟨⟨observed, writtenNodes, writtenGuards⟩, served, returned⟩ := returnedBind ran
    obtain ⟨nodesKept, guardsKept, topology⟩ := ScopedSpans.arena_service topological served
    have meaning {tape spell M rel} (inputAt : LeafInputAt spell tape scope.input)
        (distinct : Function.Injective spell)
        (known : At scope tape spell M nodes guards ⟨.Fuse fusion firstNode⟩ rel) :
        ScopedSpans.ServiceMeaning tape scope.input spell M writtenNodes writtenGuards rel observed :=
      (ScopedSpans.work_service inputAt distinct topological known served).2.2.2
    cases observed with
    | Pending pending =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨nodesKept, guardsKept, topology, fun inputAt distinct known => meaning inputAt distinct known⟩
    | Ready row =>
      obtain ⟨reduction, checked, done⟩ := returnedBind returned
      cases reduction with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        exact ⟨nodesKept, guardsKept, topology, fun _ _ _ => trivial⟩
      | some reduction =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        refine ⟨nodesKept, guardsKept, topology, ?_⟩
        intro tape spell M rel inputAt distinct known
        have initial : SortReductionSearch.Invariant scope nextNodes nextGuards row reduction :=
          SortReductionSearch.initial checked
        change ScopedSpans.RowAt spell M nextNodes nextGuards reduction.row rel ∧
          SortReductionSearch.Invariant scope nextNodes nextGuards reduction.row reduction
        rw [initial.aligned]
        exact ⟨meaning inputAt distinct known, initial⟩
    | Empty =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨nodesKept, guardsKept, topology, fun inputAt distinct known _ _ => meaning inputAt distinct known⟩
    | Unavailable | DiscardReadback =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨nodesKept, guardsKept, topology, fun _ _ _ => trivial⟩
  | Reduce reduction =>
    simp only [table.ProjectedSeedWork.step] at ran
    obtain ⟨⟨status, advanced⟩, served, returned⟩ := returnedBind ran
    cases status with
    | Pending =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      refine ⟨.refl _, List.prefix_refl _, topological, ?_⟩
      intro tape spell M rel _ _ known
      obtain ⟨rowAt, checked⟩ := known
      have invariant := SortReductionSearch.step checked served
      change ScopedSpans.RowAt spell M nodes guards advanced.row rel ∧
        SortReductionSearch.Invariant scope nodes guards advanced.row advanced
      rw [invariant.aligned]
      exact ⟨rowAt, invariant⟩
    | Refuted =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      refine ⟨.refl _, List.prefix_refl _, topological, ?_⟩
      intro tape spell M rel _ _ known sorts disequality
      obtain ⟨rowAt, checked⟩ := known
      exact SortReductionSearch.step checked served sorts disequality rowAt
    | Possible =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨.refl _, List.prefix_refl _, topological, fun _ _ _ => trivial⟩

end RwLogVerified.TableProjectedSeed
