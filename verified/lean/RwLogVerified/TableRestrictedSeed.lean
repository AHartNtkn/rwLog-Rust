import RwLogVerified.SortReductionSearch

/-! Endpoint restrictions use the same checked composition and guard reducer as table products. -/
namespace RwLogVerified.TableRestrictedSeed

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open DirectReference (Keeps LeafInputAt Topological)
open ScopedSpans (Guards Nodes)

def optionalOperandAt (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) : Option family_spans.Operand → Option PRel → Prop
  | none, none => True
  | some operand, some rel => ScopedSpans.OperandAt tape spell M nodes guards operand rel
  | _, _ => False

private theorem optional_kept {tape spell M nodes guards nextNodes nextGuards operand rel}
    (known : optionalOperandAt tape spell M nodes guards operand rel)
    (nodesKept : Keeps nodes.deref nextNodes.deref) (guardsKept : guards.val <+: nextGuards.val) :
    optionalOperandAt tape spell M nextNodes nextGuards operand rel := by
  cases operand <;> cases rel <;> first
  | exact known
  | exact ScopedSpans.OperandAt.kept known nodesKept guardsKept

def At (scope : ground.Scope) (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (work : table.RestrictedSeedWork) (rel : PRel) : Prop :=
  match work.stage with
  | .Fuse fusion _ suffix => ∃ base suffixRel,
      ScopedSpans.WorkAt tape scope.input spell M nodes guards fusion base ∧
      optionalOperandAt tape spell M nodes guards suffix suffixRel ∧
      TableScan.withRight base suffixRel = rel
  | .Reduce reduction => ScopedSpans.RowAt spell M nodes guards reduction.row rel ∧
      SortReductionSearch.Invariant scope nodes guards reduction.row reduction

def Meaning (scope : ground.Scope) (tape : source.SourceTape) (spell : Nat → Sym) (M : Interp)
    (nodes : Nodes) (guards : Guards) (event : table.RestrictedSeedStep) (rel : PRel) : Prop :=
  match event with
  | .Pending work => At scope tape spell M nodes guards work rel
  | .Refuted => TableScan.SortReductionAt scope spell M → TableScan.DisequalityAt scope spell M → rel = ∅
  | .Possible => True

private theorem fuse_at {scope tape spell M nodes guards first second suffix firstNode firstRel secondRel suffixRel work}
    (inputAt : LeafInputAt spell tape scope.input) (topological : Topological nodes.deref)
    (firstAt : ScopedSpans.OperandAt tape spell M nodes guards first firstRel)
    (secondAt : ScopedSpans.OperandAt tape spell M nodes guards second secondRel)
    (suffixAt : optionalOperandAt tape spell M nodes guards suffix suffixRel)
    (ran : table.RestrictedSeedWork.fuse first second suffix firstNode guards.len = .ok (some work)) :
    At scope tape spell M nodes guards work
      (TableScan.withRight (ScopedSpans.applyRelation .Compose firstRel secondRel) suffixRel) := by
  unfold table.RestrictedSeedWork.fuse at ran
  obtain ⟨candidate, opened, returned⟩ := returnedBind ran
  cases candidate with
  | none => simp at returned
  | some fusion =>
    obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
    exact ⟨_, _, ScopedSpans.operands_begin inputAt topological firstAt secondAt opened, suffixAt, rfl⟩

theorem initial {scope tape spell M nodes guards source left right firstNode sourceRel leftRel rightRel work}
    (inputAt : LeafInputAt spell tape scope.input) (topological : Topological nodes.deref)
    (sourceAt : ScopedSpans.RowAt spell M nodes guards source sourceRel)
    (leftAt : optionalOperandAt tape spell M nodes guards left leftRel)
    (rightAt : optionalOperandAt tape spell M nodes guards right rightRel)
    (ran : table.RestrictedSeedWork.new source left right firstNode guards.len = .ok (some work)) :
    At scope tape spell M nodes guards work (TableScan.restrictedRelation leftRel sourceRel rightRel) := by
  have sourceOperand : ScopedSpans.OperandAt tape spell M nodes guards (.Scoped source) sourceRel := sourceAt
  unfold table.RestrictedSeedWork.new at ran
  cases left with
  | some projected =>
    cases leftRel with
    | none => exact False.elim leftAt
    | some rel => exact fuse_at inputAt topological leftAt sourceOperand rightAt ran
  | none =>
    cases leftRel with
    | some rel => exact False.elim leftAt
    | none =>
      cases right with
      | none => simp at ran
      | some projected =>
        cases rightRel with
        | none => exact False.elim rightAt
        | some rel =>
          exact fuse_at (suffix := none) (suffixRel := none) inputAt topological sourceOperand rightAt trivial ran

private theorem withRight_empty (right : Option PRel) : TableScan.withRight ∅ right = ∅ := by
  cases right <;> simp [TableScan.withRight, ScopedSpans.applyRelation, PRel.comp]

theorem step {scope nodes guards work event nextNodes nextGuards}
    (topological : Topological nodes.deref)
    (ran : table.RestrictedSeedWork.step work scope nodes guards = .ok (event, nextNodes, nextGuards)) :
    Keeps nodes.deref nextNodes.deref ∧ guards.val <+: nextGuards.val ∧ Topological nextNodes.deref ∧
      ∀ {tape spell M rel}, LeafInputAt spell tape scope.input → Function.Injective spell →
        At scope tape spell M nodes guards work rel → Meaning scope tape spell M nextNodes nextGuards event rel := by
  obtain ⟨stage⟩ := work
  cases stage with
  | Fuse fusion firstNode suffix =>
    simp only [table.RestrictedSeedWork.step] at ran
    obtain ⟨⟨observed, writtenNodes, writtenGuards⟩, served, returned⟩ := returnedBind ran
    obtain ⟨nodesKept, guardsKept, topology⟩ := ScopedSpans.arena_service topological served
    have meaning {tape spell M rel} (inputAt : LeafInputAt spell tape scope.input)
        (distinct : Function.Injective spell)
        (known : At scope tape spell M nodes guards ⟨.Fuse fusion firstNode suffix⟩ rel) :
        ∃ base suffixRel, ScopedSpans.ServiceMeaning tape scope.input spell M writtenNodes writtenGuards base observed ∧
          optionalOperandAt tape spell M writtenNodes writtenGuards suffix suffixRel ∧
          TableScan.withRight base suffixRel = rel := by
      obtain ⟨base, suffixRel, fusionAt, suffixAt, composed⟩ := known
      exact ⟨base, suffixRel, (ScopedSpans.work_service inputAt distinct topological fusionAt served).2.2.2,
        optional_kept suffixAt nodesKept guardsKept, composed⟩
    cases observed with
    | Pending pending =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨nodesKept, guardsKept, topology, fun inputAt distinct known => meaning inputAt distinct known⟩
    | Ready row =>
      cases suffix with
      | some right =>
        obtain ⟨next, opened, done⟩ := returnedBind returned
        cases next with
        | none =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
          exact ⟨nodesKept, guardsKept, topology, fun _ _ _ => trivial⟩
        | some next =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
          refine ⟨nodesKept, guardsKept, topology, ?_⟩
          intro tape spell M rel inputAt distinct known
          obtain ⟨base, suffixRel, rowAt, suffixAt, composed⟩ := meaning inputAt distinct known
          cases suffixRel with
          | none => exact False.elim suffixAt
          | some rightRel =>
            rw [← composed]
            exact fuse_at (first := .Scoped row) (second := right) (suffix := none) (suffixRel := none)
              inputAt topology rowAt suffixAt trivial opened
      | none =>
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
          obtain ⟨base, suffixRel, rowAt, suffixAt, composed⟩ := meaning inputAt distinct known
          cases suffixRel with
          | none => exact ⟨(show base = rel from composed) ▸ rowAt, initial⟩
          | some rightRel => exact False.elim suffixAt
    | Empty =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      refine ⟨nodesKept, guardsKept, topology, ?_⟩
      intro tape spell M rel inputAt distinct known _ _
      obtain ⟨base, suffixRel, empty, _, composed⟩ := meaning inputAt distinct known
      change base = ∅ at empty
      rw [← composed, empty, withRight_empty]
    | Unavailable | DiscardReadback =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨nodesKept, guardsKept, topology, fun _ _ _ => trivial⟩
  | Reduce reduction =>
    simp only [table.RestrictedSeedWork.step] at ran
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

end RwLogVerified.TableRestrictedSeed
