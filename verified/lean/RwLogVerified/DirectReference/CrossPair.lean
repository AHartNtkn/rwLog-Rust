import RwLogVerified.DirectReference.FusionSemantics
import RwLogVerified.DirectReference.MatchRun
import RwLogVerified.DirectReference.ReadExecution
import RwLogVerified.DirectReference.LeafRows
import RwLogVerified.DirectReference.CrossRun

/-! One actual Cartesian pair, from edge selection through its native
structural commit, refutation, or solved row. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Gate (ReferenceRun)

structure CrossPairRoom (before : machine.Reference) (cursor : machine.Cross)
    (left right : machine.Product) : Prop where
  products : before.products.val.length < Usize.max
  rows : before.rows.val.length < Usize.max
  widths : ∀ {l r first second}, left.last = .ok (some l) → right.first = .ok (some r) →
    before.row l = .ok (some first) → before.row r = .ok (some second) →
    first.width.val + second.width.val ≤ Usize.max
  matcher : ∀ {state job input width}, (∃ n, ReferenceRun before n [] .Pending state) →
    state.phase = .Matching job input → job.width = width →
    ∀ n current, Runtime.Term.NativeRun state.nodes.deref job n current →
      current.state.bindings.val.length = width.val → Runtime.Term.Room current.state
  reader : ∀ {state reader}, (∃ n, ReferenceRun before n [] .Pending state) →
    state.phase = .Reading reader (.Fuse cursor) →
    ∀ n current nodes guards, ReadRun state.input reader state.nodes state.guards n current nodes guards →
      ReaderRoom current nodes guards

private theorem row_lookup {state : machine.Reference} {id : Usize} {row : machine.Row}
    (read : state.rows.val[id.val]? = some row) : state.row id = .ok (some row) := by
  simp [machine.Reference.row, Runtime.Term.slice_get_list, Runtime.Term.deref_list, read, bind_ok]

private theorem ReadingRun.referenceRun {before after : machine.Reference} {n : Nat}
    (ran : ReadingRun before n after) : ReferenceRun before n [] .Pending after := by
  induction ran with
  | root => exact .pause _
  | step _ actual ih => exact ih.append_pending (.pending actual (.pause _))

private theorem FusionOperands.rows {atRow : Usize → Span → Prop} {operation left right p q l r a b}
    (known : FusionOperands atRow operation left right p q l r a b) : atRow l a ∧ atRow r b := by
  cases known with
  | compose _ _ l r => exact ⟨l, r⟩
  | meet l r => exact ⟨l, r⟩

private theorem FusionOperands.kept {spell : Nat → Sym} {before after : machine.Reference} {operation left right p q l r a b}
    (known : FusionOperands (ConcreteRowAt spell before) operation left right p q l r a b)
    (heap : LeafHeapExtends before after) :
    FusionOperands (ConcreteRowAt spell after) operation left right p q l r a b := by
  cases known with
  | compose last first l r => exact .compose last first (l.kept heap) (r.kept heap)
  | meet l r => exact .meet (l.kept heap) (r.kept heap)

private theorem PairResultAt.kept {spell : Nat → Sym} {before after : machine.Reference} {value expected}
    (known : PairResultAt (ConcreteRowAt spell before) value expected) (heap : LeafHeapExtends before after) :
    PairResultAt (ConcreteRowAt spell after) value expected :=
  known.imp (fun _ _ p => p.mapRow (fun h => h.kept heap))

private theorem unchanged_pair_heap {before after : machine.Reference} {outer pair product}
    (done : CommittedPair before outer pair product after) : LeafHeapExtends before after := by
  rw [done.fields]
  exact ⟨Appends.refl _, Appends.refl _, Appends.refl _⟩

private theorem unchanged_commit_fields {before after : machine.Reference} {outer pair product}
    (done : CommittedPair before outer pair product after) :
    CommittedPair { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
      outer pair product after := by
  have nodes : after.nodes = before.nodes := by rw [done.fields]
  have guards : after.guards = before.guards := by rw [done.fields]
  have rows : after.rows = before.rows := by rw [done.fields]
  simpa only [nodes, guards, rows] using done

private theorem structural_commit {spell : Nat → Sym} {before : machine.Reference} {outer pair p q product}
    (topo : Topological before.nodes.deref)
    (step : before.step ⦃ event after => event = .Pending ∧ CommittedPair before outer pair product after ∧
      PairResultAt (ConcreteRowAt spell before) product (pairProduct pair.operation p q) ⦄) :
    ∃ after steps result, ReferenceRun before steps [] .Pending after ∧
      CommittedPair { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
        outer pair result after ∧ LeafHeapExtends before after ∧ Topological after.nodes.deref ∧
      PairResultAt (ConcreteRowAt spell after) result (pairProduct pair.operation p q) := by
  obtain ⟨⟨event, after⟩, taken, rfl, done, meaning⟩ := Gate.result_witness step
  have kept := unchanged_pair_heap done
  exact ⟨after, 1, product, .pending taken (.pause _), unchanged_commit_fields done, kept,
    by rw [done.fields]; exact topo, meaning.kept kept⟩

private theorem solve_pair {spell : Nat → Sym} (symbols : Slice String)
    (distinct : Function.Injective spell) {before : machine.Reference} {outer cursor left right}
    (known : PairAt before outer cursor left right) (normalized : before.phase = .Normalize)
    (kind : cursor.operation ≠ .Union) {p q : Chain} {l r : Usize} {pinnedA pinnedB : Span}
    (lhs : ProductAt (ConcreteRowAt spell before) left p) (rhs : ProductAt (ConcreteRowAt spell before) right q)
    (operands : FusionOperands (ConcreteRowAt spell before) cursor.operation left right p q l r pinnedA pinnedB)
    (last : left.last = .ok (some l)) (first : right.first = .ok (some r))
    (topo : Topological before.nodes.deref) (room : CrossPairRoom before cursor left right)
    (startMatch : ∀ {first second : machine.Row}, before.row l = .ok (some first) →
      before.row r = .ok (some second) → first.width.val + second.width.val ≤ Usize.max →
      before.step ⦃ event after => event = .Pending ∧ FusionBoot before cursor first second after ⦄) :
    ∃ after steps result, ReferenceRun before steps [] .Pending after ∧
      CommittedPair { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
        outer cursor result after ∧ LeafHeapExtends before after ∧ Topological after.nodes.deref ∧
      PairResultAt (ConcreteRowAt spell after) result (pairProduct cursor.operation p q) := by
  obtain ⟨⟨lrow, lread, a, aAt, aMeaning⟩, ⟨rrow, rread, b, bAt, bMeaning⟩⟩ := operands.rows
  have availableLeft := row_lookup lread
  have availableRight := row_lookup rread
  obtain ⟨⟨event, started⟩, stepped, rfl, job, width, widthAt, boot, rfl⟩ :=
    Gate.result_witness (startMatch availableLeft availableRight (room.widths last first availableLeft availableRight))
  let input : machine.MatchInput := ⟨lrow, rrow, cursor⟩
  let starting : machine.Reference := { before with phase := .Matching job input }
  have firstCredit : ReferenceRun before 1 [] .Pending starting := .pending stepped (.pause _)
  have selected : PairAt starting outer input.pair left right :=
    ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
  have typed := fusion_initial_equations widthAt aAt bAt cursor.operation
  obtain ⟨cost, matched, final, status, trace, decision, branches⟩ :=
    matching_finishes spell distinct selected rfl kind typed boot (room.matcher ⟨1, firstCredit⟩ rfl boot.1)
  have throughMatch : ReferenceRun before (1 + cost) [] .Pending matched := firstCredit.append_pending trace
  rcases branches with ⟨rfl, refuted⟩ | ⟨rfl, loaded, ranked, reader, installed, layout⟩
  · have absent : spanOperation cursor.operation pinnedA pinnedB = none :=
      match_refuted_prunes (state := before) (input := input) (job := final) widthAt aAt bAt decision kind
        (aMeaning Set.univ) (bMeaning Set.univ)
    have reset : ({ before with phase := .Normalize } : machine.Reference) = before := by
      cases before
      simp_all
    have committed : CommittedPair before outer cursor none matched := by
      change CommittedPair { before with phase := .Normalize } outer cursor none matched at refuted
      rwa [reset] at refuted
    have heap := unchanged_pair_heap committed
    have meaning := fusion_result lhs rhs operands (fused := none) (actual := none) rfl
      (by simp [BoundaryAt, absent])
    exact ⟨matched, _, none, throughMatch, unchanged_commit_fields committed, heap,
      by rw [committed.fields]; exact topo, meaning.kept heap⟩
  · have matchPhase : matched.phase = .Reading reader (.Fuse cursor) := by rw [installed]
    have matchFrame : matched = readingState before (.Fuse cursor) reader before.nodes before.guards := installed
    obtain ⟨ctx, original, first, second, solution⟩ :=
      match_solved_span before input symbols widthAt aAt bAt kind loaded decision
    have space : ∀ n current recent written,
        ReadRun before.input reader before.nodes before.guards n current recent written →
          ReaderRoom current recent written := by
      rw [matchFrame] at throughMatch matchPhase
      exact room.reader (state := readingState before (.Fuse cursor) reader before.nodes before.guards)
        ⟨_, throughMatch⟩ matchPhase
    obtain ⟨n, settled, built, output, payload, dense, ready, pinned, read, returned, physical, keepNodes,
      topoBuilt, keepGuards, fused, meaning⟩ :=
      solved_fusion_read_finishes kind solution layout ranked topo aMeaning bMeaning space
    have readPrefix : ReferenceRun matched n [] .Pending (readingState before (.Fuse cursor) settled built output) := by
      rw [matchFrame]
      exact read.reference.referenceRun
    let toAppend : machine.Reference := { before with phase := .Normalize, nodes := built, guards := output }
    have atAppend : PairAt toAppend outer cursor left right :=
      ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
    obtain ⟨⟨event, after⟩, written, rfl, appended, product, packed, committed⟩ :=
      Gate.result_witness (append_fused_spec atAppend payload room.rows room.products)
    have finalStep : (readingState before (.Fuse cursor) settled built output).step = .ok (.Pending, after) :=
      step_reading_ready before (.Fuse cursor) settled ready built built output output payload after returned written
    have nodes : after.nodes = built := by rw [committed.fields]
    have guards : after.guards = output := by rw [committed.fields]
    have heap : LeafHeapExtends before after := by
      refine ⟨?_, ?_, ⟨[payload], appended⟩⟩
      · rw [nodes]
        simpa only [Runtime.Term.deref_list] using Appends.of_keeps keepNodes
      · rw [guards]
        exact Appends.of_prefix keepGuards
    have fresh : ConcreteRowAt spell after before.rows.len pinned := by
      refine ⟨payload, ?_, dense, ?_, meaning⟩
      · simp [appended, toAppend]
      · rw [nodes, guards]
        exact physical
    have actualCommit : CommittedPair
        { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
          outer cursor (some product) after := by
      simpa only [toAppend, nodes, guards, normalized] using committed
    have exactProduct : PairResultAt (ConcreteRowAt spell after) (some product) (pairProduct cursor.operation p q) := by
      apply fusion_result (lhs.mapRow fun h => h.kept heap) (rhs.mapRow fun h => h.kept heap) (operands.kept heap)
        (fused := some before.rows.len) ⟨product, rfl, packed⟩
      change BoundaryAt (ConcreteRowAt spell after) (some before.rows.len)
        (spanOperation input.pair.operation pinnedA pinnedB)
      rw [fused]
      exact fresh
    exact ⟨after, _, some product, (throughMatch.append_pending readPrefix).append_pending
      (.pending finalStep (.pause _)), actualCommit, heap, by rwa [nodes], exactProduct⟩

/-- One selected native pair takes its actual structural, refuted, or solved
commit under the corresponding machine capacity bounds. -/
theorem concrete_pair_finishes (spell : Nat → Sym) (symbols : Slice String)
    (distinct : Function.Injective spell) {before : machine.Reference} {outer cursor left right p q}
    (known : PairAt before outer cursor left right) (normalized : before.phase = .Normalize)
    (kind : cursor.operation ≠ .Union)
    (lhs : ProductAt (ConcreteRowAt spell before) left p) (rhs : ProductAt (ConcreteRowAt spell before) right q)
    (topo : Topological before.nodes.deref) (room : CrossPairRoom before cursor left right) :
    ∃ after steps product, ReferenceRun before steps [] .Pending after ∧
      CommittedPair { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
        outer cursor product after ∧ LeafHeapExtends before after ∧ Topological after.nodes.deref ∧
      PairResultAt (ConcreteRowAt spell after) product (pairProduct cursor.operation p q) := by
  cases operation : cursor.operation with
  | Union => exact (kind operation).elim
  | Compose =>
    obtain ⟨last, lastAt, _⟩ := lhs.last_read
    obtain ⟨first, firstAt, _⟩ := rhs.first_read
    obtain ⟨outerFirst, firstEdge, _⟩ := lhs.first_read
    obtain ⟨outerLast, lastEdge, _⟩ := rhs.last_read
    have keep (blocked : left.last = .ok none ∨ right.first = .ok none) :=
      structural_commit topo (step_compose_keep known normalized operation lhs rhs firstEdge lastEdge blocked room.products)
    cases last with
    | none => simpa only [operation] using keep (.inl lastAt)
    | some l =>
      cases first with
      | none => simpa only [operation] using keep (.inr firstAt)
      | some r =>
        obtain ⟨a, b, operands⟩ := compose_operands lhs rhs lastAt firstAt
        rw [← operation] at operands
        simpa only [operation] using
          solve_pair symbols distinct known normalized kind lhs rhs operands lastAt firstAt topo room
            (step_cross_compose_boot known normalized operation lastAt firstAt)
  | Meet =>
    have keep (blocked : (∃ a b, left = .Open a b) ∨ (∃ a b, right = .Open a b)) :=
      structural_commit topo (step_meet_keep known normalized operation lhs rhs blocked room.products)
    cases left with
    | Open a b => simpa only [operation] using keep (.inl ⟨a, b, rfl⟩)
    | Closed l =>
      cases right with
      | Open a b => simpa only [operation] using keep (.inr ⟨a, b, rfl⟩)
      | Closed r =>
        obtain ⟨a, b, operands⟩ := meet_operands lhs rhs
        rw [← operation] at operands
        simpa only [operation] using solve_pair symbols distinct known normalized kind lhs rhs operands rfl rfl topo room
          (step_cross_meet_boot known normalized operation)

end RwLogVerified.DirectReference
