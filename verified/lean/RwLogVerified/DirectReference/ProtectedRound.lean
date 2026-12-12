import RwLogVerified.DirectReference.CrossPair
import RwLogVerified.DirectReference.LeafVisit
import RwLogVerified.DirectReference.NormalizeRun
import RwLogVerified.DirectReference.ObserveRound

/-! The complete protected round, from the checked root visit to the native
gate's result and restart. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open RwLog.Optimized.EpochNormalize
open SourceCertificate (ExprAt RawExpr RawProgram)
open Gate (ReferenceRun)

structure ProtectedRoom (start : machine.Reference) : Prop where
  worklist : ∀ {state}, PendingFrom start state → NormalizationRoom state
  leaf : ∀ {state visit}, PendingFrom start state → LeafVisitRoom state visit
  pair : ∀ {state cursor left right outer}, PendingFrom start state →
    PairAt state outer cursor left right → CrossPairRoom state cursor left right

structure RootVisit (state : machine.Reference) : Prop where
  phase : state.phase = .Normalize
  frames : state.frames.val = [.Visit ⟨state.input.root, state.depth, false⟩]
  values : state.values.val = []

private theorem retain_leaf_arena (spell : Nat → Sym) (tape : source.SourceTape) :
    RetainsArena (LeafArenaAt spell tape) := by
  intro before after input nodes guards rows cache valid
  exact valid.kept input cache
    ⟨⟨[], by simp [nodes]⟩, ⟨[], by simp [guards]⟩, ⟨[], by simp [rows]⟩⟩
    (by rw [nodes]; exact valid.topological)

private theorem finish_cross_value {spell : Nat → Sym} {tape : source.SourceTape}
    {start : machine.Reference} (distinct : Function.Injective spell)
    (room : ProtectedRoom start) (operation : machine.Binary) (kind : operation ≠ .Union) :
    CombineFinishes (ConcreteRowAt spell) (LeafArenaAt spell tape) start operation := by
  intro before outer saved left right lv rv reached phase top values arena lhs rhs
  obtain ⟨⟨event, prepared⟩, prepare, rfl, popped, same, work⟩ := Gate.result_witness
    (step_cross_prepare operation kind phase top values lhs rhs)
  have initial : ReferenceRun before 1 [] .Pending prepared := .pending prepare (.pause _)
  have reachedPrepared := reached.extend initial
  have normalized : prepared.phase = .Normalize := by rw [same]; exact phase
  have keepFinish : ∀ {before after : machine.Reference},
      after = { before with frames := after.frames, values := after.values } →
      LeafArenaAt spell tape before → LeafArenaAt spell tape after := by
    intro before after same arena
    apply retain_leaf_arena spell tape (before := before) (after := after) _ _ _ _ _ arena
    all_goals rw [same]
  have validPrepared := keepFinish same arena
  have keepRow : ∀ {before after id span}, LeafHeapExtends before after →
      ConcreteRowAt spell before id span → ConcreteRowAt spell after id span :=
    fun grew known => known.kept grew
  have preparedHeap : LeafHeapExtends before prepared := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [same] <;> exact Appends.refl _
  have preparedWork := work.mapRow (keepRow preparedHeap)
  obtain ⟨after, steps, run, frames, stack, pool, input, depth, heap, active, output, _, validAfter⟩ :=
    preparedWork.finite (row := ConcreteRowAt spell) (outer := outer)
      (pair := initialCross before operation left right) keepRow validPrepared keepFinish normalized
      (room.worklist reachedPrepared).values (by
        intro state cursor done p q rest a b reachedState _ phaseAt selected leftAt rightAt old operationAt
        obtain ⟨credits, path⟩ := reachedState
        have ready := reachedPrepared.extend path
        have exactKind : cursor.operation ≠ .Union := by
          rw [operationAt]
          exact kind
        obtain ⟨next, spent, product, ran, commit, grew, topo, meaning⟩ :=
          concrete_pair_finishes spell tape.symbols distinct selected phaseAt exactKind leftAt rightAt
            old.topological (room.pair ready selected)
        exact ⟨next, spent, product, ran, commit, grew, meaning,
          old.kept (after := next) (by rw [commit.fields]) (by rw [commit.fields]) grew topo⟩)
  have products : prepared.products = before.products := by rw [same]
  have physical : NormalizationStorage before after := by
    refine ⟨input.trans (by rw [same]), depth.trans (by rw [same]), ?_, ?_⟩
    · rw [← products]
      exact Appends.of_prefix pool
    · have n : prepared.nodes = before.nodes := by rw [same]
      have g : prepared.guards = before.guards := by rw [same]
      have r : prepared.rows = before.rows := by rw [same]
      exact ⟨by simpa only [n] using heap.nodes, by simpa only [g] using heap.guards,
        by simpa only [r] using heap.rows⟩
  refine ⟨after, steps + 1, .pending prepare run, frames, active, physical, validAfter, ⟨(initialCross before operation left right).output, after.products.len⟩, ?_, ?_⟩
  · rw [stack, popped]
  · simpa only [List.nil_append, initialCross, ordered_result operation lv rv kind] using output

/-- The native visit proof has no semantic assumptions about leaves or
fusion. It discharges both by the actual cache, matcher and readback runs. -/
theorem normalize_root {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (room : ProtectedRoom start) :
    ∃ after steps range, ReferenceRun start steps [] .Pending after ∧
      after.phase = .Normalize ∧ after.frames.val = [] ∧ after.values.val = [range] ∧
      NormalizationStorage start after ∧ LeafArenaAt spell tape after ∧
      RangeAt (ConcreteRowAt spell after) after range
        (normalize (sourceProgram raw) start.depth.val false (sourceRel query)) := by
  let visit : machine.Visit := ⟨start.input.root, start.depth, false⟩
  have atRoot : ExprAt tape visit.instruction query := by
    change ExprAt tape start.input.root query
    rw [root]
    exact checked.queryAt
  have visitRun : VisitFinishes (ConcreteRowAt spell) (LeafArenaAt spell tape) start visit
      (normalize (sourceProgram raw) start.depth.val false (sourceRel query)) :=
    visit_finishes (row := ConcreteRowAt spell) (retain_leaf_arena spell tape)
    checked source.instructions bodies room.worklist
    (fun storage known => known.kept storage.heap)
    (by
      intro visit span typed before outer reached phase top input sameArena
      have sourceAt : LeafInputAt spell tape before.input := input.symm ▸ source
      obtain ⟨after, steps, id, run, returned, represented, _, retained⟩ :=
        leaf_visit_finishes sourceAt typed phase top sameArena (room.leaf reached)
      refine ⟨after, steps, run, returned.frames, returned.phase,
        ⟨returned.input, returned.depth, ⟨_, returned.products⟩, returned.heap⟩, retained,
        _, returned.values, ?_⟩
      rwa [leaf_normalize])
    (finish_cross_value distinct room) visit query atRoot
  obtain ⟨after, steps, ran, returned⟩ := visitRun (before := start) (outer := [])
    ⟨0, .pause _⟩ initial.phase initial.frames rfl arena
  obtain ⟨range, values, represented⟩ := returned.value
  exact ⟨after, steps, range, ran, returned.phase, returned.frames, by simpa [initial.values] using values,
    returned.storage, returned.arena, represented⟩


/-- The result of an entire native protected round. Answers are decoded
in the final state, so their handles can be retained in later rounds. -/
structure ObservedRound (raw : RawProgram) (query : RawExpr) (tape : source.SourceTape)
    (spell : Nat → Sym) (before after : machine.Reference) (status : gate.Status)
    (rows : List Usize) (credits : Nat) : Prop where
  worked : 1 ≤ credits
  input : after.input = before.input
  heap : LeafHeapExtends before after
  arena : LeafArenaAt spell tape after
  emitted : List.Forall₂ (ConcreteRowAt spell after) rows
    (roundSpans (sourceProgram raw) (sourceRel query) before.depth.val)
  exit : if roundFinal (sourceProgram raw) (sourceRel query) before.depth.val then
      status = .Complete ∧ after.phase = .Complete
    else status = .Pending ∧ after.depth.val = before.depth.val + 1 ∧ RootVisit after

/-- Exact normalized products and observations for a general checked query,
through the actual reference cursor under the native capacity bounds. -/
theorem finish_protected_round {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (room : ProtectedRoom start)
    (depthRoom : start.depth.val + 1 ≤ Usize.max) :
    ∃ after credits rows status, ReferenceRun start credits rows status after ∧
      ObservedRound raw query tape spell start after status rows credits := by
  obtain ⟨normal, spent, window, ran, phase, frames, values, stored, valid, represented⟩ :=
    normalize_root checked source bodies root distinct initial arena room
  have exactRange : RangeAt (ConcreteRowAt spell normal) normal window
      (normalize (sourceProgram raw) normal.depth.val false (sourceRel query)) := by
    rwa [stored.depth]
  have room' : normal.depth.val + 1 ≤ Usize.max := by rwa [stored.depth]
  obtain ⟨after, status, rows, report, meanings, exited⟩ :=
    observe_pinned_round (query := query) (sourceProgram raw) (ConcreteRowAt spell normal)
      phase frames values exactRange room'
  have growing : LeafHeapExtends normal after :=
    ⟨⟨[], by simp [exited.keeps_nodes]⟩, ⟨[], by simp [exited.keeps_guards]⟩,
      ⟨[], by simp [exited.keeps_rows]⟩⟩
  have nextArena := retain_leaf_arena spell tape exited.keeps_input exited.keeps_nodes
    exited.keeps_guards exited.keeps_rows exited.keeps_cache valid
  refine ⟨after, _, rows, status, ran.append_pending report, by omega, exited.keeps_input.trans stored.input,
    stored.heap.trans growing, nextArena, ?_, ?_⟩
  · rw [← stored.depth]
    exact meanings.imp fun _ _ known => known.kept growing
  · have endState := exited.result
    rw [stored.depth] at endState
    by_cases closed : roundFinal (sourceProgram raw) (sourceRel query) start.depth.val = true
    · simpa only [ite_eq_left closed] using endState
    · rw [ite_eq_right closed] at endState ⊢
      obtain ⟨pending, depth, phase, frames, values⟩ := endState
      exact ⟨pending, depth, phase, frames, values⟩

end RwLogVerified.DirectReference
