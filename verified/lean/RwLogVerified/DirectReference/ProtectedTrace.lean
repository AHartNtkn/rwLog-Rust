import RwLogVerified.DirectReference.ProtectedRound
import RwLog.Optimized.EpochLaws

/-! Ordered observations of successive rounds of the extracted reference. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std rwlog_certificate RwLog
open SourceCertificate (RawExpr RawProgram)
open RwLog.Optimized.EpochNormalize (roundSpans roundFinal roundSpans_cover)
open Gate (ReferenceRun)

abbrev RoomAlong (start : machine.Reference) : Prop :=
  ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
    ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max

/-- A finite observation horizon only needs capacity for rounds up to that
depth. The resource premise says nothing about later, possibly unbounded,
protected work. -/
abbrev RoomThrough (start : machine.Reference) (depth : Nat) : Prop :=
  ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
    state.depth.val ≤ depth → ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max

/-- Pinned spans from the consecutive depths represented by a native prefix. -/
def pinnedRounds (P : Program) (q : Rel) (first count : Nat) : List Span :=
  (List.range' first count).flatMap (roundSpans P q)

theorem mem_pinnedRounds {P : Program} {q : Rel} {first count : Nat} {span : Span} :
    span ∈ pinnedRounds P q first count ↔
      ∃ depth, first ≤ depth ∧ depth < first + count ∧ span ∈ roundSpans P q depth := by
  simp only [pinnedRounds, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨depth, ⟨first, last⟩, spans⟩
    exact ⟨depth, first, last, spans⟩
  · rintro ⟨depth, first, last, spans⟩
    exact ⟨depth, ⟨first, last⟩, spans⟩

structure ObservedPrefix (raw : RawProgram) (query : RawExpr) (spell : Nat → Sym)
    (before after : machine.Reference) (status : gate.Status) (rows : List Usize)
    (fuel last steps : Nat) : Prop where
  covered : before.depth.val ≤ last ∧ last ≤ before.depth.val + fuel
  emitted : List.Forall₂ (ConcreteRowAt spell after) rows
    (pinnedRounds (sourceProgram raw) (sourceRel query) before.depth.val (last + 1 - before.depth.val))
  earlier : ∀ depth, before.depth.val ≤ depth → depth < last →
    roundFinal (sourceProgram raw) (sourceRel query) depth = false
  exit : (status = .Complete ∧ roundFinal (sourceProgram raw) (sourceRel query) last = true) ∨
    (status = .Pending ∧ last = before.depth.val + fuel ∧ fuel + 1 ≤ steps ∧
      roundFinal (sourceProgram raw) (sourceRel query) last = false)

private theorem append_rows {spell : Nat → Sym} {state : machine.Reference}
    {r s : List Usize} {a b : List Span}
    (lhs : List.Forall₂ (ConcreteRowAt spell state) r a)
    (rhs : List.Forall₂ (ConcreteRowAt spell state) s b) :
    List.Forall₂ (ConcreteRowAt spell state) (r ++ s) (a ++ b) := by
  induction lhs with
  | nil => exact rhs
  | cons first _ ih => exact .cons first ih

/-- Execute through a finite pinned depth, or stop at the first final round.
The only progress premises are capacities of reached native states. -/
theorem finish_protected_prefix {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (fuel : Nat)
    (room : RoomThrough start (start.depth.val + fuel)) :
    ∃ after steps rows status last, ReferenceRun start steps rows status after ∧
      LeafHeapExtends start after ∧ ObservedPrefix raw query spell start after status rows fuel last steps := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨capacity, depthRoom⟩ := room (.pause start) initial (Nat.le_add_right _ _)
    obtain ⟨after, steps, rows, status, ran, observed⟩ :=
      finish_protected_round checked source bodies root distinct initial arena capacity depthRoom
    refine ⟨after, steps, rows, status, start.depth.val, ran, observed.heap, ⟨le_rfl, by omega⟩, ?_, by omega, ?_⟩
    · have single : start.depth.val + 1 - start.depth.val = 1 := by omega
      simpa [pinnedRounds, single, List.range'_succ] using observed.emitted
    · have exited := observed.exit
      by_cases final : roundFinal (sourceProgram raw) (sourceRel query) start.depth.val = true
      · rw [ite_eq_left final] at exited
        exact .inl ⟨exited.1, final⟩
      · rw [ite_eq_right final] at exited
        exact .inr ⟨exited.1, by omega, observed.worked, Bool.eq_false_iff.mpr final⟩
  | succ fuel ih =>
    obtain ⟨capacity, depthRoom⟩ := room (.pause start) initial (Nat.le_add_right _ _)
    obtain ⟨middle, steps, rows, status, ran, observed⟩ :=
      finish_protected_round checked source bodies root distinct initial arena capacity depthRoom
    have exited := observed.exit
    by_cases final : roundFinal (sourceProgram raw) (sourceRel query) start.depth.val = true
    · rw [ite_eq_left final] at exited
      refine ⟨middle, steps, rows, status, start.depth.val, ran, observed.heap,
        ⟨le_rfl, by omega⟩, ?_, by omega, .inl ⟨exited.1, final⟩⟩
      have single : start.depth.val + 1 - start.depth.val = 1 := by omega
      simpa [pinnedRounds, single, List.range'_succ] using observed.emitted
    · rw [ite_eq_right final] at exited
      obtain ⟨rfl, depth, next⟩ := exited
      have remaining : RoomThrough middle (middle.depth.val + fuel) := by
        intro used emitted state later ready bounded
        exact room (ran.append_pending later) ready (by omega)
      obtain ⟨after, credits, more, status, last, rest, heap, observedRest⟩ :=
        ih (observed.input.symm ▸ source) (by rw [observed.input]; exact bodies)
          (by rw [observed.input]; exact root) next observed.arena remaining
      refine ⟨after, steps + credits, rows ++ more, status, last, ran.append_pending rest,
        observed.heap.trans heap, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · have := observedRest.covered.1
        omega
      · have := observedRest.covered.2
        omega
      · have retained := observed.emitted.imp (fun _ _ known => known.kept heap)
        have result := append_rows retained observedRest.emitted
        have count : last + 1 - start.depth.val = (last + 1 - middle.depth.val) + 1 := by
          have := observedRest.covered.1
          omega
        have layout : pinnedRounds (sourceProgram raw) (sourceRel query) start.depth.val
            (last + 1 - start.depth.val) =
          roundSpans (sourceProgram raw) (sourceRel query) start.depth.val ++
            pinnedRounds (sourceProgram raw) (sourceRel query) middle.depth.val
              (last + 1 - middle.depth.val) := by
          rw [pinnedRounds, count, List.range'_succ, List.flatMap_cons, pinnedRounds, depth]
        rwa [layout]
      · intro d lower upper
        by_cases first : d = start.depth.val
        · rw [first]
          exact Bool.eq_false_iff.mpr final
        · exact observedRest.earlier d (by omega) upper
      · rcases observedRest.exit with complete | ⟨pending, lastDepth, spent, hasMore⟩
        · exact .inl complete
        · exact .inr ⟨pending, by omega, by have := observed.worked; omega, hasMore⟩

end RwLogVerified.DirectReference
