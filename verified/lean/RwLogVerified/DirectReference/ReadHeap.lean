import RwLogVerified.DirectReference.GuardCredit
import RwLogVerified.DirectReference.LeafHeap

/-! Every successful protected reader step retains the node and guard
prefixes, even when its semantic event reports malformed input. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open Runtime.Term (Node)

private theorem reifier_growth (before after : readback.Reifier) (scope : readback.Scope)
    (source : Slice SourceCertificate.TermRecord) (nodes recent : alloc.vec.Vec Node) (termEvent : readback.TermStep)
    (returned : before.step scope source nodes = .ok (termEvent, after, recent)) :
    Appends nodes.val recent.val ∧ (Topological nodes.deref → Topological recent.deref) := by
  have unchanged (same : nodes = recent) :
      Appends nodes.val recent.val ∧ (Topological nodes.deref → Topological recent.deref) := by
    subst recent
    exact ⟨.refl _, id⟩
  unfold readback.Reifier.step at returned
  cases phase : before.phase <;> simp only [phase] at returned
  case Append view node =>
    obtain ⟨⟨selected, built⟩, checked, recorded⟩ := SourceCertificate.returnedBind returned
    have same : built = recent := by
      let heap := fun out : readback.TermStep × readback.Reifier × alloc.vec.Vec Node => out.2.2
      cases selected with
      | none => exact congrArg heap (Result.ok_injective recorded)
      | some id =>
        obtain ⟨_, _, physical⟩ := SourceCertificate.returnedBind recorded
        exact congrArg heap (Result.ok_injective physical)
    subst recent
    obtain ⟨retained, topo⟩ := arena_append_keeps checked
    exact ⟨Appends.of_prefix retained, topo⟩
  case Memo root cursor =>
    rw [Runtime.Term.slice_get_list, bind_ok] at returned
    cases seen : before.memo.deref.val[cursor.val]? with
    | none =>
      rw [seen] at returned
      have same : nodes = recent := congrArg (fun out : readback.TermStep × readback.Reifier × alloc.vec.Vec Node =>
        out.2.2) (Result.ok_injective returned)
      exact unchanged same
    | some pair =>
      obtain ⟨key, id⟩ := pair
      rw [seen] at returned
      change (if key.term = root.term then
        if key.offset = root.offset then do
          let v ← alloc.vec.Vec.push before.values id
          ok (readback.TermStep.Pending, { before with phase := .Stack, values := v }, nodes)
        else do
          let i ← cursor + 1#usize
          ok (readback.TermStep.Pending, { before with phase := .Memo root i }, nodes)
        else do
          let i ← cursor + 1#usize
          ok (readback.TermStep.Pending, { before with phase := .Memo root i }, nodes)) =
        .ok (termEvent, after, recent) at returned
      split at returned
      · split at returned
        all_goals
          obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind returned
          have same : nodes = recent := congrArg (fun out : readback.TermStep × readback.Reifier × alloc.vec.Vec Node =>
            out.2.2) (Result.ok_injective final)
          exact unchanged same
      · obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind returned
        have same : nodes = recent := congrArg (fun out : readback.TermStep × readback.Reifier × alloc.vec.Vec Node =>
          out.2.2) (Result.ok_injective final)
        exact unchanged same
  all_goals
    repeat' first
    | obtain ⟨value, checked, rest⟩ := SourceCertificate.returnedBind returned
      clear returned
      rename' rest => returned
    | split at returned
    | casesm _ × _
    | (conv at returned => lhs; whnf); split at returned
    all_goals
      have output := Result.ok_injective returned
      have same : nodes = recent := congrArg (fun out : readback.TermStep × readback.Reifier × alloc.vec.Vec Node => out.2.2) output
      exact unchanged same

private theorem pending_guard_appends (before after : readback.Readback) (input : machine.Input)
    (nodes recent : alloc.vec.Vec Node) (guards kept : alloc.vec.Vec Usize) (observed : readback.ReadStep)
    (term scan : Usize) (active : before.append_guard = some (term, scan))
    (returned : before.step input nodes guards = .ok (observed, after, recent, kept)) :
    observed = .Pending ∧ recent = nodes ∧ Appends guards.val kept.val := by
  simp only [readback.Readback.step, active] at returned
  change (if scan = guards.len then do
      let storage ← alloc.vec.Vec.push guards term
      ok (readback.ReadStep.Pending, { before with append_guard := none }, nodes, storage)
    else do
      let found ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) guards scan
      if found = term then ok (readback.ReadStep.Pending, { before with append_guard := none }, nodes, guards)
      else do
        let next ← scan + 1#usize
        ok (readback.ReadStep.Pending, { before with append_guard := some (term, next) }, nodes, guards)) =
    .ok (observed, after, recent, kept) at returned
  split at returned
  · obtain ⟨storage, pushed, final⟩ := SourceCertificate.returnedBind returned
    cases Result.ok_injective final
    exact ⟨rfl, rfl, [term], vec_push_result pushed⟩
  · obtain ⟨found, _, registered⟩ := SourceCertificate.returnedBind returned
    split at registered
    · cases Result.ok_injective registered
      exact ⟨rfl, rfl, .refl _⟩
    · obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind registered
      cases Result.ok_injective final
      exact ⟨rfl, rfl, .refl _⟩

private theorem reader_growth (before after : readback.Readback) (input : machine.Input)
    (nodes recent : alloc.vec.Vec Node) (guards kept : alloc.vec.Vec Usize) (observed : readback.ReadStep)
    (returned : before.step input nodes guards = .ok (observed, after, recent, kept)) :
    Appends nodes.val recent.val ∧ Appends guards.val kept.val ∧
      (Topological nodes.deref → Topological recent.deref) := by
  cases active : before.append_guard
  case some pair =>
    obtain ⟨term, scan⟩ := pair
    obtain ⟨_, rfl, stays⟩ := pending_guard_appends before after input nodes recent guards kept observed term scan active returned
    exact ⟨.refl _, stays, id⟩
  simp only [readback.Readback.step, active] at returned
  repeat' first
  | obtain ⟨value, checked, rest⟩ := SourceCertificate.returnedBind returned
    clear returned
    rename' rest => returned
  | split at returned
  | casesm _ × _
  | (conv at returned => lhs; whnf); split at returned
  all_goals
    have output := Result.ok_injective returned
    have sameNodes := congrArg (fun out : readback.ReadStep × readback.Readback × alloc.vec.Vec Node × alloc.vec.Vec Usize => out.2.2.1) output
    have sameGuards := congrArg (fun out : readback.ReadStep × readback.Readback × alloc.vec.Vec Node × alloc.vec.Vec Usize => out.2.2.2) output
    dsimp only at sameNodes sameGuards
    have nodeGrowth : Appends nodes.val recent.val ∧
        (Topological nodes.deref → Topological recent.deref) := by
      rw [← sameNodes]
      first
      | exact ⟨.refl _, id⟩
      | exact reifier_growth _ _ _ _ _ _ _ (by assumption)
    refine ⟨nodeGrowth.1, ?_, nodeGrowth.2⟩
    rw [← sameGuards]
    exact .refl _

/-- The only reader writes append a node descriptor or a guard handle. -/
theorem reader_appends (before after : readback.Readback) (input : machine.Input)
    (nodes recent : alloc.vec.Vec Node) (guards kept : alloc.vec.Vec Usize) (observed : readback.ReadStep)
    (returned : before.step input nodes guards = .ok (observed, after, recent, kept)) :
    Appends nodes.val recent.val ∧ Appends guards.val kept.val := by
  obtain ⟨nodeGrowth, guardGrowth, _⟩ := reader_growth before after input nodes recent guards kept observed returned
  exact ⟨nodeGrowth, guardGrowth⟩

/-- A reader cannot append an application with a forward edge, even when
its input is untyped or a later transition reports malformed data. -/
theorem reader_appends_topological {before after : readback.Readback} {input : machine.Input}
    {nodes recent : alloc.vec.Vec Node} {guards kept : alloc.vec.Vec Usize} {observed : readback.ReadStep}
    (topo : Topological nodes.deref)
    (returned : before.step input nodes guards = .ok (observed, after, recent, kept)) :
    Topological recent.deref :=
  (reader_growth before after input nodes recent guards kept observed returned).2.2 topo

theorem ReadRun.appends {input : machine.Input} {first after : readback.Readback}
    {nodes recent : alloc.vec.Vec Node} {guards kept : alloc.vec.Vec Usize} {n : Nat}
    (run : ReadRun input first nodes guards n after recent kept) :
    Appends nodes.val recent.val ∧ Appends guards.val kept.val := by
  induction run with
  | root => exact ⟨.refl _, .refl _⟩
  | step _ taken ih =>
    have retained := reader_appends _ _ _ _ _ _ _ _ taken
    exact ⟨ih.1.trans retained.1, ih.2.trans retained.2⟩

end RwLogVerified.DirectReference
