import RwLogVerified.GateBudget

/-! A readback credit can append one node or one guard, never both. -/
namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate
open Runtime.Term (Node)
open SourceCertificate (returnedBind)
open alloc.vec (Vec)

private theorem append_space {nodes recent : Vec Node} {node : Node} {id : Option Usize}
    (ran : rwlog_term.arena.append nodes node = .ok (id, recent)) :
    recent.val.length ≤ nodes.val.length + 1 := by
  cases node <;> simp only [rwlog_term.arena.append] at ran
  all_goals
    repeat' split at ran
  all_goals
    first
    | obtain ⟨_, pushed, returned⟩ := returnedBind ran
      cases Result.ok_injective returned
      simp [vec_push_result pushed]
    | cases Result.ok_injective ran
      exact Nat.le_succ _

private theorem reifier_space {before after : readback.Reifier} {scope : readback.Scope}
    {source : Slice SourceCertificate.TermRecord} {nodes recent : Vec Node} {event : readback.TermStep}
    (ran : before.step scope source nodes = .ok (event, after, recent)) :
    recent.val.length ≤ nodes.val.length + 1 := by
  cases phase : before.phase <;> simp only [readback.Reifier.step, phase] at ran
  case Append view node =>
    obtain ⟨⟨selected, built⟩, appended, recorded⟩ := returnedBind ran
    have same : built = recent := by
      let heap := fun out : readback.TermStep × readback.Reifier × Vec Node => out.2.2
      cases selected with
      | none => exact congrArg heap (Result.ok_injective recorded)
      | some id =>
        obtain ⟨_, _, physical⟩ := returnedBind recorded
        exact congrArg heap (Result.ok_injective physical)
    rw [← same]
    exact append_space appended
  case Memo root cursor =>
    rw [Runtime.Term.slice_get_list, bind_ok] at ran
    cases stored : before.memo.deref.val[cursor.val]? with
    | none =>
      rw [stored] at ran
      cases Result.ok_injective ran
      exact Nat.le_succ _
    | some pair =>
      obtain ⟨key, id⟩ := pair
      rw [stored] at ran
      let miss := do
        let i ← cursor + 1#usize
        ok (readback.TermStep.Pending, { before with phase := .Memo root i }, nodes)
      let hit := do
        let v ← before.values.push id
        ok (readback.TermStep.Pending, { before with phase := .Stack, values := v }, nodes)
      change (if key.term = root.term then
        if key.offset = root.offset then hit else miss
        else miss) = .ok (event, after, recent) at ran
      repeat' split at ran
      all_goals
        obtain ⟨_, _, final⟩ := returnedBind ran
        cases Result.ok_injective final
        exact Nat.le_succ _
  all_goals
    repeat' first
    | obtain ⟨_, _, tail⟩ := returnedBind ran
      clear ran
      rename' tail => ran
    | split at ran
    | casesm _ × _
    | (conv at ran => lhs; whnf); split at ran
  all_goals
    have same : nodes = recent := congrArg
      (fun out : readback.TermStep × readback.Reifier × Vec Node => out.2.2)
      (Result.ok_injective ran)
    rw [← same]
    exact Nat.le_succ _

theorem reader_space (before after : readback.Readback) (input : machine.Input)
    (nodes recent : Vec Node) (guards kept : Vec Usize) (observed : readback.ReadStep)
    (returned : before.step input nodes guards = .ok (observed, after, recent, kept)) :
    recent.val.length + kept.val.length ≤ nodes.val.length + guards.val.length + 1 := by
  cases active : before.append_guard
  case some pair =>
    obtain ⟨term, scan⟩ := pair
    simp only [readback.Readback.step, active] at returned
    change (if scan = guards.len then do
        let storage ← guards.push term
        ok (readback.ReadStep.Pending, { before with append_guard := none }, nodes, storage)
      else do
        let found ← Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) guards scan
        if found = term then ok (readback.ReadStep.Pending, { before with append_guard := none }, nodes, guards)
        else do
          let next ← scan + 1#usize
          ok (readback.ReadStep.Pending, { before with append_guard := some (term, next) }, nodes, guards)) =
      .ok (observed, after, recent, kept) at returned
    split at returned
    · obtain ⟨_, pushed, final⟩ := returnedBind returned
      cases Result.ok_injective final
      simp [vec_push_result pushed, Nat.add_assoc]
    · obtain ⟨_, _, scanned⟩ := returnedBind returned
      split at scanned
      · cases Result.ok_injective scanned
        exact Nat.le_succ _
      · obtain ⟨_, _, final⟩ := returnedBind scanned
        cases Result.ok_injective final
        exact Nat.le_succ _
  simp only [readback.Readback.step, active] at returned
  repeat' first
  | obtain ⟨value, checked, rest⟩ := returnedBind returned
    clear returned
    rename' rest => returned
  | split at returned
  | casesm _ × _
  | (conv at returned => lhs; whnf); split at returned
  all_goals
    have heaps := congrArg
      (fun out : readback.ReadStep × readback.Readback × Vec Node × Vec Usize => out.2.2)
      (Result.ok_injective returned)
    obtain ⟨sameNodes, sameGuards⟩ := Prod.mk.inj heaps
    rw [← sameNodes, ← sameGuards, Nat.add_right_comm nodes.val.length guards.val.length 1]
    apply Nat.add_le_add_right
    first
    | exact Nat.le_succ _
    | exact reifier_space (by assumption)

end RwLogVerified.DirectReference
