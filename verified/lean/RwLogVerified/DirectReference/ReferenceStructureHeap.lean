import RwLogVerified.DirectReference.LeafHeap

/-! Successful structural cursor steps leave the reference's input and
all three heap vectors exactly intact. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

/-- Only data used by the interpretation of already stored rows. -/
abbrev ReferenceHeapSame (before after : machine.Reference) : Prop :=
  after.input = before.input ∧ after.nodes = before.nodes ∧
  after.guards = before.guards ∧ after.rows = before.rows

theorem ReferenceHeapSame.extends {before after : machine.Reference}
    (same : ReferenceHeapSame before after) : LeafHeapExtends before after := by
  obtain ⟨_, nodes, guards, rows⟩ := same
  exact ⟨nodes.symm ▸ .refl _, guards.symm ▸ .refl _, rows.symm ▸ .refl _⟩

/- Split successful reads and branches of an extracted function. -/
set_option hygiene false in
local macro "split_result" : tactic => `(tactic|
  repeat' first
  | obtain ⟨value, exactRead, tail⟩ := SourceCertificate.returnedBind executed
    clear executed
    rename' tail => executed
  | split at executed
  | casesm _ × _
  | (conv at executed => lhs; whnf); split at executed)

private theorem kept_by_frame {before after : machine.Reference} {frame : machine.Frame}
    (executed : before.replace_frame frame = .ok after) : ReferenceHeapSame before after := by
  unfold machine.Reference.replace_frame at executed
  obtain ⟨index, _, indexed⟩ := SourceCertificate.returnedBind executed
  obtain ⟨⟨value, update⟩, _, final⟩ := SourceCertificate.returnedBind indexed
  cases Result.ok_injective final
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem kept_by_finish {before after : machine.Reference} {first : Usize} {event : machine.Step}
    (executed : before.finish first = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.finish at executed
  obtain ⟨values, _, stored⟩ := SourceCertificate.returnedBind executed
  obtain ⟨⟨frame, frames⟩, _, final⟩ := SourceCertificate.returnedBind stored
  cases Result.ok_injective final
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem singleton_heap_same {before after : machine.Reference} {product : machine.Product} {event : machine.Step}
    (executed : before.singleton product = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.singleton at executed
  obtain ⟨products, _, final⟩ := SourceCertificate.returnedBind executed
  have same := kept_by_finish final
  exact same

private theorem kept_by_binary {before after : machine.Reference} {visit : machine.Visit}
    {op : machine.Binary} {left right : Usize} {event : machine.Step}
    (executed : before.binary visit op left right = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.binary at executed
  obtain ⟨moved, modified, advance⟩ := SourceCertificate.returnedBind executed
  obtain ⟨frames, _, pushed⟩ := SourceCertificate.returnedBind advance
  obtain ⟨next, _, final⟩ := SourceCertificate.returnedBind pushed
  cases Result.ok_injective final
  have same := kept_by_frame modified
  exact same

theorem commit_heap_same {before after : machine.Reference} {pair : machine.Cross}
    {product : Option machine.Product} {event : machine.Step}
    (executed : before.commit pair product = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.commit at executed
  cases product <;> obtain ⟨intermediate, initial, continued⟩ := SourceCertificate.returnedBind executed
  all_goals
    first
    | cases Result.ok_injective initial
    | obtain ⟨products, _, assigned⟩ := SourceCertificate.returnedBind initial
      cases Result.ok_injective assigned
    obtain ⟨_, _, withCursor⟩ := SourceCertificate.returnedBind continued
    obtain ⟨⟨_, _⟩, _, replacing⟩ := SourceCertificate.returnedBind withCursor
    obtain ⟨_, moved, final⟩ := SourceCertificate.returnedBind replacing
    cases Result.ok_injective final
    have same := kept_by_frame moved
    exact same

private theorem kept_by_span {before after : machine.Reference} {visit : machine.Visit}
    {left right first stop : Usize} {event : machine.Step}
    (executed : before.span visit left right first stop = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.span at executed
  obtain ⟨⟨forward, backward⟩, _, looked⟩ := SourceCertificate.returnedBind executed
  obtain ⟨existing, _, selected⟩ := SourceCertificate.returnedBind looked
  cases existing with
  | some id => exact singleton_heap_same selected
  | none =>
    dsimp only at selected
    split at selected
    · cases Result.ok_injective selected
      exact ⟨rfl, rfl, rfl, rfl⟩
    · split at selected
      · cases Result.ok_injective selected
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨⟨l, r⟩, _, ports⟩ := SourceCertificate.returnedBind selected
        obtain ⟨_, _, leftPort⟩ := SourceCertificate.returnedBind ports
        obtain ⟨_, _, rightPort⟩ := SourceCertificate.returnedBind leftPort
        obtain ⟨_, _, guardRange⟩ := SourceCertificate.returnedBind rightPort
        obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind guardRange
        cases Result.ok_injective final
        exact ⟨rfl, rfl, rfl, rfl⟩

private theorem kept_by_combine {before after : machine.Reference} {op : machine.Binary} {event : machine.Step}
    (executed : before.combine op = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.combine at executed
  obtain ⟨⟨right, stack⟩, _, remaining⟩ := SourceCertificate.returnedBind executed
  cases right with
  | none => cases Result.ok_injective remaining; exact ⟨rfl, rfl, rfl, rfl⟩
  | some right =>
    obtain ⟨⟨left, stack⟩, _, remain⟩ := SourceCertificate.returnedBind remaining
    cases left with
    | none => cases Result.ok_injective remain; exact ⟨rfl, rfl, rfl, rfl⟩
    | some left =>
      obtain ⟨frame, _, replacing⟩ := SourceCertificate.returnedBind remain
      obtain ⟨_, moved, final⟩ := SourceCertificate.returnedBind replacing
      cases Result.ok_injective final
      have same := kept_by_frame moved
      exact same

private theorem kept_by_union {before after : machine.Reference} {left right : machine.Range}
    {output : Usize} {event : machine.Step}
    (executed : before.union left right output = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.union at executed
  split at executed
  · obtain ⟨_, _, push⟩ := SourceCertificate.returnedBind executed
    obtain ⟨_, _, tick⟩ := SourceCertificate.returnedBind push
    obtain ⟨_, _, replace⟩ := SourceCertificate.returnedBind tick
    obtain ⟨_, replaced, last⟩ := SourceCertificate.returnedBind replace
    cases Result.ok_injective last
    have same := kept_by_frame replaced
    exact same
  · split at executed
    · obtain ⟨_, _, push⟩ := SourceCertificate.returnedBind executed
      obtain ⟨_, _, tick⟩ := SourceCertificate.returnedBind push
      obtain ⟨_, _, replace⟩ := SourceCertificate.returnedBind tick
      obtain ⟨_, replaced, last⟩ := SourceCertificate.returnedBind replace
      cases Result.ok_injective last
      have same := kept_by_frame replaced
      exact same
    · exact kept_by_finish executed

private theorem kept_by_cross {before after : machine.Reference} {pair : machine.Cross} {event : machine.Step}
    (executed : before.cross pair = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.cross at executed
  repeat' first
  | solve
    | exact kept_by_finish executed
    | exact commit_heap_same executed
    | cases Result.ok_injective executed; exact ⟨rfl, rfl, rfl, rfl⟩
  | obtain ⟨value, exactRead, tail⟩ := SourceCertificate.returnedBind executed
    clear executed
    rename' tail => executed
  | split at executed

private theorem kept_by_visit {before after : machine.Reference} {visit : machine.Visit} {event : machine.Step}
    (executed : before.visit visit = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.visit at executed
  obtain ⟨slot, _, selected⟩ := SourceCertificate.returnedBind executed
  cases slot with
  | none =>
    cases Result.ok_injective selected
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some ins =>
    cases ins with
    | Zero => exact kept_by_finish selected
    | Span _ _ _ => exact kept_by_span selected
    | Or _ _ | And _ _ => exact kept_by_binary selected
    | Seq _ _ =>
      obtain ⟨⟨_, _⟩, _, hosts⟩ := SourceCertificate.returnedBind selected
      exact kept_by_binary hosts
    | Conv _ =>
      obtain ⟨_, moved, final⟩ := SourceCertificate.returnedBind selected
      cases Result.ok_injective final
      exact kept_by_frame moved
    | Call _ =>
      dsimp only at selected
      split at selected
      · exact singleton_heap_same selected
      · obtain ⟨body, _, target⟩ := SourceCertificate.returnedBind selected
        cases body with
        | none =>
          cases Result.ok_injective target
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some _ =>
          obtain ⟨_, _, stepping⟩ := SourceCertificate.returnedBind target
          obtain ⟨_, moved, final⟩ := SourceCertificate.returnedBind stepping
          cases Result.ok_injective final
          exact kept_by_frame moved

theorem normalize_heap_same {before after : machine.Reference} {event : machine.Step}
    (executed : before.normalize = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.normalize at executed
  obtain ⟨empty, _, routed⟩ := SourceCertificate.returnedBind executed
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at routed
    obtain ⟨_, _, indexed⟩ := SourceCertificate.returnedBind routed
    obtain ⟨frame, _, action⟩ := SourceCertificate.returnedBind indexed
    cases frame
    · exact kept_by_visit action
    · exact kept_by_combine action
    · exact kept_by_union action
    · exact kept_by_cross action
  | true =>
    simp only [ite_true] at routed
    obtain ⟨⟨item, _⟩, _, checked⟩ := SourceCertificate.returnedBind routed
    cases item <;> cases Result.ok_injective checked <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem match_heap_same {before after : machine.Reference} {event : machine.Step}
    {job : rwlog_term.direct.Unifier} {input : machine.MatchInput}
    (executed : before.match_step job input = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.match_step at executed
  obtain ⟨⟨status, _⟩, _, processed⟩ := SourceCertificate.returnedBind executed
  cases status with
  | NoSolution =>
    change before.commit input.pair none = .ok (event, after) at processed
    exact commit_heap_same processed
  | Pending | Malformed => cases Result.ok_injective processed; exact ⟨rfl, rfl, rfl, rfl⟩
  | Solved =>
    cases operation : input.pair.operation
    all_goals simp only [operation] at processed
    case Union => cases Result.ok_injective processed; exact ⟨rfl, rfl, rfl, rfl⟩
    all_goals
      obtain ⟨_, _, next⟩ := SourceCertificate.returnedBind processed
      obtain ⟨_, _, saved⟩ := SourceCertificate.returnedBind next
      obtain ⟨_, _, left⟩ := SourceCertificate.returnedBind saved
      obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind left
      cases Result.ok_injective final
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem emit_heap_same {before after : machine.Reference} {event : machine.Step} {products : machine.Range} {closed : Bool}
    (executed : before.emit products closed = .ok (event, after)) : ReferenceHeapSame before after := by
  unfold machine.Reference.emit at executed
  split_result
  all_goals cases Result.ok_injective executed; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Assembling either a leaf or a fusion first pushes the actual row.
The following cache/product update keeps the new heap intact. -/
theorem append_row_heap_receipt {before after : machine.Reference} {event : machine.Step}
    {how : machine.ReadFor} {row : machine.Row}
    (executed : before.append_row how row = .ok (event, after)) :
    ∃ rows, before.rows.push row = .ok rows ∧ ReferenceHeapSame { before with rows } after := by
  unfold machine.Reference.append_row at executed
  obtain ⟨rows, appended, committed⟩ := SourceCertificate.returnedBind executed
  refine ⟨rows, appended, ?_⟩
  cases how with
  | Leaf visit =>
    obtain ⟨⟨_, _⟩, _, located⟩ := SourceCertificate.returnedBind committed
    obtain ⟨⟨_, _⟩, _, selected⟩ := SourceCertificate.returnedBind located
    obtain ⟨⟨_, _⟩, _, final⟩ := SourceCertificate.returnedBind selected
    have held := singleton_heap_same final
    exact held
  | Fuse pair =>
    obtain ⟨_, _, next⟩ := SourceCertificate.returnedBind committed
    obtain ⟨_, _, shapes⟩ := SourceCertificate.returnedBind next
    obtain ⟨_, _, final⟩ := SourceCertificate.returnedBind shapes
    exact commit_heap_same final

end RwLogVerified.DirectReference
