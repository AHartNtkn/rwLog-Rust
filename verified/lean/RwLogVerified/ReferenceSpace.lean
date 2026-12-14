import RwLogVerified.GateBudget
import RwLogVerified.ReaderSpace

/-! Growth of the protected evaluator's persistent vectors per successful
step. The immutable input and the current phase's scratch space are separate. -/
namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open alloc.vec (Vec)

def resident (r : machine.Reference) : Nat :=
  r.nodes.val.length + r.guards.val.length + r.rows.val.length + r.cached_leaves.val.length +
    r.frames.val.length + r.products.val.length + r.values.val.length

private theorem push_length {α : Type} {a b : Vec α} {item : α} (run : a.push item = .ok b) :
    b.val.length = a.val.length + 1 := by simp [vec_push_result run]

private theorem resize_length {α : Type} {a b : Vec α} {item : α} {n : Usize}
    {inst : core.clone.Clone α} (run : Vec.resize inst a n item = .ok b) : b.val.length = n.val := by
  unfold Vec.resize at run
  split at run
  · cases Result.ok_injective run
    simp
  · obtain ⟨_, _, tail⟩ := returnedBind run
    cases Result.ok_injective tail
    simp

private theorem mut_length {α : Type} {a : Vec α} {item : α} {n : Usize} {back : α → Vec α}
    (run : Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) a n = .ok (item, back))
    (value : α) : (back value).val.length = a.val.length := by
  rw [Vec.index_mut_slice_index, Vec.index_mut_usize] at run
  obtain ⟨_, _, tail⟩ := returnedBind run
  cases Result.ok_injective tail
  simp

private theorem pop_length {α : Type} {a b : Vec α} {item : Option α} {inst : core.marker.Copy α}
    (run : readback.take_last inst a = .ok (item, b)) : b.val.length ≤ a.val.length := by
  unfold readback.take_last at run
  obtain ⟨_, _, branch⟩ := returnedBind run
  split at branch
  · cases Result.ok_injective branch
    exact le_rfl
  · obtain ⟨n, sub, rest⟩ := returnedBind branch
    obtain ⟨_, _, next⟩ := returnedBind rest
    obtain ⟨_, resized, tail⟩ := returnedBind next
    cases Result.ok_injective tail
    have diff := UScalar.sub_equiv a.len 1#usize
    rw [sub] at diff
    rw [resize_length resized]
    exact (Nat.le_add_right _ _).trans_eq diff.2.1.symm

variable {before after : machine.Reference} {event : machine.Step}

private theorem frame_size {frame : machine.Frame}
    (run : before.replace_frame frame = .ok after) : resident after = resident before := by
  unfold machine.Reference.replace_frame at run
  obtain ⟨_, _, indexed⟩ := returnedBind run
  obtain ⟨⟨_, _⟩, written, final⟩ := returnedBind indexed
  cases Result.ok_injective final
  simp only [resident, mut_length written]

private theorem finish_size {first : Usize}
    (run : before.finish first = .ok (event, after)) : resident after ≤ resident before + 1 := by
  unfold machine.Reference.finish at run
  obtain ⟨_, pushed, stored⟩ := returnedBind run
  obtain ⟨⟨_, _⟩, popped, final⟩ := returnedBind stored
  cases Result.ok_injective final
  simp only [resident, push_length pushed]
  have := pop_length popped
  omega

private theorem singleton_size {product : machine.Product}
    (run : before.singleton product = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.singleton at run
  obtain ⟨_, pushed, final⟩ := returnedBind run
  have h := finish_size final
  simp only [resident, push_length pushed] at h ⊢
  omega

private theorem binary_size {visit : machine.Visit} {op : machine.Binary} {left right : Usize}
    (run : before.binary visit op left right = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.binary at run
  obtain ⟨moved, modified, advance⟩ := returnedBind run
  obtain ⟨_, push, pushed⟩ := returnedBind advance
  obtain ⟨_, push', final⟩ := returnedBind pushed
  cases Result.ok_injective final
  rw [← frame_size modified]
  simp only [resident, push_length push', push_length push]
  omega

private theorem commit_size {pair : machine.Cross} {product : Option machine.Product}
    (run : before.commit pair product = .ok (event, after)) : resident after ≤ resident before + 1 := by
  unfold machine.Reference.commit at run
  obtain ⟨mid, initial, continued⟩ := returnedBind run
  obtain ⟨_, _, withCursor⟩ := returnedBind continued
  obtain ⟨⟨_, _⟩, _, replacing⟩ := returnedBind withCursor
  obtain ⟨_, moved, final⟩ := returnedBind replacing
  cases Result.ok_injective final
  rw [frame_size moved]
  cases product with
  | none => cases Result.ok_injective initial; omega
  | some _ =>
    obtain ⟨_, pushed, assigned⟩ := returnedBind initial
    cases Result.ok_injective assigned
    simp only [resident, push_length pushed]
    omega

private theorem span_size {visit : machine.Visit}
    {left right first stop : Usize}
    (executed : before.span visit left right first stop = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.span at executed
  obtain ⟨⟨forward, backward⟩, _, looked⟩ := returnedBind executed
  obtain ⟨existing, _, selected⟩ := returnedBind looked
  cases existing with
  | some id => exact singleton_size selected
  | none =>
    dsimp only at selected
    split at selected
    · cases Result.ok_injective selected
      simp [resident]
    · split at selected
      · cases Result.ok_injective selected
        simp [resident]
      · obtain ⟨⟨l, r⟩, _, ports⟩ := returnedBind selected
        obtain ⟨_, _, leftPort⟩ := returnedBind ports
        obtain ⟨_, _, rightPort⟩ := returnedBind leftPort
        obtain ⟨_, _, guardRange⟩ := returnedBind rightPort
        obtain ⟨_, _, final⟩ := returnedBind guardRange
        cases Result.ok_injective final
        simp [resident]

private theorem combine_size {op : machine.Binary}
    (run : before.combine op = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.combine at run
  obtain ⟨⟨right, stack⟩, pop, remaining⟩ := returnedBind run
  have lr := pop_length pop
  cases right with
  | none => cases Result.ok_injective remaining; simp only [resident]; omega
  | some right =>
    obtain ⟨⟨left, stack'⟩, pop', remain⟩ := returnedBind remaining
    have ll := pop_length pop'
    cases left with
    | none => cases Result.ok_injective remain; simp only [resident]; omega
    | some left =>
      obtain ⟨_, _, replacing⟩ := returnedBind remain
      obtain ⟨_, moved, final⟩ := returnedBind replacing
      cases Result.ok_injective final
      rw [frame_size moved]
      simp only [resident]
      omega

private theorem union_size {left right : machine.Range} {output : Usize}
    (run : before.union left right output = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.union at run
  split at run
  case' isFalse =>
    split at run
    case isFalse => exact (finish_size run).trans (by omega)
  all_goals
    obtain ⟨_, _, push⟩ := returnedBind run
    obtain ⟨_, pushed, tick⟩ := returnedBind push
    obtain ⟨_, _, replace⟩ := returnedBind tick
    obtain ⟨_, replaced, last⟩ := returnedBind replace
    cases Result.ok_injective last
    rw [frame_size replaced]
    simp only [resident, push_length pushed]
    omega

private theorem cross_size {pair : machine.Cross}
    (executed : before.cross pair = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.cross at executed
  repeat' first
  | solve
    | exact (finish_size executed).trans (by omega)
    | exact (commit_size executed).trans (by omega)
    | cases Result.ok_injective executed; simp [resident]
  | obtain ⟨value, exactRead, tail⟩ := returnedBind executed
    clear executed
    rename' tail => executed
  | split at executed

private theorem visit_size {visit : machine.Visit}
    (executed : before.visit visit = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.visit at executed
  obtain ⟨slot, _, selected⟩ := returnedBind executed
  cases slot with
  | none =>
    cases Result.ok_injective selected
    simp [resident]
  | some ins =>
    cases ins with
    | Zero => exact (finish_size selected).trans (by omega)
    | Span _ _ _ => exact span_size selected
    | Or _ _ | And _ _ => exact binary_size selected
    | Seq _ _ =>
      obtain ⟨⟨_, _⟩, _, hosts⟩ := returnedBind selected
      exact binary_size hosts
    | Conv _ =>
      obtain ⟨_, moved, final⟩ := returnedBind selected
      cases Result.ok_injective final
      rw [frame_size moved]; omega
    | Call _ =>
      dsimp only at selected
      split at selected
      · exact singleton_size selected
      · obtain ⟨body, _, target⟩ := returnedBind selected
        cases body with
        | none =>
          cases Result.ok_injective target
          simp [resident]
        | some _ =>
          obtain ⟨_, _, stepping⟩ := returnedBind target
          obtain ⟨_, moved, final⟩ := returnedBind stepping
          cases Result.ok_injective final
          rw [frame_size moved]; omega

private theorem normalize_size
    (executed : before.normalize = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.normalize at executed
  obtain ⟨empty, _, routed⟩ := returnedBind executed
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at routed
    obtain ⟨_, _, indexed⟩ := returnedBind routed
    obtain ⟨frame, _, action⟩ := returnedBind indexed
    cases frame
    · exact visit_size action
    · exact combine_size action
    · exact union_size action
    · exact cross_size action
  | true =>
    simp only [ite_true] at routed
    obtain ⟨⟨item, _⟩, popped, checked⟩ := returnedBind routed
    have := pop_length popped
    cases item <;> cases Result.ok_injective checked <;> simp only [resident] <;> omega

private theorem match_size
    {job : rwlog_term.direct.Unifier} {input : machine.MatchInput}
    (executed : before.match_step job input = .ok (event, after)) : resident after ≤ resident before + 2 := by
  unfold machine.Reference.match_step at executed
  obtain ⟨⟨status, _⟩, _, processed⟩ := returnedBind executed
  cases status with
  | NoSolution =>
    change before.commit input.pair none = .ok (event, after) at processed
    exact (commit_size processed).trans (by omega)
  | Pending | Malformed => cases Result.ok_injective processed; simp [resident]
  | Solved =>
    obtain ⟨_, _, bound⟩ := returnedBind processed
    obtain ⟨reader, _, final⟩ := returnedBind bound
    cases reader <;> cases Result.ok_injective final <;> simp [resident]

private theorem emit_size {products : machine.Range} {closed : Bool}
    (run : before.emit products closed = .ok (event, after)) : resident after ≤ resident before + 1 := by
  unfold machine.Reference.emit at run
  split at run
  · obtain ⟨_, _, next⟩ := returnedBind run
    obtain ⟨item, _, last⟩ := returnedBind next
    cases item <;> cases Result.ok_injective last <;> simp [resident]
  · split at run
    · cases Result.ok_injective run; simp [resident]
    obtain ⟨depth, _, next⟩ := returnedBind run
    cases depth with
    | none => cases Result.ok_injective next; simp [resident]
    | some _ =>
      obtain ⟨_, resized, push⟩ := returnedBind next
      obtain ⟨_, pushed, done⟩ := returnedBind push
      cases Result.ok_injective done
      simp only [resident, resize_length resized, push_length pushed]
      have z : (0#usize).val = 0 := rfl
      omega

private theorem append_size {how : machine.ReadFor} {row : machine.Row}
    (run : before.append_row how row = .ok (event, after)) : resident after ≤ resident before + 3 := by
  unfold machine.Reference.append_row at run
  obtain ⟨_, pushed, committed⟩ := returnedBind run
  cases how with
  | Leaf visit =>
    obtain ⟨⟨_, _⟩, _, located⟩ := returnedBind committed
    obtain ⟨⟨_, _⟩, _, selected⟩ := returnedBind located
    obtain ⟨⟨_, _⟩, written, final⟩ := returnedBind selected
    have bound := singleton_size final
    simp only [resident, push_length pushed, mut_length written] at bound ⊢
    omega
  | Fuse pair =>
    obtain ⟨_, _, next⟩ := returnedBind committed
    obtain ⟨_, _, shapes⟩ := returnedBind next
    obtain ⟨_, _, final⟩ := returnedBind shapes
    have bound := commit_size final
    simp only [resident, push_length pushed] at bound ⊢
    omega

private theorem read_size {reader : readback.Readback} {how : machine.ReadFor}
    (run : before.read_step reader how = .ok (event, after)) : resident after ≤ resident before + 4 := by
  unfold machine.Reference.read_step at run
  obtain ⟨⟨status, _, _, _⟩, read, done⟩ := returnedBind run
  have h := reader_space _ _ _ _ _ _ _ _ read
  cases status with
  | Pending | Malformed =>
    cases Result.ok_injective done
    simp only [resident]
    omega
  | Ready _ =>
    have bound := append_size done
    simp only [resident] at bound ⊢
    omega

private theorem unpack {A B : Type} {call : Result (A × B)} {a : A} {b : B}
    (returned : (do
      let (response, state) ← call
      ok (state, response)) = .ok (b, a)) : call = .ok (a, b) := by
  obtain ⟨⟨response, state⟩, executed, same⟩ := returnedBind returned
  cases Result.ok_injective same
  exact executed

theorem resident_step {r r' : machine.Reference} {e : machine.Step}
    (tick : r.step = .ok (e,r')) : resident r' ≤ resident r + 4 := by
  simp only [machine.Reference.step, core.mem.replace] at tick
  obtain ⟨⟨middle, status⟩, dispatched, finished⟩ := returnedBind tick
  have bound : resident middle ≤ resident r + 4 := by
    change resident middle ≤ resident { r with phase := .Normalize } + 4
    cases phase : r.phase
    all_goals simp only [phase] at dispatched
    case Normalize =>
      have tick := unpack dispatched
      exact (normalize_size tick).trans (Nat.add_le_add_left (by decide) _)
    case Matching =>
      have tick := unpack dispatched
      exact (match_size tick).trans (Nat.add_le_add_left (by decide) _)
    case Emitting =>
      have tick := unpack dispatched
      exact (emit_size tick).trans (Nat.add_le_add_left (by decide) _)
    case Reading =>
      have tick := unpack dispatched
      exact read_size tick
    case Complete => cases Result.ok_injective dispatched; exact Nat.le_add_right _ _
    case Malformed => cases Result.ok_injective dispatched; exact Nat.le_add_right _ _
  obtain ⟨_, _, latched⟩ := returnedBind finished
  split at latched <;> cases Result.ok_injective latched <;>
    exact bound

end RwLogVerified.DirectReference
