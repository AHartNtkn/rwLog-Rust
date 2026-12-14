import RwLogVerified.GateBudget

/-! Lengths of the transient vectors owned by the active protected phase.
A fusion transfers its binding vector from the unifier to the reader. -/
namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_term
open alloc.vec (Vec)
open SourceCertificate (returnedBind)

private def kernelSize (k : direct.Kernel) :=
  k.bindings.val.length + k.pending.val.length + k.occurs.val.length + k.memo.val.length

private def reifierSize (r : readback.Reifier) :=
  r.stack.val.length + r.values.val.length + r.memo.val.length + r.names.val.length

private def scopeSize : readback.Scope → Nat
  | .Source => 0
  | .Solved bindings => bindings.val.length

private def readerSize (r : readback.Readback) := reifierSize r.reifier + scopeSize r.scope

def scratch (r : machine.Reference) : Nat :=
  match r.phase with
  | .Matching job _ => kernelSize job.state
  | .Reading reader _ => readerSize reader
  | _ => 0

private theorem pushed {α : Type} {a b : Vec α} {x : α} (h : a.push x = .ok b) :
    b.val.length = a.val.length + 1 := by simp [vec_push_result h]

private theorem popped {α : Type} {a b : Vec α} {x : Option α} {copy : core.marker.Copy α}
    (h : direct.take_last copy a = .ok (x, b)) : b.val.length ≤ a.val.length := by
  have bound := Runtime.Term.take_last_spec copy a
  rw [h, WP.spec_ok] at bound
  cases x <;> simp only [WP.uncurry', Runtime.Term.Taken] at bound
  · simp [bound.2]
  · simp [bound]

private theorem readPopped {α : Type} {a b : Vec α} {x : Option α} {copy : core.marker.Copy α}
    (h : readback.take_last copy a = .ok (x, b)) : b.val.length ≤ a.val.length := by
  have same : readback.take_last copy a = direct.take_last copy a := by
    unfold readback.take_last direct.take_last Vec.is_empty
    simp only [bind_ok]
    by_cases empty : a.val.length = 0
    · simp [empty]
    · have nonzero : a.len ≠ 0#usize := by
        intro zero
        exact empty (by simpa using congrArg (fun n : Usize => n.val) zero)
      simp [nonzero, empty]
  rw [same] at h
  exact popped h

private theorem remembered {a b : Vec view.View} {x : view.View}
    (h : direct.remember a x = .ok b) : b.val.length ≤ a.val.length + 1 := by
  have bound := Runtime.Term.remember_state_spec a x
  rw [h, WP.spec_ok] at bound
  exact bound.2

private theorem updated {α : Type} {a : Vec α} {i : Usize} {x : α} {write : α → Vec α}
    (h : Vec.index_mut_usize a i = .ok (x, write)) :
    ∀ y, (write y).val.length = a.val.length := by
  rw [Vec.index_mut_usize] at h
  obtain ⟨_, _, done⟩ := returnedBind h
  cases Result.ok_injective done
  intro y
  simp

/- Keep a size equation from each vector operation as it is consumed. -/
set_option hygiene false in
local macro "scratch_cases" more:ident : tactic => `(tactic|
  repeat' first
  | obtain ⟨value, op, tail⟩ := returnedBind tick
    clear tick
    rename' tail => tick
    try casesm* _ × _
    first
    | have bound := pushed op
    | have bound := popped op
    | have bound := readPopped op
    | have bound := remembered op
    | have extra := $more op
    | skip
  | dsimp at tick
  | split at tick
  | casesm _ × _
  | (conv at tick => lhs; simp); split at tick)

set_option maxHeartbeats 900000 in
private theorem compare_size {k k' : direct.Kernel} {l r : view.View} {a b : view.Head} {p : direct.Phase}
    (tick : k.compare l a r b = .ok (p, k')) : kernelSize k' ≤ kernelSize k + 3 := by
  unfold direct.Kernel.compare at tick
  scratch_cases updated
  all_goals
    cases Result.ok_injective tick
    simp only [kernelSize]
    omega

set_option maxHeartbeats 900000 in
private theorem scan_size {k k' : direct.Kernel} {nodes : Slice view.Node}
    {slot : Usize} {rhs : view.View} {p : direct.Phase}
    (tick : k.scan_occurs nodes slot rhs = .ok (p, k')) : kernelSize k' ≤ kernelSize k + 3 := by
  unfold direct.Kernel.scan_occurs at tick
  scratch_cases updated
  all_goals
    cases Result.ok_injective tick
    simp only [kernelSize]
    first
    | omega
    | rw [extra (some rhs)]
      omega

private theorem kernel_size {k k' : direct.Kernel} {nodes : Slice view.Node}
    (tick : k.step nodes = .ok k') : kernelSize k' ≤ kernelSize k + 3 := by
  unfold direct.Kernel.step at tick
  scratch_cases updated
  all_goals
    cases Result.ok_injective tick
    first
    | have h := compare_size op; simpa only [kernelSize] using h
    | have h := scan_size op; simpa only [kernelSize] using h
    | simp only [kernelSize]; omega

private theorem job_size {job job' : direct.Unifier} {nodes : Slice view.Node} {e : direct.Status}
    (tick : job.step nodes = .ok (e, job')) : kernelSize job'.state ≤ kernelSize job.state + 3 := by
  simp only [direct.Unifier.step] at tick
  split at tick
  · obtain ⟨_, push, done⟩ := returnedBind tick
    cases Result.ok_injective done
    simp only [kernelSize, pushed push]
    omega
  · obtain ⟨_, step, done⟩ := returnedBind tick
    split at done <;> cases Result.ok_injective done <;> exact kernel_size step

set_option maxHeartbeats 900000 in
private theorem reifier_size {r r' : readback.Reifier} {scope : readback.Scope}
    {source : Slice SourceCertificate.TermRecord} {nodes nodes' : Vec view.Node} {e : readback.TermStep}
    (tick : r.step scope source nodes = .ok (e, r', nodes')) : reifierSize r' ≤ reifierSize r + 3 := by
  simp only [readback.Reifier.step, readback.Reifier.record, Std.bind_assoc, bind_ok] at tick
  scratch_cases updated
  all_goals
    have out := congrArg (fun out : readback.TermStep × readback.Reifier × Vec view.Node => out.2.1)
      (Result.ok_injective tick)
    dsimp only at out
    rw [← out]
    simp only [reifierSize]
    omega

set_option maxHeartbeats 900000 in
private theorem reader_size {r r' : readback.Readback} {input : machine.Input}
    {nodes nodes' : Vec view.Node} {guards guards' : Vec Usize} {e : readback.ReadStep}
    (tick : r.step input nodes guards = .ok (e, r', nodes', guards')) :
    readerSize r' ≤ readerSize r + 3 := by
  unfold readback.Readback.step at tick
  scratch_cases reifier_size
  all_goals
    have out := congrArg (fun out : readback.ReadStep × readback.Readback × Vec view.Node × Vec Usize => out.2.1)
      (Result.ok_injective tick)
    dsimp only at out
    rw [← out]
    simp only [readerSize]
    first
    | omega
    | simp only [reifierSize]; omega

private theorem fusion_size {op : machine.Binary} {a b : machine.Row} {job : direct.Unifier}
    (tick : machine.begin_fusion op a b = .ok (some job)) : kernelSize job.state ≤ 3 := by
  simp only [machine.begin_fusion, direct.Unifier.new, direct.Kernel.empty, bind_ok] at tick
  scratch_cases updated
  all_goals
    cases Result.ok_injective tick
  all_goals simp [kernelSize, Vec.new]
  all_goals
    have empty : (Vec.new (view.View × view.View)).val.length = 0 := rfl
    omega

private theorem transferred {op : machine.Binary} {a b : machine.Row} {bindings : Vec (Option view.View)}
    {g : Usize} {reader : readback.Readback}
    (tick : machine.fused_readback op a b bindings g = .ok (some reader)) :
    readerSize reader = bindings.val.length := by
  simp only [machine.fused_readback, readback.Readback.new, readback.Reifier.new, bind_ok] at tick
  scratch_cases updated
  all_goals cases Result.ok_injective tick
  all_goals simp [readerSize, reifierSize, scopeSize, Vec.new]

private theorem cost_frame {before after : machine.Reference} {frame : machine.Frame}
    (executed : before.replace_frame frame = .ok after)
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.replace_frame at executed
  obtain ⟨index, _, indexed⟩ := returnedBind executed
  obtain ⟨⟨value, update⟩, _, final⟩ := returnedBind indexed
  cases Result.ok_injective final
  exact cold

private theorem cost_finish {before after : machine.Reference} {first : Usize} {event : machine.Step}
    (executed : before.finish first = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.finish at executed
  obtain ⟨values, _, stored⟩ := returnedBind executed
  obtain ⟨⟨frame, frames⟩, _, final⟩ := returnedBind stored
  cases Result.ok_injective final
  exact cold

private theorem singleton {before after : machine.Reference} {product : machine.Product} {event : machine.Step}
    (executed : before.singleton product = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.singleton at executed
  obtain ⟨products, _, final⟩ := returnedBind executed
  exact cost_finish final cold

private theorem cost_binary {before after : machine.Reference} {visit : machine.Visit}
    {op : machine.Binary} {left right : Usize} {event : machine.Step}
    (executed : before.binary visit op left right = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.binary at executed
  obtain ⟨moved, modified, advance⟩ := returnedBind executed
  obtain ⟨frames, _, pushed⟩ := returnedBind advance
  obtain ⟨next, _, final⟩ := returnedBind pushed
  cases Result.ok_injective final
  exact cost_frame (after := moved) modified cold

private theorem committed {before after : machine.Reference} {pair : machine.Cross}
    {product : Option machine.Product} {event : machine.Step}
    (executed : before.commit pair product = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.commit at executed
  cases product <;> obtain ⟨intermediate, initial, continued⟩ := returnedBind executed
  all_goals
    first
    | cases Result.ok_injective initial
    | obtain ⟨products, _, assigned⟩ := returnedBind initial
      cases Result.ok_injective assigned
    obtain ⟨_, _, withCursor⟩ := returnedBind continued
    obtain ⟨⟨_, _⟩, _, replacing⟩ := returnedBind withCursor
    obtain ⟨_, moved, final⟩ := returnedBind replacing
    cases Result.ok_injective final
    exact cost_frame moved cold

private theorem cost_span {before after : machine.Reference} {visit : machine.Visit}
    {left right first stop : Usize} {event : machine.Step}
    (executed : before.span visit left right first stop = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.span at executed
  obtain ⟨⟨forward, backward⟩, _, looked⟩ := returnedBind executed
  obtain ⟨existing, _, selected⟩ := returnedBind looked
  cases existing with
  | some id => exact singleton selected cold
  | none =>
    dsimp only at selected
    split at selected
    · cases Result.ok_injective selected
      exact cold
    · split at selected
      · cases Result.ok_injective selected
        exact cold
      · obtain ⟨⟨l, r⟩, _, ports⟩ := returnedBind selected
        obtain ⟨_, _, leftPort⟩ := returnedBind ports
        obtain ⟨_, _, rightPort⟩ := returnedBind leftPort
        obtain ⟨_, _, guardRange⟩ := returnedBind rightPort
        obtain ⟨_, fresh, final⟩ := returnedBind guardRange
        cases Result.ok_injective final
        simp only [readback.Readback.new, readback.Reifier.new, bind_ok] at fresh
        cases Result.ok_injective fresh
        exact Nat.zero_le _

private theorem cost_combine {before after : machine.Reference} {op : machine.Binary} {event : machine.Step}
    (executed : before.combine op = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.combine at executed
  obtain ⟨⟨right, stack⟩, _, remaining⟩ := returnedBind executed
  cases right with
  | none => cases Result.ok_injective remaining; exact cold
  | some right =>
    obtain ⟨⟨left, stack⟩, _, remain⟩ := returnedBind remaining
    cases left with
    | none => cases Result.ok_injective remain; exact cold
    | some left =>
      obtain ⟨frame, _, replacing⟩ := returnedBind remain
      obtain ⟨_, moved, final⟩ := returnedBind replacing
      cases Result.ok_injective final
      exact cost_frame moved cold

private theorem cost_union {before after : machine.Reference} {left right : machine.Range}
    {output : Usize} {event : machine.Step}
    (executed : before.union left right output = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.union at executed
  split at executed
  · obtain ⟨_, _, push⟩ := returnedBind executed
    obtain ⟨_, _, tick⟩ := returnedBind push
    obtain ⟨_, _, replace⟩ := returnedBind tick
    obtain ⟨_, replaced, last⟩ := returnedBind replace
    cases Result.ok_injective last
    exact cost_frame replaced cold
  · split at executed
    · obtain ⟨_, _, push⟩ := returnedBind executed
      obtain ⟨_, _, tick⟩ := returnedBind push
      obtain ⟨_, _, replace⟩ := returnedBind tick
      obtain ⟨_, replaced, last⟩ := returnedBind replace
      cases Result.ok_injective last
      exact cost_frame replaced cold
    · exact cost_finish executed cold

private theorem cost_cross {before after : machine.Reference} {pair : machine.Cross} {event : machine.Step}
    (executed : before.cross pair = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.cross at executed
  repeat' first
  | solve
    | exact cost_finish executed cold
    | exact committed executed cold
    | cases Result.ok_injective executed; exact cold
    | cases Result.ok_injective executed; exact fusion_size exactRead
  | obtain ⟨value, exactRead, tail⟩ := returnedBind executed
    clear executed
    rename' tail => executed
  | split at executed

private theorem cost_visit {before after : machine.Reference} {visit : machine.Visit} {event : machine.Step}
    (executed : before.visit visit = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.visit at executed
  obtain ⟨slot, _, selected⟩ := returnedBind executed
  cases slot with
  | none =>
    cases Result.ok_injective selected
    exact cold
  | some ins =>
    cases ins with
    | Zero => exact cost_finish selected cold
    | Span _ _ _ => exact cost_span selected cold
    | Or _ _ | And _ _ => exact cost_binary selected cold
    | Seq _ _ =>
      obtain ⟨⟨_, _⟩, _, hosts⟩ := returnedBind selected
      exact cost_binary hosts cold
    | Conv _ =>
      obtain ⟨_, moved, final⟩ := returnedBind selected
      cases Result.ok_injective final
      exact cost_frame moved cold
    | Call _ =>
      dsimp only at selected
      split at selected
      · exact singleton selected cold
      · obtain ⟨body, _, target⟩ := returnedBind selected
        cases body with
        | none =>
          cases Result.ok_injective target
          exact cold
        | some _ =>
          obtain ⟨_, _, stepping⟩ := returnedBind target
          obtain ⟨_, moved, final⟩ := returnedBind stepping
          cases Result.ok_injective final
          exact cost_frame moved cold

private theorem normalized {before after : machine.Reference} {event : machine.Step}
    (executed : before.normalize = .ok (event, after))
    (cold : scratch before ≤ 3) : scratch after ≤ 3 := by
  unfold machine.Reference.normalize at executed
  obtain ⟨empty, _, routed⟩ := returnedBind executed
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at routed
    obtain ⟨_, _, indexed⟩ := returnedBind routed
    obtain ⟨frame, _, action⟩ := returnedBind indexed
    cases frame
    · exact cost_visit action cold
    · exact cost_combine action cold
    · exact cost_union action cold
    · exact cost_cross action cold
  | true =>
    simp only [ite_true] at routed
    obtain ⟨⟨item, _⟩, _, checked⟩ := returnedBind routed
    cases item <;> cases Result.ok_injective checked
    · exact cold
    · exact Nat.zero_le _


private theorem append_size {before after : machine.Reference} {event : machine.Step}
    {how : machine.ReadFor} {row : machine.Row}
    (tick : before.append_row how row = .ok (event, after)) (cold : scratch before ≤ 3) :
    scratch after ≤ 3 := by
  unfold machine.Reference.append_row at tick
  obtain ⟨_, _, rest⟩ := returnedBind tick
  cases how with
  | Leaf =>
    obtain ⟨⟨_, _⟩, _, located⟩ := returnedBind rest
    obtain ⟨⟨_, _⟩, _, selected⟩ := returnedBind located
    obtain ⟨⟨_, _⟩, _, final⟩ := returnedBind selected
    exact singleton final cold
  | Fuse =>
    obtain ⟨_, _, next⟩ := returnedBind rest
    obtain ⟨_, _, shapes⟩ := returnedBind next
    obtain ⟨_, _, final⟩ := returnedBind shapes
    exact committed final cold

private theorem reading_size {before after : machine.Reference} {event : machine.Step}
    {reader : readback.Readback} {how : machine.ReadFor}
    (tick : before.read_step reader how = .ok (event, after)) (cold : scratch before ≤ 3) :
    scratch after ≤ readerSize reader + 3 := by
  unfold machine.Reference.read_step at tick
  obtain ⟨⟨state, next, nodes, guards⟩, read, assembled⟩ := returnedBind tick
  cases state with
  | Pending =>
    cases Result.ok_injective assembled
    exact reader_size read
  | Ready =>
    exact (append_size assembled cold).trans (Nat.le_add_left _ _)
  | Malformed =>
    cases Result.ok_injective assembled
    exact cold.trans (Nat.le_add_left _ _)

private theorem matching_size {before after : machine.Reference} {event : machine.Step}
    {job : direct.Unifier} {input : machine.MatchInput}
    (tick : before.match_step job input = .ok (event, after)) (cold : scratch before ≤ 3) :
    scratch after ≤ kernelSize job.state + 3 := by
  unfold machine.Reference.match_step at tick
  obtain ⟨⟨status, next⟩, matched, rest⟩ := returnedBind tick
  have cost := job_size matched
  cases status with
  | NoSolution =>
    change before.commit input.pair none = .ok (event, after) at rest
    exact (committed rest cold).trans (Nat.le_add_left _ _)
  | Pending => cases Result.ok_injective rest; exact cost
  | Malformed => cases Result.ok_injective rest; exact cold.trans (Nat.le_add_left _ _)
  | Solved =>
    obtain ⟨_, bindings, bound⟩ := returnedBind rest
    cases Result.ok_injective bindings
    obtain ⟨reader, fused, final⟩ := returnedBind bound
    cases reader with
    | none => cases Result.ok_injective final; exact cold.trans (Nat.le_add_left _ _)
    | some reader =>
      cases Result.ok_injective final
      change readerSize reader ≤ _
      rw [transferred fused]
      unfold kernelSize at cost ⊢
      omega

private theorem emission_size {before after : machine.Reference} {event : machine.Step}
    {products : machine.Range} {closed : Bool}
    (tick : before.emit products closed = .ok (event, after)) (cold : scratch before ≤ 3) :
    scratch after ≤ 3 := by
  unfold machine.Reference.emit at tick
  scratch_cases updated
  all_goals
    cases Result.ok_injective tick
    first | exact cold | exact Nat.zero_le _

private theorem unflip {A B : Type} {call : Result (A × B)} {a : A} {b : B}
    (returned : (do
      let (response, state) ← call
      ok (state, response)) = .ok (b, a)) : call = .ok (a, b) := by
  obtain ⟨⟨_, _⟩, executed, same⟩ := returnedBind returned
  cases Result.ok_injective same
  exact executed

/-- The maximum growth is the three frames of an application visit.
Even an arbitrarily wide unifier starts with at most two equations and
allocates at most one binding per protected step. -/
theorem scratch_step {r r' : machine.Reference} {e : machine.Step}
    (tick : r.step = .ok (e, r')) : scratch r' ≤ scratch r + 3 := by
  simp only [machine.Reference.step, core.mem.replace] at tick
  obtain ⟨⟨middle, status⟩, dispatched, finished⟩ := returnedBind tick
  have cold : scratch {r with phase := .Normalize} ≤ 3 := Nat.zero_le _
  have intermediate : scratch middle ≤ scratch r + 3 := by
    unfold scratch
    cases phase : r.phase
    all_goals simp only [phase] at dispatched
    case Normalize => exact normalized (unflip dispatched) cold
    case Matching => exact matching_size (unflip dispatched) cold
    case Reading => exact reading_size (unflip dispatched) cold
    case Emitting => exact emission_size (unflip dispatched) cold
    case Complete => cases Result.ok_injective dispatched; exact Nat.zero_le _
    case Malformed => cases Result.ok_injective dispatched; exact Nat.zero_le _
  obtain ⟨_, _, latched⟩ := returnedBind finished
  split at latched <;> cases Result.ok_injective latched
  · exact Nat.zero_le _
  · exact intermediate

end RwLogVerified.DirectReference
