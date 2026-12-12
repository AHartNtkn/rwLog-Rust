import RwLogVerified.NativeEquation
import RwLogVerified.Runtime.Term.Unification

/-! The two Aeneas extractions of the term solver use distinct copies of its
Rust data declarations. These conversions transport the emitted operations;
they do not implement any solver step. -/

namespace RwLogVerified.NativeMatcher

open Aeneas Aeneas.Std Result

abbrev NNode := rwlog_native_graph.rwlog_term.view.Node
abbrev NView := rwlog_native_answers.rwlog_term.view.View
abbrev NHead := rwlog_native_answers.rwlog_term.view.Head
abbrev NHop := rwlog_native_answers.rwlog_term.view.Hop
abbrev NError := rwlog_native_answers.rwlog_term.view.Error
abbrev NStatus := rwlog_native_answers.rwlog_term.unify.Status
abbrev NPhase := rwlog_native_answers.rwlog_term.unify.Phase
abbrev NFrame := rwlog_native_answers.rwlog_term.unify.ScanFrame
abbrev NState := rwlog_native_answers.rwlog_term.unify.Unification
abbrev NMemo := rwlog_native_answers.rwlog_term.unify.NativeMemo

abbrev View := Runtime.Term.View
abbrev Head := Runtime.Term.Head
abbrev Node := Runtime.Term.Node
abbrev Status := Runtime.Term.Status
abbrev Phase := Runtime.Term.Phase
abbrev Frame := Runtime.Term.ScanFrame
abbrev State := Runtime.Term.KernelState

private def vecMap {α β : Type} (f : α → β) (before : alloc.vec.Vec α) : alloc.vec.Vec β :=
  alloc.vec.Vec.from (before.val.map f) (by simp)

private def sliceMap {α β : Type} (f : α → β) (before : Slice α) : Slice β :=
  Slice.from (before.val.map f) (by simp)

abbrev node := NativeObservation.termNode

def view (value : NView) : View := ⟨value.term, value.offset⟩

def head : NHead → Head
  | .Var slot => .Var slot
  | .Sym id => .Sym id
  | .App left right => .App (view left) (view right)

def hop : NHop → rwlog_term.view.Hop
  | .Ready h => .Ready (head h)
  | .Link v => .Link (view v)

def error : NError → Runtime.Term.Error
  | .Malformed => .Malformed
  | .Limit => .Limit

def status : NStatus → Status
  | .Paused => .Paused
  | .Solved => .Solved
  | .NoSolution => .NoSolution
  | .Malformed => .Malformed

def phase : NPhase → Phase
  | .Pending => .Pending
  | .Left left right => .Left (view left) (view right)
  | .Right left h right => .Right (view left) (head h) (view right)
  | .Occurs slot rhs => .Occurs slot (view rhs)
  | .Done result => .Done (status result)

def frame : NFrame → Frame
  | .Visit value => .Visit (view value)
  | .Finish value => .Finish (view value)

def equation (pair : NView × NView) : View × View := (view pair.1, view pair.2)

def bindings (bank : alloc.vec.Vec (Option NView)) : alloc.vec.Vec (Option View) :=
  vecMap (Option.map view) bank

def state {M : Type} (before : NState M) : State M :=
  ⟨bindings before.bindings, vecMap equation before.pending, vecMap frame before.occurs,
    phase before.phase, before.memo⟩

def nodes (source : Slice NNode) : Slice Node := sliceMap node source

private def rustMap {α β ε δ : Type} (f : α → β) (e : ε → δ) :
    core.result.Result α ε → core.result.Result β δ
  | .Ok value => .Ok (f value)
  | .Err err => .Err (e err)

def effectMap {α β : Type} (f : α → β) (run : Result α) : Result β :=
  Aeneas.Std.bind run (fun value => .ok (f value))

@[simp] private theorem effectMap_ok {α β : Type} (f : α → β) (a : α) :
    effectMap f (.ok a) = .ok (f a) := bind_ok _ _

private theorem effectMap_bind {α β γ : Type} (f : β → γ) (r : Result α) (next : α → Result β) :
    effectMap f (Aeneas.Std.bind r next) = Aeneas.Std.bind r (fun a => effectMap f (next a)) := by
  simp [effectMap, Aeneas.Std.bind_assoc]

private theorem slice_lookup {α β : Type} (f : α → β) (source : Slice α) (index : Nat) :
    (sliceMap f source).val[index]? = source.val[index]?.map f := by
  simp [sliceMap, List.getElem?_map]

theorem read_corresponds (source : Slice NNode) (handle : NView) (width : Usize) :
    effectMap (rustMap head error) (rwlog_native_answers.rwlog_term.view.read source handle width) =
    rwlog_term.view.read (nodes source) (view handle) width := by
  simp only [rwlog_native_answers.rwlog_term.view.read, rwlog_term.view.read,
    Runtime.Term.slice_get_list, Aeneas.Std.bind_ok, nodes, slice_lookup, view]
  cases read : source.val[handle.term.val]? with
  | none => simp [rustMap, error]
  | some term =>
    cases term with
    | Var slot =>
      simp only [NativeObservation.termNode, Option.map_some, effectMap_bind]
      congr 1
      funext checked
      cases checked with
      | none => simp [rustMap, error]
      | some index => by_cases inRange : index < width <;> simp [inRange, rustMap, head, error]
    | Sym _ => simp [NativeObservation.termNode, rustMap, head]
    | App left right => by_cases first : left < handle.term <;> by_cases second : right < handle.term <;>
        simp [first, second, NativeObservation.termNode, rustMap, head, view, error]

private theorem bind_corresponds {α β γ δ : Type} {run : Result α} {other : Result β}
    {f : α → β} {g : γ → δ} {next : α → Result γ} {rest : β → Result δ}
    (first : effectMap f run = other)
    (second : ∀ a, effectMap g (next a) = rest (f a)) :
    effectMap g (Aeneas.Std.bind run next) = Aeneas.Std.bind other rest := by
  rw [← first, effectMap_bind]
  unfold effectMap
  rw [Aeneas.Std.bind_assoc]
  congr 1
  funext a
  rw [bind_ok, ← second]
  rfl

private theorem slice_length {α β : Type} (f : α → β) (source : Slice α) :
    (sliceMap f source).len = source.len := by
  apply UScalar.eq_of_val_eq
  simp [sliceMap]

private theorem deref_map {α β : Type} (f : α → β) (source : alloc.vec.Vec α) :
    alloc.vec.Vec.deref (vecMap f source) = sliceMap f (alloc.vec.Vec.deref source) := by
  apply Slice.ext
  simp [vecMap, sliceMap, alloc.vec.Vec.deref]

theorem hop_corresponds (source : Slice NNode) (bank : Slice (Option NView)) (handle : NView) :
    effectMap (rustMap hop error) (rwlog_native_answers.rwlog_term.view.hop source bank handle) =
    rwlog_term.view.hop (nodes source) (sliceMap (Option.map view) bank) (view handle) := by
  simp only [rwlog_native_answers.rwlog_term.view.hop, rwlog_term.view.hop, slice_length]
  apply bind_corresponds (read_corresponds source handle bank.len)
  intro rooted
  cases rooted with
  | Err err =>
    cases err <;> simp [rustMap, error, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok found =>
    cases found with
    | Sym symbol => simp [rustMap, hop, head, core.result.Result.Insts.CoreOpsTry.branch]
    | App left right => simp [rustMap, hop, head, core.result.Result.Insts.CoreOpsTry.branch]
    | Var slot =>
      simp only [rustMap, head, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        Runtime.Term.slice_get_list, slice_lookup]
      cases fetched : bank.val[slot.val]? with
      | none => simp [rustMap, error]
      | some result => cases result <;> simp [rustMap, hop, head]

private theorem effectMap_fail {α β : Type} (f : α → β) (error : Aeneas.Std.Error) :
    effectMap f (.fail error) = .fail error := bind_fail error _

private theorem push_corresponds {α β : Type} (f : α → β) (before : alloc.vec.Vec α) (value : α) :
    effectMap (vecMap f) (alloc.vec.Vec.push before value) =
      alloc.vec.Vec.push (vecMap f before) (f value) := by
  unfold alloc.vec.Vec.push
  have lengths : (vecMap f before).val.length = before.val.length := by simp [vecMap]
  simp only [lengths]
  split
  · simp only [effectMap_ok]
    apply congrArg Result.ok
    apply alloc.vec.Vec.ext
    simp [vecMap]
  · exact effectMap_fail _ _

private theorem total_returns {α : Type} {run : Result α} {P : α → Prop}
    (law : run ⦃ P ⦄) : ∃ value, run = .ok value ∧ P value := by
  cases run with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp law⟩
  | vis eff cont => exact ((WP.spec_vis eff cont).mp law).elim
  | div => exact (WP.spec_div.mp law).elim

private theorem taken_exact {α : Type} {initial final : List α} {found : Option α}
    (taken : Runtime.Term.Taken initial found final) :
    found = initial.getLast? ∧ final = initial.dropLast := by
  cases found with
  | none => obtain ⟨empty, done⟩ := taken; simp [empty, done]
  | some value =>
    change initial = final ++ [value] at taken
    simp [taken]

private theorem take_corresponds {α β : Type} (f : α → β) (copyA : core.marker.Copy α)
    (copyB : core.marker.Copy β) (before : alloc.vec.Vec α) :
    effectMap (fun out => (out.1.map f, vecMap f out.2))
      (rwlog_native_answers.rwlog_term.unify.take_last copyA before) =
      rwlog_term.unify.take_last copyB (vecMap f before) := by
  change effectMap _ (rwlog_term.unify.take_last copyA before) = _
  obtain ⟨⟨nativeItem, nativeRest⟩, nativeReturned, nativeTaken⟩ := total_returns (Runtime.Term.take_last_spec copyA before)
  obtain ⟨⟨termItem, termRest⟩, termReturned, termTaken⟩ := total_returns (Runtime.Term.take_last_spec copyB (vecMap f before))
  rw [nativeReturned, termReturned, effectMap_ok]
  apply congrArg Result.ok
  have nativeExact := taken_exact nativeTaken
  have termExact := taken_exact termTaken
  simp only [vecMap, alloc.vec.Vec.from_val] at termExact
  congr 1
  · rw [nativeExact.1, termExact.1, List.getLast?_map]
  · apply alloc.vec.Vec.ext
    simp [vecMap, nativeExact.2, termExact.2]

private def phaseState {M : Type} (out : NPhase × NState M) : Phase × State M :=
  (phase out.1, state out.2)

private theorem record_occurs {M : Type} (self : NState M) (slot : Usize) (rhs : NView) :
    effectMap phaseState (do
      let frames ← alloc.vec.Vec.push self.occurs (.Visit rhs)
      .ok (.Occurs slot rhs, { self with occurs := frames })) =
    (do
      let frames ← alloc.vec.Vec.push (state self).occurs (.Visit (view rhs))
      .ok (.Occurs slot (view rhs), { state self with occurs := frames })) := by
  apply bind_corresponds (push_corresponds frame self.occurs (.Visit rhs))
  intro frames
  simp only [effectMap_ok]
  rfl

private theorem push_equations {M : Type} (self : NState M) (a b c d : NView) :
    effectMap phaseState (do
      let more ← alloc.vec.Vec.push self.pending (b, d)
      let pending ← alloc.vec.Vec.push more (a, c)
      .ok (.Pending, { self with pending })) =
    (do
      let more ← alloc.vec.Vec.push (state self).pending (view b, view d)
      let pending ← alloc.vec.Vec.push more (view a, view c)
      .ok (.Pending, { state self with pending })) := by
  apply bind_corresponds (push_corresponds equation self.pending (b, d))
  intro more
  apply bind_corresponds (push_corresponds equation more (a, c))
  intro pending
  simp only [effectMap_ok]
  rfl

def memoAdapter {M : Type} (source : rwlog_native_answers.rwlog_term.unify.OccursMemo M) :
    rwlog_term.unify.OccursMemo M :=
  { empty := source.empty
    contains := fun memo value => source.contains memo ⟨value.term, value.offset⟩
    remember := fun memo value => source.remember memo ⟨value.term, value.offset⟩
    discard_one := source.discard_one }

theorem compare_corresponds {M : Type} (impl : rwlog_native_answers.rwlog_term.unify.OccursMemo M)
    (self : NState M) (left : NView) (leftHead : NHead) (right : NView) (rightHead : NHead) :
    effectMap phaseState (rwlog_native_answers.rwlog_term.unify.Unification.compare impl self left leftHead right rightHead) =
    rwlog_term.unify.Unification.compare (memoAdapter impl) (state self) (view left) (head leftHead) (view right) (head rightHead) := by
  by_cases sameId : left.term = right.term <;> by_cases sameOffset : left.offset = right.offset <;>
    simp [rwlog_native_answers.rwlog_term.unify.Unification.compare, rwlog_term.unify.Unification.compare,
      show (view left).term = left.term from rfl, show (view right).term = right.term from rfl,
      show (view left).offset = left.offset from rfl, show (view right).offset = right.offset from rfl,
      sameId, sameOffset]
  · rfl
  all_goals cases leftHead <;> cases rightHead <;> simp only [head]
  all_goals first
    | exact record_occurs _ _ _
    | exact push_equations _ _ _ _ _
    | simp only [effectMap_ok]; rfl
    | split <;> simp_all <;> first | rfl | exact record_occurs _ _ _

private theorem update_index {α : Type} (store : alloc.vec.Vec α) (slot : Usize) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) store slot =
      (match store.val[slot.val]? with
       | none => .fail .arrayOutOfBounds
       | some value => .ok (value, alloc.vec.Vec.set store slot)) := by
  simp [alloc.vec.Vec.index_mut, Slice.index_mut_usize, Slice.index_usize]
  cases read : store.val[slot.val]? <;> simp [show store.slice.val = store.val from rfl, read]
  change Aeneas.Std.bind (.ok _) _ = _
  rw [bind_ok]
  rfl

private theorem vec_lookup {α β : Type} (f : α → β) (store : alloc.vec.Vec α) (position : Nat) :
    (vecMap f store).val[position]? = store.val[position]?.map f := by
  simp [vecMap, List.getElem?_map]

private theorem set_commutes {α β : Type} (f : α → β) (store : alloc.vec.Vec α) (slot : Usize) (value : α) :
    vecMap f (store.set slot value) = (vecMap f store).set slot (f value) := by
  apply alloc.vec.Vec.ext
  simp [vecMap, List.map_set]

private theorem assign_corresponds {M : Type} (self : NState M) (remaining : alloc.vec.Vec NFrame)
    (memory : M) (slot : Usize) (rhs : NView) :
    effectMap phaseState (do
      let (_, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) self.bindings slot
      .ok (.Pending, { self with bindings := write (some rhs), occurs := remaining, memo := memory })) =
    (do
      let (_, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) (state self).bindings slot
      .ok (.Pending, { state self with bindings := write (some (view rhs)), occurs := vecMap frame remaining, memo := memory })) := by
  simp only [update_index, show (state self).bindings = bindings self.bindings from rfl, bindings, vec_lookup]
  cases self.bindings.val[slot.val]? with
  | none => simp [effectMap_fail]
  | some value =>
    simp only [Option.map_some, bind_ok]
    change effectMap phaseState (Result.ok (rwlog_native_answers.rwlog_term.unify.Phase.Pending, { self with
      bindings := self.bindings.set slot (some rhs)
      occurs := remaining
      memo := memory })) = _
    rw [effectMap_ok]
    change Result.ok (rwlog_term.unify.Phase.Pending, { state self with
      bindings := vecMap (Option.map view) (self.bindings.set slot (some rhs))
      occurs := vecMap frame remaining
      memo := memory }) = _
    rw [set_commutes]
    rfl

private theorem repeat_scan {M : Type} (self : NState M) (rest : alloc.vec.Vec NFrame)
    (slot : Usize) (rhs : NView) (initial next : NFrame) :
    effectMap phaseState (do
      let first ← rest.push initial
      let more ← first.push next
      .ok (.Occurs slot rhs, { self with occurs := more })) =
    (do
      let first ← (vecMap frame rest).push (frame initial)
      let more ← first.push (frame next)
      .ok (.Occurs slot (view rhs), { state self with occurs := more })) := by
  apply bind_corresponds (push_corresponds frame rest initial)
  intro first
  apply bind_corresponds (push_corresponds frame first next)
  intro next
  simp only [effectMap_ok]
  rfl

private theorem branch_scan {M : Type} (self : NState M) (rest : alloc.vec.Vec NFrame)
    (slot : Usize) (rhs : NView) (initial next more : NFrame) :
    effectMap phaseState (do
      let first ← rest.push initial
      let second ← first.push next
      let after ← second.push more
      .ok (.Occurs slot rhs, { self with occurs := after })) =
    (do
      let first ← (vecMap frame rest).push (frame initial)
      let second ← first.push (frame next)
      let after ← second.push (frame more)
      .ok (.Occurs slot (view rhs), { state self with occurs := after })) := by
  apply bind_corresponds (push_corresponds frame rest initial)
  intro first
  exact repeat_scan self first slot rhs next more

theorem occurs_corresponds {M : Type} (impl : rwlog_native_answers.rwlog_term.unify.OccursMemo M)
    (self : NState M) (source : Slice NNode) (slot : Usize) (rhs : NView) :
    effectMap phaseState (rwlog_native_answers.rwlog_term.unify.Unification.scan_occurs impl self source slot rhs) =
      rwlog_term.unify.Unification.scan_occurs (memoAdapter impl) (state self) (nodes source) slot (view rhs) := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.scan_occurs rwlog_term.unify.Unification.scan_occurs
  apply bind_corresponds (take_corresponds frame _ rwlog_term.unify.ScanFrame.Insts.CoreMarkerCopy self.occurs)
  rintro ⟨selected, tail⟩
  cases selected with
  | none =>
    change effectMap phaseState (Aeneas.Std.bind (impl.discard_one self.memo) _) =
      Aeneas.Std.bind (impl.discard_one self.memo) _
    rw [effectMap_bind]
    congr 1
    funext out
    obtain ⟨changed, memory⟩ := out
    cases changed with
    | true => simp [effectMap_ok, phaseState, phase, state]
    | false => exact assign_corresponds self tail memory slot rhs
  | some selected =>
    cases selected with
    | Finish candidate =>
      change effectMap phaseState (Aeneas.Std.bind (impl.remember self.memo candidate) _) =
        Aeneas.Std.bind (impl.remember self.memo candidate) _
      rw [effectMap_bind]
      congr 1
      funext update
      simp only [effectMap_ok]
      rfl
    | Visit candidate =>
      change effectMap phaseState (Aeneas.Std.bind (impl.contains self.memo candidate) _) =
        Aeneas.Std.bind (impl.contains self.memo candidate) _
      rw [effectMap_bind]
      congr 1
      funext cached
      cases cached with
      | true => simp [effectMap_ok, phaseState, phase, state]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        change effectMap phaseState (Aeneas.Std.bind _ _) =
          Aeneas.Std.bind (rwlog_term.view.hop (nodes source) (alloc.vec.Vec.deref (bindings self.bindings)) (view candidate)) _
        rw [bindings, deref_map]
        apply bind_corresponds (hop_corresponds source _ candidate)
        intro read
        cases read with
        | Err failed => simp [rustMap, phaseState, phase, status, state]
        | Ok next =>
          cases next with
          | Link child => exact repeat_scan self tail slot rhs (.Finish candidate) (.Visit child)
          | Ready found =>
            cases found with
            | App left right => exact branch_scan self tail slot rhs (.Finish candidate) (.Visit right) (.Visit left)
            | Sym _ =>
              simp only [rustMap, hop, head, memoAdapter, effectMap_bind]
              congr 1
              funext memory
              simp only [effectMap_ok]
              rfl
            | Var other =>
              by_cases same : other = slot
              · simp [rustMap, hop, head, same, phaseState, phase, status, state]
              · simp only [rustMap, hop, head, same, ite_false]
                change effectMap phaseState (Aeneas.Std.bind (impl.remember self.memo candidate) _) =
                  Aeneas.Std.bind (impl.remember self.memo candidate) _
                rw [effectMap_bind]
                congr 1
                funext memory
                simp only [effectMap_ok]
                rfl

theorem step_corresponds {M : Type} (impl : rwlog_native_answers.rwlog_term.unify.OccursMemo M)
    (self : NState M) (source : Slice NNode) :
    effectMap state (rwlog_native_answers.rwlog_term.unify.Unification.step impl self source) =
      rwlog_term.unify.Unification.step (memoAdapter impl) (state self) (nodes source) := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.step rwlog_term.unify.Unification.step
  have convertedPhase : (state self).phase = phase self.phase := rfl
  rw [convertedPhase]
  cases atPhase : self.phase with
  | Done terminal => simp [phase]
  | Pending =>
    simp only [phase]
    apply bind_corresponds (take_corresponds equation _ _ self.pending)
    rintro ⟨taken, remaining⟩
    cases taken with
    | none => simp [phase, status, state]
    | some item => obtain ⟨left, right⟩ := item; simp [state, phase, equation]
  | Left left right =>
    simp only [phase, show (state self).bindings = bindings self.bindings from rfl, bindings, deref_map]
    apply bind_corresponds (hop_corresponds source _ left)
    intro result
    cases result with
    | Err err => simp [rustMap, state, phase, status, bindings]
    | Ok found => cases found <;> simp [rustMap, hop, state, phase, bindings]
  | Right left found right =>
    simp only [phase, show (state self).bindings = bindings self.bindings from rfl, bindings, deref_map]
    apply bind_corresponds (hop_corresponds source _ right)
    intro result
    cases result with
    | Err err => simp [rustMap, state, phase, status, bindings]
    | Ok next =>
      cases next with
      | Link v => simp [rustMap, hop, state, phase, bindings]
      | Ready other =>
        simp only [rustMap, hop]
        apply bind_corresponds (compare_corresponds impl self left found right other)
        rintro ⟨updated, after⟩
        simp [phaseState, state]
  | Occurs slot rhs =>
    simp only [phase]
    apply bind_corresponds (occurs_corresponds impl self source slot rhs)
    rintro ⟨changed, after⟩
    simp [phaseState, state]

private abbrev NativePack (M : Type) := alloc.vec.Vec (Option NView) × alloc.vec.Vec (NView × NView) ×
  alloc.vec.Vec NFrame × NPhase × M × Usize

private abbrev TermPack (M : Type) := alloc.vec.Vec (Option View) × alloc.vec.Vec (View × View) ×
  alloc.vec.Vec Frame × Phase × M × Usize

private def pack {M : Type} (snapshot : NativePack M) : TermPack M :=
  let (bound, pending, occurs, current, memo, work) := snapshot
  (bindings bound, vecMap equation pending, vecMap frame occurs, phase current, memo, work)

private abbrev NativeMemoOps := rwlog_native_answers.rwlog_term.unify.OccursMemo

private def nativeBody {M : Type} (impl : NativeMemoOps M) (source : Slice NNode)
    (cursor : NState M × Usize) : Result (ControlFlow (NState M × Usize) (NativePack M)) :=
  rwlog_native_answers.rwlog_term.unify.Unification.resume_loop.body impl source cursor.1 cursor.2

private def termBody {M : Type} (impl : NativeMemoOps M) (source : Slice NNode)
    (cursor : State M × Usize) : Result (ControlFlow (State M × Usize) (TermPack M)) :=
  rwlog_term.unify.Unification.resume_loop.body (memoAdapter impl) (nodes source) cursor.1 cursor.2

private theorem resume_loop_corresponds {M : Type} (impl : NativeMemoOps M) (source : Slice NNode)
    (self : NState M) (work : Usize) :
    effectMap pack (rwlog_native_answers.rwlog_term.unify.Unification.resume_loop impl self source work) =
      rwlog_term.unify.Unification.resume_loop (memoAdapter impl) (state self) (nodes source) work := by
  change effectMap pack (loop (nativeBody impl source) (self, work)) = loop (termBody impl source) (state self, work)
  generalize measured : work.val = credits
  induction credits using Nat.strong_induction_on generalizing self work with
  | h credits earlier =>
    rw [loop.eq_def (nativeBody impl source) (self, work), loop.eq_def (termBody impl source) (state self, work)]
    obtain ⟨⟨charged, remainder⟩, returned, chargedAs, _⟩ := total_returns (Runtime.Term.charge_spec work)
    have sameCharge : rwlog_native_answers.rwlog_term.view.charge work = rwlog_term.view.charge work := rfl
    have readPhase : (state self).phase = phase self.phase := rfl
    cases current : self.phase <;> simp only [nativeBody, termBody,
      rwlog_native_answers.rwlog_term.unify.Unification.resume_loop.body, rwlog_term.unify.Unification.resume_loop.body,
      readPhase, current, phase, sameCharge, returned, bind_ok]
    case Done result => simp [pack, state, current, phase]
    all_goals
      cases charged with
      | false => simp [pack, state, phase, current]
      | true =>
        have smaller : remainder.val < credits := by
          have cost := chargedAs rfl
          omega
        simp [Aeneas.Std.bind_assoc]
        apply bind_corresponds (step_corresponds impl self source)
        intro next
        exact earlier remainder.val smaller next remainder rfl

def solvedReadout {M : Type} (out : NStatus × NState M × Usize) : Status × State M × Usize :=
  (status out.1, state out.2.1, out.2.2)

theorem resume_corresponds {M : Type} (impl : NativeMemoOps M) (source : Slice NNode)
    (self : NState M) (work : Usize) :
    effectMap solvedReadout (rwlog_native_answers.rwlog_term.unify.Unification.resume impl self source work) =
      rwlog_term.unify.Unification.resume (memoAdapter impl) (state self) (nodes source) work := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.resume rwlog_term.unify.Unification.resume
  apply bind_corresponds (resume_loop_corresponds impl source self work)
  rintro ⟨bank, pending, occurs, current, memo, remainder⟩
  cases current <;> simp [pack, phase, solvedReadout, state, status]

private theorem spec_unmap {α β : Type} (f : α → β) (run : Result α) (post : β → Prop)
    (known : effectMap f run ⦃ post ⦄) : run ⦃ out => post (f out) ⦄ := by
  cases run with
  | ret value => simpa using known
  | vis eff cont => simp [effectMap] at known
  | div => simp [effectMap] at known

theorem resume_correct {M : Type} (impl : NativeMemoOps M) (members : M → Set View)
    (laws : Runtime.Term.MemoLaws (memoAdapter impl) members) (source : Slice NNode)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (self : NState M) (work : Usize)
    (ready : Runtime.Term.CanRun members (nodes source) names (state self) work) :
    rwlog_native_answers.rwlog_term.unify.Unification.resume impl self source work ⦃ result after remaining =>
      Runtime.Term.RunAt members (nodes source) names (state self) work (status result) (state after) remaining ⦄ := by
  refine spec_unmap solvedReadout _ (fun out =>
    Runtime.Term.RunAt members (nodes source) names (state self) work out.1 out.2.1 out.2.2) ?_
  rw [resume_corresponds]
  exact Runtime.Term.resume_correct members (memoAdapter impl) laws (nodes source) names injective (state self) work ready

/-- The verified term solver supplies the MGU for the bindings installed
in the live answer cursor. The only operation-specific premise here is the
occurs memo's set laws, besides the term solver's initial invariant. -/
theorem solved_bindings_principal {M : Type} (impl : NativeMemoOps M) (members : M → Set View)
    (laws : Runtime.Term.MemoLaws (memoAdapter impl) members) (source : Slice NNode)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (self after : NState M) (work remaining : Usize)
    (ready : Runtime.Term.CanRun members (nodes source) names (state self) work)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume impl self source work = .ok (.Solved, after, remaining)) :
    ∃ θ, Runtime.Term.Model (nodes source) names (bindings after.bindings).val.length (bindings after.bindings).val θ ∧
      Runtime.Term.Meaning (nodes source) names (state self) θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (nodes source) names (state self) σ →
        ∀ x, (θ x).bind σ = σ x := by
  have correctness := resume_correct impl members laws source names injective self work ready
  rw [returned, WP.spec_ok] at correctness
  exact correctness.2.2.2.1

theorem nodes_agree (arena : NativeEquation.Arena) :
    nodes (alloc.vec.Vec.deref arena.nodes) = NativeObservation.termSlice arena := rfl

theorem readback_bindings_agree (terms : rwlog_native_answers.Terms) (native : NativeEquation.Registers) :
    NativeEquation.readbackBindings (NativeEquation.initialReadback terms native) =
      alloc.vec.Vec.deref (bindings native) := by
  rw [bindings, deref_map]
  apply Slice.ext
  simp [NativeEquation.readbackBindings, NativeEquation.initialReadback, sliceMap, alloc.vec.Vec.deref]
  intro content _
  cases content <;> rfl

/-- A checked simulation of the memo callbacks across an erased representation. -/
structure MemoTransport {Carrier Raw : Type} (erase : Carrier → Raw)
    (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw) : Prop where
  contains : ∀ memo handle, checked.contains memo handle = live.contains (erase memo) handle
  remember : ∀ memo handle, effectMap erase (checked.remember memo handle) = live.remember (erase memo) handle
  discard : ∀ memo, effectMap (fun out => (out.1, erase out.2)) (checked.discard_one memo) = live.discard_one (erase memo)

def eraseState {Carrier Raw : Type} (erase : Carrier → Raw) (before : NState Carrier) : NState Raw :=
  ⟨before.bindings, before.pending, before.occurs, before.phase, erase before.memo⟩

private def phaseErased {Carrier Raw : Type} (erase : Carrier → Raw) (out : NPhase × NState Carrier) : NPhase × NState Raw :=
  (out.1, eraseState erase out.2)

private theorem shared_bind {α β γ : Type} (f : β → γ) (effect : Result α)
    {before : α → Result β} {after : α → Result γ}
    (same : ∀ value, effectMap f (before value) = after value) :
    effectMap f (Aeneas.Std.bind effect before) = Aeneas.Std.bind effect after := by
  rw [effectMap_bind]
  congr 1
  funext value
  exact same value

private theorem compare_erases {Carrier Raw : Type} (erase : Carrier → Raw) (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw)
    (self : NState Carrier) (left : NView) (leftHead : NHead) (right : NView) (rightHead : NHead) :
    effectMap (phaseErased erase) (rwlog_native_answers.rwlog_term.unify.Unification.compare checked self left leftHead right rightHead) =
    rwlog_native_answers.rwlog_term.unify.Unification.compare live (eraseState erase self) left leftHead right rightHead := by
  by_cases sameId : left.term = right.term <;> by_cases sameOffset : left.offset = right.offset <;>
    simp [rwlog_native_answers.rwlog_term.unify.Unification.compare, sameId, sameOffset, phaseErased, eraseState]
  all_goals cases leftHead <;> cases rightHead <;> simp [effectMap_bind, phaseErased, eraseState]
  all_goals split <;> simp_all [effectMap_bind, phaseErased, eraseState]

private theorem occurs_erases {Carrier Raw : Type} (erase : Carrier → Raw) (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw)
    (laws : MemoTransport erase checked live) (self : NState Carrier) (source : Slice NNode) (slot : Usize) (rhs : NView) :
    effectMap (phaseErased erase) (rwlog_native_answers.rwlog_term.unify.Unification.scan_occurs checked self source slot rhs) =
    rwlog_native_answers.rwlog_term.unify.Unification.scan_occurs live (eraseState erase self) source slot rhs := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.scan_occurs
  apply shared_bind
  rintro ⟨option, stack⟩
  cases option with
  | none =>
    apply bind_corresponds (laws.discard self.memo)
    rintro ⟨changed, memory⟩
    cases changed with
    | true => simp [phaseErased, eraseState]
    | false =>
      apply shared_bind
      rintro ⟨_, write⟩
      simp [phaseErased, eraseState]
  | some scan =>
    cases scan with
    | Finish candidate =>
      apply bind_corresponds (laws.remember self.memo candidate)
      intro updated
      simp [phaseErased, eraseState]
    | Visit candidate =>
      change effectMap (phaseErased erase) (Aeneas.Std.bind (checked.contains self.memo candidate) _) =
        Aeneas.Std.bind (live.contains (erase self.memo) candidate) _
      rw [laws.contains]
      apply shared_bind
      intro already
      cases already with
      | true => simp [phaseErased, eraseState]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply shared_bind
        intro read
        cases read with
        | Err _ => simp [phaseErased, eraseState]
        | Ok reached =>
          cases reached with
          | Link _ => simp [effectMap_bind, phaseErased, eraseState]
          | Ready root =>
            cases root with
            | App _ _ => simp [effectMap_bind, phaseErased, eraseState]
            | Sym _ =>
              apply bind_corresponds (laws.remember self.memo candidate)
              intro stored
              simp [phaseErased, eraseState]
            | Var other =>
              by_cases equal : other = slot
              · simp [equal, phaseErased, eraseState]
              · simp only [equal, ite_false]
                apply bind_corresponds (laws.remember self.memo candidate)
                intro stored
                simp [phaseErased, eraseState]

theorem step_erases {Carrier Raw : Type} (erase : Carrier → Raw) (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw)
    (laws : MemoTransport erase checked live) (self : NState Carrier) (source : Slice NNode) :
    effectMap (eraseState erase) (rwlog_native_answers.rwlog_term.unify.Unification.step checked self source) =
    rwlog_native_answers.rwlog_term.unify.Unification.step live (eraseState erase self) source := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.step
  have same : (eraseState erase self).phase = self.phase := rfl
  rw [same]
  cases self.phase with
  | Done reason => simp
  | Pending =>
    apply shared_bind
    rintro ⟨selected, pending⟩
    rcases selected with _ | ⟨left, right⟩ <;> simp [eraseState]
  | Left left right =>
    apply shared_bind
    intro result
    cases result with
    | Err _ => simp [eraseState]
    | Ok hop => cases hop <;> simp [eraseState]
  | Right left head right =>
    apply shared_bind
    intro result
    cases result with
    | Err _ => simp [eraseState]
    | Ok hop =>
      cases hop with
      | Link _ => simp [eraseState]
      | Ready other =>
        apply bind_corresponds (compare_erases erase checked live self left head right other)
        rintro ⟨next, after⟩
        simp [phaseErased, eraseState]
  | Occurs slot rhs =>
    apply bind_corresponds (occurs_erases erase checked live laws self source slot rhs)
    rintro ⟨next, after⟩
    simp [phaseErased, eraseState]
private def erasePack {Carrier Raw : Type} (erase : Carrier → Raw) (snapshot : NativePack Carrier) : NativePack Raw :=
  let (bank, pending, occurs, current, memo, work) := snapshot
  (bank, pending, occurs, current, erase memo, work)

private theorem resume_loop_erases {Carrier Raw : Type} (erase : Carrier → Raw)
    (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw) (laws : MemoTransport erase checked live)
    (source : Slice NNode) (self : NState Carrier) (work : Usize) :
    effectMap (erasePack erase) (rwlog_native_answers.rwlog_term.unify.Unification.resume_loop checked self source work) =
      rwlog_native_answers.rwlog_term.unify.Unification.resume_loop live (eraseState erase self) source work := by
  change effectMap (erasePack erase) (loop (nativeBody checked source) (self, work)) =
    loop (nativeBody live source) (eraseState erase self, work)
  generalize measured : work.val = credits
  induction credits using Nat.strong_induction_on generalizing self work with
  | h credits earlier =>
    rw [loop.eq_def (nativeBody checked source) (self, work), loop.eq_def (nativeBody live source) (eraseState erase self, work)]
    obtain ⟨⟨charged, remainder⟩, returned, chargedAs, _⟩ := total_returns (Runtime.Term.charge_spec work)
    have sameCharge : rwlog_native_answers.rwlog_term.view.charge work = rwlog_term.view.charge work := rfl
    have readPhase : (eraseState erase self).phase = self.phase := rfl
    cases current : self.phase <;> simp only [nativeBody, rwlog_native_answers.rwlog_term.unify.Unification.resume_loop.body,
      readPhase, current, sameCharge, returned, bind_ok]
    case Done result => simp [erasePack, eraseState]
    all_goals
      cases charged with
      | false => simp [erasePack, eraseState]
      | true =>
        have smaller : remainder.val < credits := by
          have cost := chargedAs rfl
          omega
        simp [Aeneas.Std.bind_assoc]
        apply bind_corresponds (step_erases erase checked live laws self source)
        intro next
        exact earlier remainder.val smaller next remainder rfl

def eraseResume {Carrier Raw : Type} (erase : Carrier → Raw) (out : NStatus × NState Carrier × Usize) :
    NStatus × NState Raw × Usize := (out.1, eraseState erase out.2.1, out.2.2)

theorem resume_erases {Carrier Raw : Type} (erase : Carrier → Raw)
    (checked : NativeMemoOps Carrier) (live : NativeMemoOps Raw) (laws : MemoTransport erase checked live)
    (source : Slice NNode) (self : NState Carrier) (work : Usize) :
    effectMap (eraseResume erase) (rwlog_native_answers.rwlog_term.unify.Unification.resume checked self source work) =
      rwlog_native_answers.rwlog_term.unify.Unification.resume live (eraseState erase self) source work := by
  unfold rwlog_native_answers.rwlog_term.unify.Unification.resume
  apply bind_corresponds (resume_loop_erases erase checked live laws source self work)
  rintro ⟨bank, pending, occurs, current, memo, remainder⟩
  cases current <;> simp [erasePack, eraseResume, eraseState]

theorem state_pending_values {M : Type} (before : NState M) :
    (state before).pending.val = before.pending.val.map equation := by
  simp [state, vecMap]

def convertedHop := rustMap hop error

/-- Scoped view inspection in the answer job reads the verified binding bank. -/
theorem hop_correct_banked (source : Slice NNode) (bank : alloc.vec.Vec (Option NView)) (handle : NView) :
    rwlog_native_answers.rwlog_term.view.hop source bank.deref handle ⦃ result =>
      Runtime.Term.HopAt (nodes source) (bindings bank).deref (view handle) (convertedHop result) ⦄ := by
  refine spec_unmap convertedHop _ (Runtime.Term.HopAt (nodes source) (bindings bank).deref (view handle)) ?_
  rw [bindings, deref_map, convertedHop, hop_corresponds]
  exact Runtime.Term.hop_spec _ _ _

end RwLogVerified.NativeMatcher
