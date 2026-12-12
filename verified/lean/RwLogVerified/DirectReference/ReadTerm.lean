import RwLogVerified.DirectReference.ReadAppend
import RwLogVerified.DirectReference.Worklist

/-! A stack interpretation for the real protected term reifier. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View)

/-- The pending frames, read from the top, consume the interpreted values
and produce one exact target term. -/
inductive Replay (ctx : ReadContext) : List readback.Frame → List Pat → Pat → Prop where
  | done (p : Pat) : Replay ctx [] [p] p
  | visit {v p frames values target} :
      ctx.Input v p → Replay ctx frames (p :: values) target →
      Replay ctx (.Visit v :: frames) values target
  | apply {v f x frames values target} :
      ctx.Input v (.app f x) → Replay ctx frames (.app f x :: values) target →
      Replay ctx (.Apply v :: frames) (x :: f :: values) target

def MemoAt (ctx : ReadContext) (reifier : readback.Reifier) (nodes : Slice Node) : Prop :=
  ∀ pair ∈ reifier.memo.val, ∃ p, ctx.Input pair.1 p ∧ OutputAt ctx.spell nodes reifier.names.val pair.2 p

def PhaseAt (ctx : ReadContext) (reifier : readback.Reifier) (nodes : Slice Node)
    (values : List Pat) (target : Pat) : Prop :=
  let stored := reifier.stack.val.reverse
  match reifier.phase with
  | .Stack => Replay ctx stored values target
  | .Memo v index => ∃ p, ctx.Input v p ∧ Replay ctx stored (p :: values) target ∧ index.val ≤ reifier.memo.val.length
  | .Inspect root v => ∃ p, ctx.Input root p ∧ ctx.Input v p ∧ Replay ctx stored (p :: values) target
  | .Variable root raw index =>
      ctx.Input root (.var raw.val) ∧ Replay ctx stored (.var raw.val :: values) target ∧
        AlphaCursor reifier.names.val raw index
  | .Append root node => ∃ p, ctx.Input root p ∧ Replay ctx stored (p :: values) target ∧
      NodeAt ctx.spell nodes reifier.names.val node p

inductive ValuesAt (spell : Nat → Sym) (nodes : Slice Node) (names : List Usize) :
    List Usize → List Pat → Prop where
  | nil : ValuesAt spell nodes names [] []
  | cons {id p ids ps} : OutputAt spell nodes names id p → ValuesAt spell nodes names ids ps →
      ValuesAt spell nodes names (id :: ids) (p :: ps)

theorem ValuesAt.kept {spell : Nat → Sym} {before after : Slice Node} {oldNames names : List Usize}
    {ids : List Usize} {ps : List Pat} (values : ValuesAt spell before oldNames ids ps)
    (sameNodes : Keeps before after) (sameNames : NamesKept oldNames names) :
    ValuesAt spell after names ids ps := by
  induction values with
  | nil => exact .nil
  | cons output _ ih => exact .cons (output_kept output sameNodes sameNames) ih

structure ReifierAt (ctx : ReadContext) (reifier : readback.Reifier) (nodes : Slice Node) (target : Pat) : Prop where
  keepBase : Keeps ctx.base nodes
  topological : Topological nodes
  alphaDistinct : reifier.names.val.Nodup
  memo : MemoAt ctx reifier nodes
  pending : ∃ values, ValuesAt ctx.spell nodes reifier.names.val reifier.values.val.reverse values ∧
    PhaseAt ctx reifier nodes values target

structure TermRoom (reifier : readback.Reifier) (nodes : alloc.vec.Vec Node) : Prop where
  stack : reifier.stack.val.length + 3 ≤ Usize.max
  names : reifier.names.val.length < Usize.max
  nodes : nodes.val.length < Usize.max
  memo : reifier.memo.val.length < Usize.max
  values : reifier.values.val.length < Usize.max

def ReifierObservation (ctx : ReadContext) (before : readback.Reifier) (nodes : Slice Node)
    (target : Pat) (event : readback.TermStep) (after : readback.Reifier) (recent : Slice Node) : Prop :=
  Keeps nodes recent ∧ NamesKept before.names.val after.names.val ∧
  match event with
  | .Pending => ReifierAt ctx after recent target
  | .Ready id => Topological recent ∧ after.names.val.Nodup ∧ MemoAt ctx after recent ∧
      after.stack.val = [] ∧ after.values.val = [] ∧ after.phase = .Stack ∧
      OutputAt ctx.spell recent after.names.val id target
  | .Malformed => False

theorem MemoAt.kept {ctx : ReadContext} {before after : readback.Reifier} {nodes recent : Slice Node}
    (memo : MemoAt ctx before nodes) (same : after.memo.val = before.memo.val)
    (keeps : Keeps nodes recent) (keepsNames : NamesKept before.names.val after.names.val) :
    MemoAt ctx after recent := by
  intro pair member
  rw [same] at member
  obtain ⟨p, known, output⟩ := memo pair member
  exact ⟨p, known, output_kept output keeps keepsNames⟩

private theorem same_storage {ctx : ReadContext} {before after : readback.Reifier} {nodes : Slice Node}
    {target : Pat} {stack : List Pat} (atEntry : ReifierAt ctx before nodes target)
    (names : after.names = before.names) (memo : after.memo = before.memo)
    (values : ValuesAt ctx.spell nodes before.names.val after.values.val.reverse stack)
    (phase : PhaseAt ctx after nodes stack target) :
    ReifierObservation ctx before nodes target .Pending after nodes := by
  have retained : NamesKept before.names.val after.names.val := by rw [names]; exact .refl _
  exact ⟨.refl _, retained, atEntry.keepBase, atEntry.topological, names.symm ▸ atEntry.alphaDistinct,
    atEntry.memo.kept (congrArg alloc.vec.Vec.val memo) (.refl _) retained, stack, names.symm ▸ values, phase⟩

private theorem inspect_reifier (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root current : View) (target : Pat) (well : ctx.Well) (state : ReifierAt ctx before nodes.deref target)
    (phase : before.phase = .Inspect root current) (room : TermRoom before nodes) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  obtain ⟨values, valueAt, execution⟩ := state.pending
  simp only [PhaseAt, phase] at execution
  obtain ⟨p, output, input, todo⟩ := execution
  simp only [readback.Reifier.step, phase]
  step with inspect_spec ctx nodes.deref current p well state.keepBase input as ⟨result, effect⟩
  cases result with
  | none => exact effect.elim
  | some hop =>
    cases hop with
    | Link next =>
      exact (WP.spec_ok _).mpr (same_storage state rfl rfl valueAt ⟨p, output, effect, todo⟩)
    | Ready head =>
      cases head with
      | Var raw =>
        change p = .var raw.val at effect
        subst p
        exact (WP.spec_ok _).mpr (same_storage state rfl rfl valueAt
          ⟨output, todo, by simp [AlphaCursor]⟩)
      | Sym code =>
        exact (WP.spec_ok _).mpr (same_storage state rfl rfl valueAt
          ⟨p, output, todo, effect⟩)
      | App left right =>
        obtain ⟨f, x, fn, arg, rfl⟩ := effect
        have stackRoom := room.stack
        dsimp only
        step with alloc.vec.Vec.push_spec before.stack (.Apply root) (by scalar_tac) as ⟨applyStack, applied⟩
        step with alloc.vec.Vec.push_spec applyStack (.Visit right) (by rw [applied]; simp; scalar_tac) as ⟨rightStack, addedRight⟩
        step with alloc.vec.Vec.push_spec rightStack (.Visit left) (by rw [addedRight, applied]; simp; scalar_tac) as ⟨leftStack, addedLeft⟩
        refine same_storage state ?_ ?_ valueAt ?_
        · rfl
        · rfl
        simp only [PhaseAt, addedLeft, addedRight, applied, List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .visit fn (.visit arg (.apply output todo))

private theorem variable_reifier (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root : View) (raw index : Usize) (target : Pat) (state : ReifierAt ctx before nodes.deref target)
    (phase : before.phase = .Variable root raw index) (room : TermRoom before nodes) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  obtain ⟨values, valueAt, execution⟩ := state.pending
  simp only [PhaseAt, phase] at execution
  obtain ⟨input, todo, active⟩ := execution
  apply WP.spec_mono (variable_step_spec before ctx nodes root raw index phase active state.alphaDistinct room.names)
  rintro ⟨event, after, recent⟩ ⟨rfl, rfl, result⟩
  cases result with
  | search next _ cursor =>
    exact same_storage state rfl rfl valueAt ⟨input, todo, cursor⟩
  | resolve names found keeps distinct =>
    exact ⟨.refl _, keeps, state.keepBase, state.topological, distinct, state.memo.kept rfl (.refl _) keeps,
      values, valueAt.kept (.refl _) keeps, ⟨_, input, todo, ⟨raw, found, rfl⟩⟩⟩

private theorem append_reifier (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root : View) (node : Node) (target : Pat)
    (state : ReifierAt ctx before nodes.deref target) (phase : before.phase = .Append root node)
    (room : TermRoom before nodes) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  obtain ⟨values, valueAt, execution⟩ := state.pending
  simp only [PhaseAt, phase] at execution
  obtain ⟨p, input, todo, meaning⟩ := execution
  apply WP.spec_mono (append_step_spec ctx before nodes root node p phase state.topological
    meaning room.nodes room.memo room.values)
  rintro ⟨event, after, recent⟩ ⟨rfl, result⟩
  obtain ⟨_, kept, topo, output, memo, vals, actual⟩ := result
  have sameNames : before.names = after.names := by rw [actual]
  have sameStack : before.stack = after.stack := by rw [actual]
  have retained : NamesKept before.names.val after.names.val := by rw [← sameNames]; exact .refl _
  refine ⟨kept, retained, state.keepBase.trans kept, topo, sameNames ▸ state.alphaDistinct, ?_, p :: values, ?_, ?_⟩
  · intro pair member
    rw [memo, List.mem_append, List.mem_singleton] at member
    rcases member with already | rfl
    · obtain ⟨other, key, term⟩ := state.memo pair already
      exact ⟨other, key, output_kept term kept retained⟩
    · exact ⟨p, input, sameNames ▸ output⟩
  · rw [vals, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact .cons (sameNames ▸ output) (valueAt.kept kept retained)
  · have newPhase : after.phase = .Stack := by rw [actual]
    simpa only [PhaseAt, newPhase, ← sameStack] using todo


private theorem memo_reifier (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root : View) (index : Usize) (target : Pat)
    (state : ReifierAt ctx before nodes.deref target) (phase : before.phase = .Memo root index)
    (room : TermRoom before nodes) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  obtain ⟨values, valueAt, execution⟩ := state.pending
  simp only [PhaseAt, phase] at execution
  obtain ⟨p, input, todo, inside⟩ := execution
  simp only [readback.Reifier.step, phase]
  rw [Runtime.Term.slice_get_list, Runtime.Term.deref_list, bind_ok]
  cases read : before.memo.val[index.val]? with
  | none => exact (WP.spec_ok _).mpr (same_storage state rfl rfl valueAt ⟨p, input, input, todo⟩)
  | some pair =>
    obtain ⟨key, id⟩ := pair
    dsimp only
    have exactIndex := (List.getElem?_eq_some_iff.mp read).1
    change (if key.term = root.term then
      if key.offset = root.offset then do
        let v ← alloc.vec.Vec.push before.values id
        ok (readback.TermStep.Pending, { before with phase := .Stack, values := v }, nodes)
      else do
        let i ← index + 1#usize
        ok (readback.TermStep.Pending, { before with phase := .Memo root i }, nodes)
      else do
        let i ← index + 1#usize
        ok (readback.TermStep.Pending, { before with phase := .Memo root i }, nodes)) ⦃
      event after recent => ReifierObservation ctx before nodes.deref target event after recent.deref ⦄
    split
    · rename_i address
      split
      · rename_i offset
        have same := Runtime.Term.view_eq address offset
        have member := List.mem_of_getElem? read
        obtain ⟨other, keyInput, output⟩ := state.memo (key, id) member
        have exactTerm := ctx.input_unique (same ▸ keyInput) input
        step with alloc.vec.Vec.push_spec before.values id room.values as ⟨afterValues, stored⟩
        refine same_storage state ?_ ?_ ?_ todo
        · rfl
        · rfl
        · rw [stored, List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact .cons (exactTerm ▸ output) valueAt
      · step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
        exact same_storage state rfl rfl valueAt ⟨p, input, todo, by scalar_tac⟩
    · step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      exact same_storage state rfl rfl valueAt ⟨p, input, todo, by scalar_tac⟩

private theorem pop_empty {α : Type} (copy : core.marker.Copy α) (stack : alloc.vec.Vec α)
    (empty : stack.val = []) : readback.take_last copy stack = .ok (none, stack) := by
  have zero : stack.length = 0 := by simp [alloc.vec.Vec.length, empty]
  simp [readback.take_last, alloc.vec.Vec.is_empty, zero]

private theorem reverse_last {α : Type} {old rest : List α} {top : α}
    (physical : old.reverse = top :: rest) : old = rest.reverse ++ [top] := by
  have reverse := congrArg List.reverse physical
  simpa using reverse

private theorem stack_reifier (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (target : Pat) (state : ReifierAt ctx before nodes.deref target) (phase : before.phase = .Stack) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  obtain ⟨values, valueAt, execution⟩ := state.pending
  simp only [PhaseAt, phase] at execution
  simp only [readback.Reifier.step, phase]
  generalize stackEq : before.stack.val.reverse = stack at execution
  cases execution with
  | done _ =>
    have empty : before.stack.val = [] := List.reverse_eq_nil_iff.mp stackEq
    rw [pop_empty _ _ empty, bind_ok]
    have hadValue : ∃ id, before.values.val.reverse = [id] ∧ OutputAt ctx.spell nodes.deref before.names.val id target := by
      generalize eq : before.values.val.reverse = stored at valueAt
      cases valueAt with
      | cons output rest => cases rest; exact ⟨_, rfl, output⟩
    obtain ⟨id, hadValue, output⟩ := hadValue
    have single : before.values.val = [] ++ [id] := reverse_last hadValue
    step with pop_spec core.marker.CopyUsize before.values [] id single as ⟨item, finished, reported, chopped⟩
    rw [reported]
    exact (WP.spec_ok _).mpr ⟨.refl _, .refl _, state.topological, state.alphaDistinct, state.memo, empty, chopped, rfl, output⟩
  | visit input todo =>
    have last := reverse_last stackEq
    step with pop_spec readback.Frame.Insts.CoreMarkerCopy before.stack _ _ last as ⟨item, afterStack, reported, popped⟩
    rw [reported]
    refine (WP.spec_ok _).mpr ?_
    refine same_storage state ?_ ?_ valueAt ?_
    · rfl
    · rfl
    · simp only [PhaseAt, popped, List.reverse_reverse]
      exact ⟨_, input, todo, by simp⟩
  | @apply root f x frames prior target input todo =>
    have last := reverse_last stackEq
    step with pop_spec readback.Frame.Insts.CoreMarkerCopy before.stack _ _ last as ⟨item, afterStack, reported, popped⟩
    rw [reported]
    have valuesHere : ∃ arg fn ids, before.values.val.reverse = arg :: fn :: ids ∧
        OutputAt ctx.spell nodes.deref before.names.val arg x ∧ OutputAt ctx.spell nodes.deref before.names.val fn f ∧
        ValuesAt ctx.spell nodes.deref before.names.val ids prior := by
      generalize eq : before.values.val.reverse = stored at valueAt
      cases valueAt with
      | cons arg rest => cases rest with | cons fn below => exact ⟨_, _, _, rfl, arg, fn, below⟩
    obtain ⟨arg, fn, ids, taken, readsArg, readsFn, below⟩ := valuesHere
    have first := reverse_last taken
    step with pop_spec core.marker.CopyUsize before.values _ _ first as ⟨outArg, remain, reportedArg, poppedArg⟩
    rw [reportedArg]
    have second : remain.val = ids.reverse ++ [fn] := by simpa only [List.reverse_cons] using poppedArg
    step with pop_spec core.marker.CopyUsize remain _ _ second as ⟨outFn, tail, reportedFn, poppedFn⟩
    rw [reportedFn]
    refine (WP.spec_ok _).mpr ?_
    refine same_storage (stack := prior) state ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rw [poppedFn, List.reverse_reverse]
      exact below
    · simp only [PhaseAt, popped, List.reverse_reverse]
      exact ⟨_, input, todo, ⟨f, x, readsFn, readsArg, rfl⟩⟩

/-- One credit of the actual source or solved reifier preserves the target
interpretation and the growing shared arena and alpha map. A ready handle
denotes exactly the originally requested term under that map. -/
theorem reifier_step_spec (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (target : Pat) (well : ctx.Well) (state : ReifierAt ctx before nodes.deref target)
    (room : TermRoom before nodes) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      ReifierObservation ctx before nodes.deref target event after recent.deref ⦄ := by
  cases phase : before.phase with
  | Stack => exact stack_reifier ctx before nodes target state phase
  | Inspect root current => exact inspect_reifier ctx before nodes root current target well state phase room
  | Variable root raw index => exact variable_reifier ctx before nodes root raw index target state phase room
  | Memo root index => exact memo_reifier ctx before nodes root index target state phase room
  | Append root node => exact append_reifier ctx before nodes root node target state phase room

/-- The startup state for each actual row root shares the names and memo
retained by previous roots. -/
theorem reifier_visit_at (ctx : ReadContext) (before : readback.Reifier) (nodes : Slice Node)
    (root : View) (target : Pat) (keeps : Keeps ctx.base nodes) (topological : Topological nodes)
    (names : before.names.val.Nodup) (memo : MemoAt ctx before nodes)
    (phase : before.phase = .Stack) (stack : before.stack.val = [.Visit root]) (values : before.values.val = [])
    (input : ctx.Input root target) : ReifierAt ctx before nodes target := by
  refine ⟨keeps, topological, names, memo, [], ?_, ?_⟩
  · rw [values]; exact .nil
  · simpa only [PhaseAt, phase, stack, List.reverse_singleton] using Replay.visit input (.done target)

end RwLogVerified.DirectReference
