import RwLogVerified.NativeReadbackMap
import RwLogVerified.NativeReadbackArena

/-! The bound native reifier uses the same term inspection and record
semantics as the verified matcher and row interpretation. -/

namespace RwLogVerified.NativeReifier

open Aeneas Aeneas.Std Result rwlog_native_answers RwLogAnswers
open NativeReadbackMap (find view_eq insert_exact lookup_exact)
open Runtime.Term (RootPath)

abbrev View := NativeMatcher.NView
abbrev Bank := NativeEquation.Registers
abbrev Store := rwlog_native_answers.ArenaReadStore
abbrev Root := readback.Root View
noncomputable abbrev live := ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView

def nodes (store : Store) := NativeObservation.termSlice store.arena

def bankView (bank : Bank) := alloc.vec.Vec.deref (NativeMatcher.bindings bank)

def codes (store : Store) := NativeReadbackMap.Alpha.codes store.variables

def memo (store : Store) (key : View) := find store.nodes key

def RootAt (nodes : Slice Runtime.Term.Node) (bindings : Slice (Option Runtime.Term.View)) (source : View) : Root → Prop
  | .Variable slot => Runtime.Term.Ready nodes bindings (NativeMatcher.view source) (.Var slot)
  | .Symbol => ∃ symbol, Runtime.Term.Ready nodes bindings (NativeMatcher.view source) (.Sym symbol)
  | .Application left right => Runtime.Term.Ready nodes bindings (NativeMatcher.view source)
      (.App (NativeMatcher.view left) (NativeMatcher.view right))
  | .Link next => Runtime.Term.Link nodes bindings (NativeMatcher.view source) (NativeMatcher.view next)

theorem inspect_bound (store : Store) (bank : Bank) (key : View) (scope : store.scope = .Bound bank) :
    live.inspect store key ⦃ response =>
      match response with
      | .Ok instruction => RootAt (nodes store) (bankView bank) key instruction
      | .Err reason => reason = .Malformed ⦄ := by
  change ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.inspect store key ⦃ _ ⦄
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.inspect Scope.hop
  rw [scope]
  simp only [rwlog_native_graph.arena.Arena.impl.nodes, bind_ok, Aeneas.Std.bind_assoc]
  refine WP.spec_bind (NativeMatcher.hop_correct_banked store.arena.nodes.deref bank key) ?_
  intro response validated
  cases response with
  | Err reason =>
    simp [core.result.Result.map_err, Scope.hop.closure.Insts.CoreOpsFunctionFnOnceTupleErrorAnswerError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok value =>
    cases value with
    | Link next =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop]
      exact validated
    | Ready ready =>
      cases ready with
      | App left right =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop]
        exact validated
      | Var slot =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop]
        exact validated
      | Sym code =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop]
        exact ⟨code, validated⟩

/-- The unbound reifier executes the native width read. Its logical binding
bank contains one absent entry per slot and causes no native allocation. -/
def blankBank (width : Usize) : Bank :=
  alloc.vec.Vec.from (List.replicate width.val none) (by simp only [List.length_replicate]; scalar_tac)

theorem binding_values (bank : Bank) :
    (NativeMatcher.bindings bank).val = bank.val.map (Option.map NativeMatcher.view) := by
  change (alloc.vec.Vec.from (bank.val.map (Option.map NativeMatcher.view)) _).val = _
  exact alloc.vec.Vec.from_val _ _

theorem blank_bank_values (width : Usize) : (bankView (blankBank width)).val = List.replicate width.val none := by
  simp [bankView, blankBank, alloc.vec.Vec.deref, binding_values]

def ScopeAt (scope : Scope) (bank : Bank) : Prop :=
  scope = .Bound bank ∨ ∃ width, scope = .Unbound width ∧ bank = blankBank width

private theorem raw_read_exact (source : Slice NativeMatcher.NNode) (key : View) (width : Usize) :
    rwlog_native_answers.rwlog_term.view.read source key width ⦃ out =>
      match out with
      | .Ok head => Runtime.Term.HeadAt (NativeMatcher.nodes source) width.val (NativeMatcher.view key) (NativeMatcher.head head)
      | .Err _ => True ⦄ := by
  have checked := Runtime.Term.read_spec (NativeMatcher.nodes source) (NativeMatcher.view key) width
  rw [← NativeMatcher.read_corresponds] at checked
  cases observed : rwlog_native_answers.rwlog_term.view.read source key width with
  | ret result =>
    rw [observed, NativeMatcher.effectMap, bind_ok, WP.spec_ok] at checked
    cases result with
    | Ok head =>
      change Runtime.Term.HeadAt _ _ _ (NativeMatcher.head head) at checked
      exact (WP.spec_ok _).mpr checked
    | Err _ => exact (WP.spec_ok _).mpr trivial
  | vis effect resume =>
    rw [observed, NativeMatcher.effectMap, bind_vis, WP.spec_vis] at checked
    exact checked.elim
  | div =>
    rw [observed, NativeMatcher.effectMap, bind_div, WP.spec_div] at checked
    exact checked.elim

theorem inspect_unbound (store : Store) (key : View) (width : Usize) (scope : store.scope = .Unbound width) :
    live.inspect store key ⦃ response =>
      match response with
      | .Ok instruction => RootAt (nodes store) (bankView (blankBank width)) key instruction
      | .Err reason => reason = .Malformed ⦄ := by
  change ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.inspect store key ⦃ _ ⦄
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.inspect Scope.hop
  rw [scope]
  simp only [rwlog_native_graph.arena.Arena.impl.nodes, bind_ok, Aeneas.Std.bind_assoc]
  refine WP.spec_bind (raw_read_exact store.arena.nodes.deref key width) ?_
  intro response validated
  have bankWidth : (bankView (blankBank width)).val.length = width.val := by rw [blank_bank_values, List.length_replicate]
  cases response with
  | Err reason =>
    simp [core.result.Result.map, core.result.Result.map_err, Scope.hop.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorAnswerError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok root =>
    cases root with
    | App left right =>
      simp [core.result.Result.map, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop,
        P.Insts.CoreOpsFunctionFnOnceTupleHeadHop.call_once, rwlog_native_answers.rwlog_term.view.Hop.Ready.constructor]
      exact ⟨by rw [bankWidth]; exact validated, trivial⟩
    | Var slot =>
      simp [core.result.Result.map, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop,
        P.Insts.CoreOpsFunctionFnOnceTupleHeadHop.call_once, rwlog_native_answers.rwlog_term.view.Hop.Ready.constructor]
      have head : Runtime.Term.HeadAt (nodes store) width.val (NativeMatcher.view key) (.Var slot) := validated
      obtain ⟨raw, stored, offset, inside⟩ := head
      refine ⟨by rw [bankWidth]; exact validated, ?_⟩
      change (bankView (blankBank width)).val[slot.val]? = some none
      simp [blank_bank_values, inside]
    | Sym code =>
      simp [core.result.Result.map, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, readback.root_from_hop,
        P.Insts.CoreOpsFunctionFnOnceTupleHeadHop.call_once, rwlog_native_answers.rwlog_term.view.Hop.Ready.constructor]
      exact ⟨code, by rw [← bankWidth] at validated; exact ⟨validated, trivial⟩⟩

theorem inspect (store : Store) (bank : Bank) (key : View) (scope : ScopeAt store.scope bank) :
    live.inspect store key ⦃ response =>
      match response with
      | .Ok instruction => RootAt (nodes store) (bankView bank) key instruction
      | .Err reason => reason = .Malformed ⦄ := by
  rcases scope with bound | ⟨width, unbound, rfl⟩
  · exact inspect_bound store bank key bound
  · exact inspect_unbound store key width unbound

theorem lookup_exact (store : Store) (key : View) :
    ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.lookup store key = .ok (memo store key) := by
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.lookup
  rw [NativeReadbackMap.lookup_exact _ _ view_eq]
  exact bind_ok _ _

def Framed (before after : Store) : Prop := after.scope = before.scope ∧ after.variables = before.variables ∧ after.arena = before.arena

def Written (before after : Store) (keys : List View) (value : Usize) : Prop :=
  Framed before after ∧ ∀ key, memo after key = if key ∈ keys then some value else memo before key

private noncomputable abbrev write := rwlog_native_answers.insert (V := Usize)
  rwlog_native_answers.rwlog_term.view.View.Insts.CoreCmpEq rwlog_native_answers.rwlog_term.view.View.Insts.CoreHashHash

theorem remember_exact (store : Store) (key : View) (value : Usize) :
    live.remember store key value ⦃ out =>
      match out.1 with
      | .Ok _ => Written store out.2 [key] value
      | .Err reason => reason = .Capacity ∧ out.2 = store ⦄ := by
  change ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.remember store key value ⦃ _ ⦄
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.remember
  refine WP.spec_bind (insert_exact _ _ view_eq store.nodes key value) ?_
  rintro ⟨result, names⟩ receipt
  cases result with
  | Err reason =>
    obtain ⟨capacity, kept⟩ := receipt
    change names = store.nodes at kept
    subst names
    exact (WP.spec_ok _).mpr ⟨capacity, by cases store; rfl⟩
  | Ok _ =>
    exact (WP.spec_ok _).mpr ⟨⟨rfl, rfl, rfl⟩, fun query => by
      simpa [memo] using receipt.2.finds query⟩

private theorem save_pair (store : Store) (first second : View) (value : Usize) :
    (do
      let (r, names) ← write store.nodes second value
      let op ← core.result.Result.Insts.CoreOpsTry.branch r
      match op with
      | .Continue _ =>
        let (finish, after) ← write names first value
        .ok (finish, { store with nodes := after })
      | .Break residual =>
        let problem ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame AnswerError) residual
        .ok (problem, { store with nodes := names })) ⦃ outcome =>
      match outcome.1 with
      | .Ok _ => Written store outcome.2 [first, second] value
      | .Err reason => reason = .Capacity ⦄ := by
  refine WP.spec_bind (insert_exact _ _ view_eq store.nodes second value) ?_
  rintro ⟨r, names⟩ wrote
  cases r with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact wrote.1
  | Ok _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    refine WP.spec_bind (insert_exact _ _ view_eq names first value) ?_
    rintro ⟨result, after⟩ receipt
    cases result with
    | Err reason => exact (WP.spec_ok _).mpr receipt.1
    | Ok _ =>
      apply (WP.spec_ok _).mpr
      refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      intro query
      change find after query = if query ∈ [first, second] then some value else find store.nodes query
      rw [receipt.2.finds, wrote.2.finds]
      by_cases primary : query = first <;> by_cases secondary : query = second <;> simp [primary, secondary]

theorem remember_resolved_exact (store : Store) (original cursor : View) (value : Usize) :
    ArenaReadStore.remember_resolved store original cursor value ⦃ outcome =>
      match outcome.1 with
      | .Ok _ => Written store outcome.2 [original, cursor] value
      | .Err reason => reason = .Capacity ⦄ := by
  unfold ArenaReadStore.remember_resolved
  split
  · exact save_pair store original cursor value
  · rename_i sameTerm
    split
    · exact save_pair store original cursor value
    · rename_i sameOffset
      have same : cursor = original := by
        obtain ⟨a, b⟩ := original
        obtain ⟨c, d⟩ := cursor
        have first : a = c := UScalar.eq_of_val_eq (by simpa using sameTerm)
        have second : b = d := UScalar.eq_of_val_eq (by simpa using sameOffset)
        subst c
        subst d
        rfl
      subst cursor
      refine WP.spec_mono (remember_exact store original value) ?_
      rintro ⟨r, after⟩ receipt
      cases r with
      | Err _ => exact receipt.1
      | Ok _ => simpa [Written] using receipt

structure StateAt (store : Store) (bank : Bank) : Prop where
  scope : ScopeAt store.scope bank
  issued : NativeReadbackArena.Issued store.arena
  alpha : NativeReadbackMap.Alpha.Valid store.variables
  reified : ∀ key handle, memo store key = some handle →
    Reifies (nodes store) (bankView bank) (codes store) (NativeMatcher.view key) handle

structure AdvanceAt (before after : Store) (bank : Bank) : Prop where
  state : StateAt after bank
  stable : PrefixAt (nodes before) (nodes after)
  codesAppend : ∃ additional, codes after = codes before ++ additional

theorem stayed (before : Store) (bank : Bank) (valid : StateAt before bank) : AdvanceAt before before bank :=
  ⟨valid, PrefixAt.refl _, ⟨[], by simp⟩⟩

private theorem install_preserves {before after : Store} {bank : Bank} {keys : List View} {handle : Usize}
    (writes : Written before after keys handle) (valid : StateAt before bank)
    (fresh : ∀ key ∈ keys, Reifies (nodes before) (bankView bank) (codes before) (NativeMatcher.view key) handle) :
    AdvanceAt before after bank := by
  obtain ⟨⟨scope, alpha, arena⟩, writes⟩ := writes
  have order : codes after = codes before := congrArg NativeReadbackMap.Alpha.codes alpha
  have terms : nodes after = nodes before := congrArg NativeObservation.termSlice arena
  refine ⟨⟨scope.symm ▸ valid.scope, arena.symm ▸ valid.issued, alpha.symm ▸ valid.alpha, ?_⟩,
    terms.symm ▸ PrefixAt.refl _, ⟨[], by simp [order]⟩⟩
  intro key id selected
  rw [writes key] at selected
  rw [terms, order]
  by_cases added : key ∈ keys
  · simp only [added, ite_true, Option.some.injEq] at selected
    exact selected ▸ fresh key added
  · simp only [added, ite_false] at selected
    exact valid.reified key id selected

private theorem preserved_cache {before after : Store} {bank : Bank} (valid : StateAt before bank)
    (same : ∀ key, memo after key = memo before key) (stable : NativeReadbackArena.Stable before.arena after.arena)
    (scope : after.scope = before.scope) (alphabet : NativeReadbackMap.Alpha.Valid after.variables)
    (order : ∃ additional, codes after = codes before ++ additional) : AdvanceAt before after bank := by
  obtain ⟨added, grew⟩ := order
  refine ⟨⟨scope.symm ▸ valid.scope, stable.issued, alphabet, ?_⟩, stable.nodes, ⟨added, grew⟩⟩
  intro key id checked
  rw [same key] at checked
  rw [grew]
  exact (valid.reified key id checked).stable stable.nodes added

private theorem AdvanceAt.trans {a b c : Store} {bank : Bank} (first : AdvanceAt a b bank) (next : AdvanceAt b c bank) :
    AdvanceAt a c bank := by
  obtain ⟨left, atLeft⟩ := first.codesAppend
  obtain ⟨right, atRight⟩ := next.codesAppend
  exact ⟨next.state, first.stable.trans next.stable, ⟨left ++ right, by rw [atRight, atLeft, List.append_assoc]⟩⟩

private theorem child_issued {nodes : Slice Runtime.Term.Node} {bindings : Slice (Option Runtime.Term.View)}
    {allocated : List Nat} {value : Runtime.Term.View} {handle : Usize}
    (checked : Reifies nodes bindings allocated value handle) : handle.val < nodes.val.length := by
  induction checked with
  | link _ _ ih => exact ih
  | var _ _ stored => exact (List.getElem?_eq_some_iff.mp stored.1).1
  | sym ready => exact (List.getElem?_eq_some_iff.mp ready.1).1
  | app _ _ _ stored => exact (List.getElem?_eq_some_iff.mp stored.1).1

private theorem reify_variable_exact (store : Store) (bank : Bank) (valid : StateAt store bank) (slot : Usize)
    (room : NativeReadbackArena.Room store.arena) :
    reify_variable store.variables slot store.arena ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok handle => ∃ denseSlot, NativeReadbackMap.Alpha.AllocationAt store.variables outcome.2.1 slot denseSlot ∧
        NativeReadbackArena.Stable store.arena outcome.2.2 ∧
        Stored (NativeObservation.termSlice outcome.2.2) handle (.Var denseSlot) ⦄ := by
  unfold reify_variable
  refine WP.spec_bind (NativeReadbackMap.Alpha.local_slot_exact store.variables slot valid.alpha) ?_
  rintro ⟨result, names⟩ receipt
  cases result with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok denseSlot =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    refine WP.spec_bind (NativeReadbackArena.intern_checked_exact store.arena (.Var denseSlot) valid.issued room trivial) ?_
    intro outcome checked
    obtain ⟨result, after⟩ := outcome
    cases result with
    | Err _ => exact (WP.spec_ok _).mpr trivial
    | Ok term => exact (WP.spec_ok _).mpr ⟨denseSlot, receipt, checked⟩

private theorem saved_pair_evidence {before after : Store} {bank : Bank} {original cursor : View} {handle : Usize}
    (writes : Written before after [original, cursor] handle) (valid : StateAt before bank)
    (root : Reifies (nodes before) (bankView bank) (codes before) (NativeMatcher.view original) handle)
    (subterm : Reifies (nodes before) (bankView bank) (codes before) (NativeMatcher.view cursor) handle) :
    AdvanceAt before after bank ∧ memo after original = some handle := by
  refine ⟨install_preserves writes valid ?_, ?_⟩
  · intro key present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact root
    · exact subterm
  · rw [writes.2]
    simp

theorem cached_follow_exact (store : Store) (bank : Bank) (valid : StateAt store bank) (original cursor : View)
    (hops : Nat) (path : RootPath (nodes store) (bankView bank) (NativeMatcher.view original) hops (NativeMatcher.view cursor))
    (handle : Usize) (saved : memo store cursor = some handle) :
    live.remember store original handle ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => AdvanceAt store outcome.2 bank ∧ memo outcome.2 original = some handle ⦄ := by
  refine WP.spec_mono (remember_exact store original handle) ?_
  rintro ⟨status, after⟩ receipt
  cases status with
  | Err _ => trivial
  | Ok _ =>
    have reified := finish_cached path (valid.reified cursor handle saved)
    refine ⟨install_preserves receipt valid ?_, ?_⟩
    · intro key atKey
      have same := List.mem_singleton.mp atKey
      subst key
      exact reified
    · rw [receipt.2]
      simp

theorem variable_exact (store : Store) (bank : Bank) (valid : StateAt store bank)
    (original cursor : View) (hops : Nat) (slot : Usize)
    (path : RootPath (nodes store) (bankView bank) (NativeMatcher.view original) hops (NativeMatcher.view cursor))
    (seen : RootAt (nodes store) (bankView bank) cursor (.Variable slot)) (room : NativeReadbackArena.Room store.arena) :
    live.«variable» store original cursor slot ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => AdvanceAt store outcome.2 bank ∧ ∃ handle, memo outcome.2 original = some handle ⦄ := by
  change ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.variable store original cursor slot ⦃ _ ⦄
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.variable
  refine WP.spec_bind (reify_variable_exact store bank valid slot room) ?_
  rintro ⟨result, alpha, arena⟩ observed
  cases result with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok handle =>
    obtain ⟨denseSlot, code, arenaAt, stored⟩ := observed
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    let extended : Store := { store with «variables» := alpha, arena }
    have safe : AdvanceAt store extended bank := preserved_cache valid (fun _ => rfl) arenaAt rfl code.valid code.extension
    have subterm : Reifies (nodes extended) (bankView bank) (codes extended) (NativeMatcher.view cursor) handle :=
      .var (Readiness_stable safe.stable seen) code.assigned stored
    have root := finish_cached (RootPath.stable safe.stable path) subterm
    refine WP.spec_mono (remember_resolved_exact extended original cursor handle) ?_
    rintro ⟨returned, after⟩ receipt
    cases returned with
    | Err _ => trivial
    | Ok _ =>
      have checked := saved_pair_evidence receipt safe.state root subterm
      exact ⟨safe.trans checked.1, handle, checked.2⟩

theorem symbol_exact (store : Store) (bank : Bank) (valid : StateAt store bank) (original cursor : View)
    (hops : Nat) (path : RootPath (nodes store) (bankView bank) (NativeMatcher.view original) hops (NativeMatcher.view cursor))
    (seen : RootAt (nodes store) (bankView bank) cursor .Symbol) :
    live.symbol store original cursor ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => AdvanceAt store outcome.2 bank ∧ memo outcome.2 original = some cursor.term ⦄ := by
  obtain ⟨_, observed⟩ := seen
  have subterm : Reifies (nodes store) (bankView bank) (codes store) (NativeMatcher.view cursor) cursor.term := .sym observed
  have root := finish_cached path subterm
  change ArenaReadStore.remember_resolved store original cursor cursor.term ⦃ _ ⦄
  refine WP.spec_mono (remember_resolved_exact store original cursor cursor.term) ?_
  rintro ⟨returned, after⟩ receipt
  cases returned with
  | Err _ => trivial
  | Ok _ => exact saved_pair_evidence receipt valid root subterm

theorem application_exact (store : Store) (bank : Bank) (valid : StateAt store bank) (original cursor left right : View)
    (hops : Nat) (path : RootPath (nodes store) (bankView bank) (NativeMatcher.view original) hops (NativeMatcher.view cursor))
    (seen : RootAt (nodes store) (bankView bank) cursor (.Application left right)) (l r : Usize)
    (foundLeft : memo store left = some l) (foundRight : memo store right = some r)
    (room : NativeReadbackArena.Room store.arena) :
    live.application store original cursor l r ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => AdvanceAt store outcome.2 bank ∧ ∃ handle, memo outcome.2 original = some handle ⦄ := by
  have leftProof := valid.reified left l foundLeft
  have rightProof := valid.reified right r foundRight
  have childBound : NativeCompilerStorage.ChildrenAdmitted store.arena.nodes (.App l r) := by
    obtain first := child_issued leftProof
    obtain second := child_issued rightProof
    simpa [NativeCompilerStorage.ChildrenAdmitted, nodes, NativeObservation.termSlice_values] using And.intro first second
  change ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.application store original cursor l r ⦃ _ ⦄
  unfold ArenaReadStore.Insts.Rwlog_answersReadbackReadStoreView.application
  refine WP.spec_bind (NativeReadbackArena.intern_checked_exact store.arena (.App l r) valid.issued room childBound) ?_
  rintro ⟨result, arena⟩ ⟨arenaAt, stored⟩
  cases result with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok handle =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    let extended : Store := { store with arena }
    have safe : AdvanceAt store extended bank := preserved_cache valid (fun _ => rfl) arenaAt rfl valid.alpha ⟨[], by simp [extended, codes]⟩
    have leaf : Reifies (nodes extended) (bankView bank) (codes extended) (NativeMatcher.view cursor) handle :=
      .app (Readiness_stable safe.stable seen)
        (by simpa [extended, codes] using (leftProof.stable safe.stable []))
        (by simpa [extended, codes] using (rightProof.stable safe.stable [])) stored
    have root := finish_cached (RootPath.stable safe.stable path) leaf
    refine WP.spec_mono (remember_resolved_exact extended original cursor handle) ?_
    rintro ⟨status, after⟩ receipt
    cases status with
    | Err _ => trivial
    | Ok _ =>
      have exactResult := saved_pair_evidence receipt safe.state root leaf
      exact ⟨safe.trans exactResult.1, handle, exactResult.2⟩
namespace Processing

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.option.Option.ok_or core.convert.FromSame.from

abbrev Frame := readback.Frame View

noncomputable abbrev copy := rwlog_native_answers.rwlog_term.view.View.Insts.CoreMarkerCopy

private theorem reserve_keeps {T : Type} (stack : alloc.vec.Vec T) :
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve stack ⦃ outcome => outcome.2 = stack ⦄ := by
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .vector T stack stack.val.length 1#usize
  cases status <;> simp [CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve,
    reserved, core.result.Result.is_ok, WP.spec_ok]

private theorem pushed (stack : alloc.vec.Vec Frame) (entry : Frame) :
    live.push stack entry ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => outcome.2.val = stack.val ++ [entry] ⦄ := by
  change assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve stack entry ⦃ _ ⦄
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i notMax
    step with reserve_keeps stack as ⟨paid, buffer, unchanged⟩
    subst buffer
    split
    · have fits : stack.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec stack entry fits as ⟨updated, append⟩
      exact append
    · exact (WP.spec_ok _).mpr trivial

private theorem taken (stack : alloc.vec.Vec Frame) : readback.take_last copy stack ⦃ item rest =>
    Runtime.Term.Taken stack.val item rest.val ⦄ := by
  rw [readback.take_last, alloc.vec.Vec.is_empty, bind_ok]
  simp only [decide_eq_true_eq]
  split
  · rename_i empty
    have noItems := List.length_eq_zero_iff.mp empty
    exact (WP.spec_ok _).mpr ⟨noItems, noItems⟩
  · step with Usize.sub_spec (x := stack.len) (y := 1#usize) (by scalar_tac) as ⟨top, before⟩
    have inside : top.val < stack.val.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec stack top inside as ⟨item, read⟩
    have shrink : top.val < stack.length := inside
    rw [alloc.vec.Vec.resize, ite_eq_left shrink, bind_ok]
    apply (WP.spec_ok _).mpr
    simp only [WP.uncurry', Runtime.Term.Taken, alloc.vec.Vec.from_val]
    have last : stack.val.length = top.val + 1 := by scalar_tac
    simp only [List.resize, Nat.zero_le, ite_true, Nat.sub_eq_zero_of_le inside.le,
      List.replicate_zero, List.append_nil, read]
    rw [← List.take_succ_eq_append_getElem inside, ← last, List.take_length]

def FrameAt (store : Store) (bindings : Bank) : Frame → Prop
  | .Enter _ => True
  | .Follow original cursor => ∃ hops, RootPath (nodes store) (bankView bindings)
      (NativeMatcher.view original) hops (NativeMatcher.view cursor)
  | .Exit original cursor left right =>
    (∃ hops, RootPath (nodes store) (bankView bindings) (NativeMatcher.view original) hops (NativeMatcher.view cursor)) ∧
    RootAt (nodes store) (bankView bindings) cursor (.Application left right)

def StackAt (store : Store) (bindings : Bank) (items : List Frame) : Prop :=
  ∀ entry ∈ items, FrameAt store bindings entry

private theorem frame_stable {before after : Store} {bank : Bank} {entry : Frame}
    (extension : PrefixAt (nodes before) (nodes after)) (warrant : FrameAt before bank entry) : FrameAt after bank entry := by
  cases entry with
  | Enter _ => trivial
  | Follow _ _ =>
    obtain ⟨count, path⟩ := warrant
    exact ⟨count, RootPath.stable extension path⟩
  | Exit _ _ _ _ =>
    obtain ⟨⟨count, path⟩, seen⟩ := warrant
    exact ⟨⟨count, RootPath.stable extension path⟩, Readiness_stable extension seen⟩

private theorem tail_at {before after : Store} {bank : Bank} {items tail : List Frame} {entry : Frame}
    (prior : StackAt before bank items) (split : items = tail ++ [entry]) (extension : PrefixAt (nodes before) (nodes after)) :
    StackAt after bank tail := by
  intro frame there
  exact frame_stable extension (prior frame (split ▸ List.mem_append_left _ there))

private theorem push_at {before : Store} {bank : Bank} {old next : List Frame} {entry : Frame}
    (prior : StackAt before bank old) (checked : FrameAt before bank entry) (wrote : next = old ++ [entry]) :
    StackAt before bank next := by
  intro frame seen
  rw [wrote, List.mem_append, List.mem_singleton] at seen
  rcases seen with earlier | rfl
  · exact prior _ earlier
  · exact checked

private theorem top_at {before : Store} {bank : Bank} {items tail : List Frame} {entry : Frame}
    (prior : StackAt before bank items) (split : items = tail ++ [entry]) : FrameAt before bank entry :=
  prior _ (by simp [split])

/-- Every successful one-credit native frame preserves valid cached
readbacks, carries the scoped frame stack forward, and extends only the
existing arena prefix and dense alpha dictionary. -/
theorem process_exact (store : Store) (bank : Bank) (state : StateAt store bank) (pending : alloc.vec.Vec Frame)
    (initial : StackAt store bank pending.val) (room : NativeReadbackArena.Room store.arena) :
    readback.process_active copy live pending store ⦃ out =>
      match out.1 with
      | .Err _ => True
      | .Ok _ => AdvanceAt store out.2.2 bank ∧ StackAt out.2.2 bank out.2.1.val ⦄ := by
  rw [readback.process_active]
  step with taken pending as ⟨selected, tail, found⟩
  cases selected with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some frame =>
    have split : pending.val = tail.val ++ [frame] := found
    have validTail := tail_at initial split (PrefixAt.refl _)
    have validTop := top_at initial split
    simp
    cases frame with
    | Enter original =>
      simp only [lookup_exact, bind_ok]
      cases memo store original with
      | some node =>
        simp
        exact ⟨stayed store bank state, validTail⟩
      | none =>
        step with pushed tail (.Follow original original) as ⟨result, after, appended⟩
        cases result with
        | Err _ => simp
        | Ok _ =>
          simp
          exact ⟨stayed store bank state, push_at (entry := .Follow original original) validTail ⟨0, .root⟩ appended⟩
    | Follow original cursor =>
      obtain ⟨hops, path⟩ := validTop
      simp only [lookup_exact, bind_ok]
      cases looked : memo store cursor with
      | some node =>
        step with cached_follow_exact store bank state original cursor hops path node looked as ⟨result, after, checked⟩
        cases result with
        | Err _ => simp
        | Ok _ =>
          simp
          exact ⟨checked.1, tail_at initial split checked.1.stable⟩
      | none =>
        step with inspect store bank cursor state.scope as ⟨inspection, accepted⟩
        cases inspection with
        | Err _ => simp
        | Ok observed =>
          simp
          cases observed with
          | Link target =>
            step with pushed tail (.Follow original target) as ⟨result, after, appended⟩
            cases result with
            | Err _ => simp
            | Ok _ =>
              simp
              exact ⟨stayed store bank state, push_at (entry := .Follow original target) validTail ⟨hops + 1, .next path accepted⟩ appended⟩
          | Variable slot =>
            step with variable_exact store bank state original cursor hops slot path accepted room as ⟨result, after, checked⟩
            cases result with
            | Err _ => simp
            | Ok _ =>
              obtain ⟨exactStep, _, _⟩ := checked
              simp
              exact ⟨exactStep, tail_at initial split exactStep.stable⟩
          | Symbol =>
            step with symbol_exact store bank state original cursor hops path accepted as ⟨result, after, checked⟩
            cases result with
            | Err _ => simp
            | Ok _ =>
              simp
              exact ⟨checked.1, tail_at initial split checked.1.stable⟩
          | Application left right =>
            step with pushed tail (.Exit original cursor left right) as ⟨result, exit, putExit⟩
            cases result with
            | Err _ => simp
            | Ok _ =>
              simp
              step with pushed exit (.Enter right) as ⟨result, rhs, putRight⟩
              cases result with
              | Err _ => simp
              | Ok _ =>
                simp
                step with pushed rhs (.Enter left) as ⟨result, after, putLeft⟩
                cases result with
                | Err _ => simp
                | Ok _ =>
                  have exitValid := push_at (entry := .Exit original cursor left right) validTail ⟨⟨hops, path⟩, accepted⟩ putExit
                  have rightValid := push_at (entry := .Enter right) exitValid trivial putRight
                  simp
                  exact ⟨stayed store bank state, push_at (entry := .Enter left) rightValid trivial putLeft⟩
    | Exit original cursor left right =>
      obtain ⟨⟨hops, path⟩, accepted⟩ := validTop
      simp only [lookup_exact, bind_ok]
      cases first : memo store left with
      | none => simp
      | some l =>
        simp
        cases second : memo store right with
        | none => simp
        | some r =>
          simp
          step with application_exact store bank state original cursor left right hops path accepted l r first second room
            as ⟨result, after, checked⟩
          cases result with
          | Err _ => simp
          | Ok _ =>
            obtain ⟨exactStep, _, _⟩ := checked
            simp
            exact ⟨exactStep, tail_at initial split exactStep.stable⟩

/-- Unrelated append-only arena work preserves every held readback frame. -/
theorem arena_extended (store : Store) (next : NativeEquation.Arena) (bank : Bank)
    (valid : StateAt store bank) (pending : List Frame) (frames : StackAt store bank pending)
    (stable : NativeReadbackArena.Stable store.arena next) :
    AdvanceAt store { store with arena := next } bank ∧ StackAt { store with arena := next } bank pending := by
  refine ⟨preserved_cache valid (fun _ => rfl) stable rfl valid.alpha ⟨[], by simp [codes]⟩, ?_⟩
  intro frame member
  exact frame_stable stable.nodes (frames frame member)

end Processing

namespace Service

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.option.Option.ok_or core.convert.FromSame.from

open Processing (Frame StackAt FrameAt)

structure Returned (before : Store) (bank : Bank) (root : View)
    (out : core.result.Result (Option Usize) AnswerError × alloc.vec.Vec Frame × Store) : Prop where
  step : ∀ emission, out.1 = .Ok emission → AdvanceAt before out.2.2 bank ∧ StackAt out.2.2 bank out.2.1.val
  exactTerm : ∀ handle, out.1 = .Ok (some handle) → out.2.1.val = [] ∧
    Reifies (nodes out.2.2) (bankView bank) (codes out.2.2) (NativeMatcher.view root) handle

/-- A successful native service call returns the exact memoized reification
of the requested root. A suspended call retains the verified frame stack. -/
theorem service_exact (store : Store) (bank : Bank) (root : View) (pending : alloc.vec.Vec Frame)
    (state : StateAt store bank) (frames : StackAt store bank pending.val) (room : NativeReadbackArena.Room store.arena) :
    readback.service Processing.copy live pending store root ⦃ Returned store bank root ⦄ := by
  unfold readback.service
  simp only [alloc.vec.Vec.is_empty, bind_ok, decide_eq_true_eq]
  split
  · rename_i empty
    simp only [lookup_exact, bind_ok]
    cases looked : memo store root with
    | some handle =>
      apply (WP.spec_ok _).mpr
      refine ⟨fun _ _ => ⟨stayed store bank state, frames⟩, ?_⟩
      intro found same
      cases same
      exact ⟨List.length_eq_zero_iff.mp empty, state.reified root handle looked⟩
    | none =>
      step with Processing.pushed pending (.Enter root) as ⟨result, beginning, enqueued⟩
      cases result with
      | Err reason =>
        simp
        constructor <;> intro _ impossible <;> cases impossible
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have opened := Processing.push_at (entry := .Enter root) frames trivial enqueued
        step with Processing.process_exact store bank state beginning opened room as ⟨status, rest, after, observed⟩
        cases status with
        | Err reason =>
          simp
          constructor <;> intro _ impossible <;> cases impossible
        | Ok _ =>
          simp
          split
          · rename_i emptyRest
            cases saved : memo after root with
            | none =>
              simp
              constructor <;> intro _ impossible <;> cases impossible
            | some handle =>
              simp
              refine ⟨fun _ _ => observed, ?_⟩
              intro actual same
              cases same
              exact ⟨emptyRest, observed.1.state.reified root handle saved⟩
          · simp
            exact ⟨fun _ _ => observed, fun _ impossible => by cases impossible⟩
  · step with Processing.process_exact store bank state pending frames room as ⟨result, rest, after, observed⟩
    cases result with
    | Err reason =>
      simp
      constructor <;> intro _ impossible <;> cases impossible
    | Ok _ =>
      simp [lookup_exact]
      split
      · rename_i emptyRest
        cases saved : memo after root with
        | none =>
          simp
          constructor <;> intro _ impossible <;> cases impossible
        | some handle =>
          simp
          refine ⟨fun _ _ => observed, ?_⟩
          intro actual same
          cases same
          exact ⟨emptyRest, observed.1.state.reified root handle saved⟩
      · simp
        exact ⟨fun _ _ => observed, fun _ impossible => by cases impossible⟩

end Service

end RwLogVerified.NativeReifier
