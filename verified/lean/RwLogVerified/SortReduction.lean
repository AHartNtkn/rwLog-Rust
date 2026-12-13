import RwLogVerified.TableScan

/-! Soundness of the bounded propagation of one variable's tree automaton state. -/
namespace RwLogVerified.SortReduction

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node TermAt slice_get_list view_eq)
open SourceCertificate (returnedBind)
open DirectReference (RowSpanAt)
open alloc.vec (Vec)
open sort_reduction (RowSortReduction ReductionStep)

private inductive NodePattern (nodes : Slice Node) (spell : Nat → Sym) (width : Nat) : Node → Pat → Prop where
  | var (slot : Usize) : NodePattern nodes spell width (.Var slot) (.var slot.val)
  | sym (code : Usize) : NodePattern nodes spell width (.Sym code) (.sym (spell code.val))
  | app {left right : Usize} {a b : Pat}
      (lhs : TermAt nodes spell width ⟨left, 0#usize⟩ a)
      (rhs : TermAt nodes spell width ⟨right, 0#usize⟩ b) :
      NodePattern nodes spell width (.App left right) (.app a b)

private theorem read_node {nodes : Slice Node} {spell : Nat → Sym} {width : Nat} {index : Usize} {pat : Pat}
    (typed : TermAt nodes spell width ⟨index, 0#usize⟩ pat) :
    ∃ node, nodes.val[index.val]? = some node ∧ NodePattern nodes spell width node pat := by
  generalize viewAt : (⟨index, 0#usize⟩ : Runtime.Term.View) = view at typed
  cases typed with
  | @var v slot root =>
    obtain rfl := viewAt.symm
    obtain ⟨raw, stored, shifted, _⟩ := root
    have same : raw = slot := UScalar.eq_of_val_eq (by simpa using shifted.symm)
    subst raw
    exact ⟨_, stored, .var slot⟩
  | @sym v code root =>
    obtain rfl := viewAt.symm
    exact ⟨_, root, .sym code⟩
  | @app v left right a b root lhs rhs =>
    obtain rfl := viewAt.symm
    obtain ⟨stored, offsetL, offsetR, _, _⟩ := root
    have leftAt : left = ⟨left.term, 0#usize⟩ := view_eq rfl offsetL
    have rightAt : right = ⟨right.term, 0#usize⟩ := view_eq rfl offsetR
    exact ⟨_, stored, .app (leftAt ▸ lhs) (rightAt ▸ rhs)⟩

private theorem node_pattern {nodes : Slice Node} {spell : Nat → Sym} {width : Nat} {index : Usize}
    {pat : Pat} {node : Node} (typed : TermAt nodes spell width ⟨index, 0#usize⟩ pat)
    (read : nodes.val[index.val]? = some node) : NodePattern nodes spell width node pat := by
  obtain ⟨other, found, shape⟩ := read_node typed
  obtain rfl := Option.some.inj (read.symm.trans found)
  exact shape

private theorem row_guard {nodes : ScopedSpans.Nodes} {guards : ScopedSpans.Guards} {row : machine.Row}
    {spell : Nat → Sym} {span : Span} {index handle : Usize}
    (rowAt : RowSpanAt nodes.deref spell guards.val row span)
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle) :
    ∃ pat ∈ span.c, TermAt nodes.deref spell row.width.val ⟨handle, 0#usize⟩ pat := by
  let offset := index.val - row.first_guard.val
  have address : row.first_guard.val + offset = index.val := by omega
  have count := rowAt.guardCount
  have inside : offset < span.c.length := by omega
  have selected : span.c[offset]? = some span.c[offset] := List.getElem?_eq_getElem inside
  obtain ⟨_, loaded, typed⟩ := rowAt.guardAt offset _ selected
  rw [address, stored] at loaded
  obtain rfl := Option.some.inj loaded
  exact ⟨_, List.mem_of_getElem? selected, typed⟩

private theorem requirement_reads {automaton : ground.Automaton} {nodes : Slice Node} {guard arg col : Usize}
    (ran : span_match.sort_requirement automaton (.Generated nodes) guard = .ok (some (arg, col))) :
    ∃ (function code : Usize),
      span_match.pattern_node (.Generated nodes) guard = .ok (some (.App function arg)) ∧
      span_match.pattern_node (.Generated nodes) function = .ok (some (.Sym code)) ∧
      ground.knows_symbol automaton code = .ok true ∧ ground.sort_column automaton code = .ok (some col) := by
  unfold span_match.sort_requirement at ran
  obtain ⟨node, read, ran⟩ := returnedBind ran
  cases node with
  | none => simp at ran
  | some node =>
    cases node with
    | Var _ | Sym _ => simp at ran
    | App function argument =>
      obtain ⟨head, readHead, ran⟩ := returnedBind ran
      cases head with
      | none => simp at ran
      | some head =>
        cases head with
        | Var _ | App _ _ => simp at ran
        | Sym code =>
          obtain ⟨known, checked, ran⟩ := returnedBind ran
          cases known with
          | false => simp at ran
          | true =>
            obtain ⟨column, selected, ran⟩ := returnedBind ran
            cases column with
            | none => simp at ran
            | some column =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective ran))
              exact ⟨function, code, read, readHead, checked, selected⟩

private theorem generated_read {nodes : Slice Node} {id : Usize} {node : Node}
    (ran : span_match.pattern_node (.Generated nodes) id = .ok (some node)) :
    nodes.val[id.val]? = some node := by
  cases found : nodes.val[id.val]? <;> simp [span_match.pattern_node, slice_get_list, bind_ok, found] at ran ⊢
  exact ran

private theorem requirement_read {automaton : ground.Automaton} {nodes : Slice Node} {guard arg col : Usize}
    {spell : Nat → Sym} {width : Nat} {pat : Pat}
    (typed : TermAt nodes spell width ⟨guard, 0#usize⟩ pat)
    (ran : span_match.sort_requirement automaton (.Generated nodes) guard = .ok (some (arg, col))) :
    ∃ (code : Usize) (argument : Pat),
      ground.knows_symbol automaton code = .ok true ∧ ground.sort_column automaton code = .ok (some col) ∧
      TermAt nodes spell width ⟨arg, 0#usize⟩ argument ∧ pat = .app (.sym (spell code.val)) argument := by
  obtain ⟨_, code, read, readHead, known, selected⟩ := requirement_reads ran
  cases node_pattern typed (generated_read read) with
  | app lhs rhs =>
    cases node_pattern lhs (generated_read readHead) with
    | sym _ => exact ⟨code, _, known, selected, rhs, rfl⟩

private theorem checked_sub {hi lo index : Usize} (ran : hi.checked_sub lo = some index) :
    lo.val ≤ hi.val ∧ index.val = hi.val - lo.val := by
  have spec := Usize.checked_sub_bv_spec hi lo
  rw [ran] at spec
  exact ⟨spec.1, spec.2.1⟩

private theorem checked_add {a b sum : Usize} (ran : a.checked_add b = some sum) :
    sum.val = a.val + b.val := by
  have spec := Usize.checked_add_bv_spec a b
  rw [ran] at spec
  exact spec.2.1

private def NodeState (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (row : machine.Row)
    (slot anchor index result : Usize) : Prop :=
  ∀ {spell M stateAt σ pat}, TableScan.SortStatesAt scope spell M stateAt → stateAt anchor (σ slot.val) →
    TermAt nodes.deref spell row.width.val ⟨index, 0#usize⟩ pat → stateAt result (pat.bind σ)

private def CacheAt (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (row : machine.Row)
    (slot anchor first : Usize) (states : Vec (Option Usize)) : Prop :=
  ∀ {index result : Usize}, first.val ≤ index.val →
    states.val[index.val - first.val]? = some (some result) → NodeState scope nodes row slot anchor index result

private theorem cached_state {scope nodes row slot anchor index result} {work : RowSortReduction}
    (prior : CacheAt scope nodes row slot anchor work.first_node work.states)
    (ran : RowSortReduction.cached work index = .ok (some result)) : NodeState scope nodes row slot anchor index result := by
  simp only [RowSortReduction.cached, lift, TableScan.read_vec, bind_ok] at ran
  cases address : index.checked_sub work.first_node with
  | none => simp [address] at ran
  | some offset =>
    obtain ⟨lower, number⟩ := checked_sub address
    have stored : work.states.val[offset.val]? = some (some result) := by
      cases found : work.states.val[offset.val]? with
      | none => simp [address, found] at ran
      | some value => simpa [address, found] using ran
    intro spell M stateAt σ pat model anchored typed
    exact prior lower (number ▸ stored) model anchored typed

private theorem node_state {scope nodes row slot anchor index node result} {work : RowSortReduction}
    (prior : CacheAt scope nodes row slot anchor work.first_node work.states)
    (stored : nodes.deref.val[index.val]? = some node)
    (ran : RowSortReduction.node_state work scope.automaton node slot anchor = .ok (some result)) :
    NodeState scope nodes row slot anchor index result := by
  intro spell M stateAt σ pat model anchored typed
  unfold RowSortReduction.node_state at ran
  cases node_pattern typed stored with
  | var rawSlot =>
    by_cases equal : rawSlot = slot
    · subst rawSlot
      have same : anchor = result := by simpa using ran
      exact same ▸ anchored
    · simp [equal] at ran
  | sym _ => exact model.atom ran
  | app lhs rhs =>
    obtain ⟨left, cachedLeft, ran⟩ := returnedBind ran
    obtain ⟨right, cachedRight, ran⟩ := returnedBind ran
    cases left with
    | none => simp at ran
    | some left =>
      cases right with
      | none => simp at ran
      | some right =>
        exact model.apply (cached_state prior cachedLeft model anchored lhs)
          (cached_state prior cachedRight model anchored rhs) ran

private theorem pushed {α : Type} {before after : Vec α} {item : α}
    (ran : before.push item = .ok after) : after.val = before.val ++ [item] := by
  unfold Vec.push at ran
  dsimp only at ran
  split at ran
  · cases Result.ok_injective ran
    simp
  · simp at ran

private theorem cache_push {scope nodes row slot anchor first states value written} {next : Usize}
    (prior : CacheAt scope nodes row slot anchor first states)
    (address : next.val = first.val + states.val.length)
    (write : states.push value = .ok written)
    (fresh : ∀ {result}, value = some result → NodeState scope nodes row slot anchor next result) :
    CacheAt scope nodes row slot anchor first written := by
  intro index result lower found
  rw [pushed write] at found
  by_cases earlier : index.val - first.val < states.val.length
  · exact prior lower (by simpa only [List.getElem?_append_left earlier] using found)
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at bound
    have sameIndex : index = next := UScalar.eq_of_val_eq (by omega)
    subst index
    have atEnd : next.val - first.val = states.val.length := by omega
    rw [atEnd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    exact fresh (Option.some.inj found)

private def ExcludedState (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (slot state : Usize) : Prop :=
  ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
    RowSpanAt nodes.deref spell guards.val row span →
    (∀ guard ∈ span.c, guard.bind σ ∈ M) → stateAt state (σ slot.val) → False

private def ExcludedBelow (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (slot limit : Usize) : Prop :=
  ∀ {state : Usize}, state.val < limit.val → ExcludedState scope nodes guards row slot state

private theorem excludes_reads {work : RowSortReduction} {auto : ground.Automaton} {nodes : Slice Node}
    {handle : Usize} (ran : RowSortReduction.excludes work auto nodes handle = .ok true) :
    ∃ argument column state, span_match.sort_requirement auto (.Generated nodes) handle = .ok (some (argument, column)) ∧
      RowSortReduction.cached work argument = .ok (some state) ∧ ground.column_member auto column state = .ok (some false) := by
  unfold RowSortReduction.excludes at ran
  obtain ⟨required, recognized, ran⟩ := returnedBind ran
  cases required with
  | none => simp at ran
  | some pair =>
    obtain ⟨argument, column⟩ := pair
    obtain ⟨actual, read, ran⟩ := returnedBind ran
    cases actual with
    | none => simp at ran
    | some state =>
      obtain ⟨accepted, bit, ran⟩ := returnedBind ran
      cases accepted with
      | none => simp at ran
      | some answer =>
        cases answer with
        | false => exact ⟨argument, column, state, recognized, read, bit⟩
        | true => simp at ran

private theorem excludes_state {scope nodes row slot state} {work : RowSortReduction}
    {guards : ScopedSpans.Guards} {index handle : Usize}
    (cache : CacheAt scope nodes row slot state work.first_node work.states)
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : RowSortReduction.excludes work scope.automaton nodes.deref handle = .ok true) :
    ExcludedState scope nodes guards row slot state := by
  intro spell M stateAt span σ model rowAt valid anchored
  obtain ⟨_, column, tested, recognized, read, rejected⟩ := excludes_reads ran
  obtain ⟨pat, belongs, typed⟩ := row_guard rowAt lower upper stored
  obtain ⟨code, arg, known, selected, termAt, rfl⟩ := requirement_read typed recognized
  have actual : stateAt tested (arg.bind σ) := cached_state cache read model anchored termAt
  exact model.reject_column known selected actual rejected (valid _ belongs)

private theorem excludes_next {scope nodes guards row slot state next}
    (before : ExcludedBelow scope nodes guards row slot state)
    (excluded : ExcludedState scope nodes guards row slot state)
    (advance : state + 1#usize = Result.ok next) : ExcludedBelow scope nodes guards row slot next := by
  have sum := UScalar.add_equiv state 1#usize
  rw [advance, Result.match.ok] at sum
  have stepSize : next.val = state.val + 1 := sum.2.1
  intro queried inside
  by_cases older : queried.val < state.val
  · exact before older
  · obtain rfl : queried = state := UScalar.eq_of_val_eq (by omega)
    exact excluded

private def HasColumn (scope : ground.Scope) : Prop :=
  ∃ code column, ground.sort_column scope.automaton code = .ok (some column)

private theorem anchored_column {scope : ground.Scope} {work : RowSortReduction}
    {nodes : Slice Node} {handle slot : Usize}
    (ran : RowSortReduction.anchor_slot work scope.automaton nodes handle = .ok (some slot)) : HasColumn scope := by
  unfold RowSortReduction.anchor_slot at ran
  obtain ⟨found, recognized, ran⟩ := returnedBind ran
  cases found with
  | none => simp at ran
  | some pair =>
    obtain ⟨argument, column⟩ := pair
    obtain ⟨_, code, _, _, _, selected⟩ := requirement_reads recognized
    exact ⟨code, column, selected⟩

private theorem exhausted {scope nodes guards row slot limit}
    (excluded : ExcludedBelow scope nodes guards row slot limit)
    (available : HasColumn scope) (complete : scope.automaton.width.val ≤ limit.val) {spell M rel}
    (automaton : TableScan.SortReductionAt scope spell M)
    (typed : ScopedSpans.RowAt spell M nodes guards row rel) : rel = ∅ := by
  obtain ⟨_, model⟩ := automaton
  obtain ⟨_, _, column⟩ := available
  obtain ⟨_, rowAt, rfl⟩ := typed
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨σ, _, _, valid⟩
  obtain ⟨state, inside, known⟩ := model.total column (σ slot.val)
  exact excluded (inside.trans_le complete) model rowAt valid known

structure Invariant (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (work : RowSortReduction) : Prop where
  aligned : work.row = row
  sound : match work.phase with
    | .Anchor => True
    | .Start slot state => HasColumn scope ∧ ExcludedBelow scope nodes guards row slot state
    | .Nodes slot state => HasColumn scope ∧ ExcludedBelow scope nodes guards row slot state ∧
        CacheAt scope nodes row slot state work.first_node work.states
    | .Guards slot state index => HasColumn scope ∧ ExcludedBelow scope nodes guards row slot state ∧
        CacheAt scope nodes row slot state work.first_node work.states ∧ row.first_guard.val ≤ index.val

theorem initial {scope nodes guards row work first last}
    (ran : RowSortReduction.new row first last = .ok (some work)) : Invariant scope nodes guards row work := by
  simp only [RowSortReduction.new, lift, bind_ok] at ran
  cases subAt : row.end_guard.checked_sub row.first_guard with
  | none => simp [subAt] at ran
  | some count =>
    simp only [subAt] at ran
    split at ran
    · simp at ran
    · split at ran
      · simp at ran
      · obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        exact ⟨rfl, trivial⟩

private def Outcome (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) : ReductionStep × RowSortReduction → Prop
  | (.Pending, after) => Invariant scope nodes guards row after
  | (.Refuted, _) => ∀ {spell M rel}, TableScan.SortReductionAt scope spell M →
        ScopedSpans.RowAt spell M nodes guards row rel → rel = ∅
  | (.Possible, _) => True

theorem step {scope nodes guards row work status after}
    (prior : Invariant scope nodes guards row work)
    (ran : RowSortReduction.step work scope nodes.deref guards.deref = .ok (status, after)) :
    match status with
    | .Pending => Invariant scope nodes guards row after
    | .Refuted => ∀ {spell M rel}, TableScan.SortReductionAt scope spell M →
        ScopedSpans.RowAt spell M nodes guards row rel → rel = ∅
    | .Possible => True := by
  suffices valid : Outcome scope nodes guards row (status, after) by
    cases status <;> exact @valid
  have possible (ran : Result.ok (ReductionStep.Possible, work) = Result.ok (status, after)) :
      Outcome scope nodes guards row (status, after) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    trivial
  have pending {changed : RowSortReduction}
      (ran : Result.ok (ReductionStep.Pending, changed) = Result.ok (status, after))
      (inv : Invariant scope nodes guards row changed) :
      Outcome scope nodes guards row (status, after) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact inv
  obtain ⟨aligned, invariant⟩ := prior
  simp only [RowSortReduction.step, lift, slice_get_list, bind_ok] at ran
  cases phaseAt : work.phase with
  | Anchor =>
    simp only [phaseAt] at ran
    split at ran
    · exact possible ran
    · cases guardAt : guards.deref.val[work.anchor.val]? with
      | none => exact possible (by simpa only [guardAt] using ran)
      | some handle =>
        simp only [guardAt] at ran
        obtain ⟨slot, opened, ran⟩ := returnedBind ran
        cases slot with
        | none =>
          obtain ⟨_, _, ran⟩ := returnedBind ran
          exact pending ran ⟨aligned, trivial⟩
        | some slot =>
          dsimp only at ran
          split at ran
          · obtain ⟨_, _, ran⟩ := returnedBind ran
            exact pending ran ⟨aligned, trivial⟩
          · obtain ⟨used, _, ran⟩ := returnedBind ran
            obtain ⟨⟨_, _⟩, selected, ran⟩ := returnedBind ran
            obtain ⟨_, _, ran⟩ := returnedBind ran
            cases used with
            | false =>
              obtain ⟨_, _, chosen⟩ := returnedBind selected
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective chosen)
              exact pending ran ⟨aligned, anchored_column opened, fun before => (Nat.not_lt_zero _ before).elim⟩
            | true =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective selected)
              exact pending ran ⟨aligned, trivial⟩
  | Start slot state =>
    simp only [phaseAt] at ran invariant
    obtain ⟨available, excluded⟩ := invariant
    split at ran
    · rename_i complete
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      intro spell M rel model typed
      exact exhausted excluded available complete model typed
    · exact pending ran ⟨aligned, available, excluded, by intro _ _ _ found; simp [Vec.new] at found⟩
  | Nodes slot state =>
    simp only [phaseAt] at ran invariant
    obtain ⟨available, excluded, cache⟩ := invariant
    cases address : work.first_node.checked_add work.states.len with
    | none => exact possible (by simpa only [address] using ran)
    | some index =>
      simp only [address] at ran
      split at ran
      · exact pending ran ⟨aligned, available, excluded, cache, by rw [aligned]⟩
      · cases loaded : nodes.deref.val[index.val]? with
        | none => exact possible (by simpa only [loaded] using ran)
        | some node =>
          simp only [loaded] at ran
          obtain ⟨value, read, ran⟩ := returnedBind ran
          obtain ⟨written, wrote, ran⟩ := returnedBind ran
          have exactIndex : index.val = work.first_node.val + work.states.val.length := checked_add address
          have extended : CacheAt scope nodes row slot state work.first_node written := by
            intro next result lower stored spell M stateAt σ pat model anchored typed
            exact cache_push cache exactIndex wrote
              (fun same => node_state cache loaded (by rw [← same]; exact read)) lower stored model anchored typed
          exact pending ran ⟨aligned, available, excluded, extended⟩
  | Guards slot state index =>
    simp only [phaseAt] at ran invariant
    obtain ⟨available, excluded, cache, lower⟩ := invariant
    split at ran
    · exact pending ran ⟨aligned, trivial⟩
    · rename_i within
      change ¬ work.row.end_guard.val ≤ index.val at within
      rw [aligned] at within
      have upper := Nat.lt_of_not_ge within
      cases loaded : guards.deref.val[index.val]? with
      | none => exact possible (by simpa only [loaded] using ran)
      | some handle =>
        simp only [loaded] at ran
        obtain ⟨bad, checked, ran⟩ := returnedBind ran
        cases bad with
        | false =>
          obtain ⟨next, advanced, ran⟩ := returnedBind ran
          have sum := UScalar.add_equiv index 1#usize
          rw [advanced, Result.match.ok] at sum
          have stepSize : next.val = index.val + 1 := sum.2.1
          exact pending ran ⟨aligned, available, excluded, cache, lower.trans (by omega)⟩
        | true =>
          obtain ⟨_, advanced, ran⟩ := returnedBind ran
          have stored : guards.val[index.val]? = some handle := by simpa only [Runtime.Term.deref_list] using loaded
          exact pending ran ⟨aligned, available, excludes_next excluded (excludes_state cache lower upper stored checked) advanced⟩

end RwLogVerified.SortReduction
