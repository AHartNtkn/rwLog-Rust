import RwLogVerified.SpanGuards
import RwLogVerified.TableScan

/-! Soundness of guarded tree automaton state propagation for a partial assignment. -/
namespace RwLogVerified.SortReduction

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node TermAt slice_get_list view_eq)
open SourceCertificate (returnedBind)
open DirectReference (RowSpanAt)
open alloc.vec (Vec)
open sort_reduction (Anchor Projection RowSortReduction)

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

theorem sort_requirement_column {automaton : ground.Automaton} {nodes : Slice Node}
    {guard argument column : Usize}
    (recognized : span_match.sort_requirement automaton (.Generated nodes) guard = .ok (some (argument, column))) :
    ∃ code, ground.sort_column automaton code = .ok (some column) := by
  obtain ⟨_, code, _, _, _, selected⟩ := requirement_reads recognized
  exact ⟨code, selected⟩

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

theorem checked_sub {hi lo index : Usize} (ran : hi.checked_sub lo = some index) :
    lo.val ≤ hi.val ∧ index.val = hi.val - lo.val := by
  have spec := Usize.checked_sub_bv_spec hi lo
  rw [ran] at spec
  exact ⟨spec.1, spec.2.1⟩

theorem checked_add {a b sum : Usize} (ran : a.checked_add b = some sum) :
    sum.val = a.val + b.val := by
  have spec := Usize.checked_add_bv_spec a b
  rw [ran] at spec
  exact spec.2.1

def FitsBelow (anchors : List Anchor) (candidates : List Usize) (depth : Nat)
    (stateAt : Usize → GTerm → Prop) (σ : Nat → GTerm) : Prop :=
  ∀ {i : Nat} {anchor : Anchor} {state : Usize}, i < depth → anchors[i]? = some anchor →
    candidates[i]? = some state → stateAt state (σ anchor.slot.val)

def NodeState (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (row : machine.Row)
    (anchors : List Anchor) (candidates : List Usize) (depth index result : Usize) : Prop :=
  ∀ {spell M stateAt σ pat}, TableScan.SortStatesAt scope spell M stateAt →
    FitsBelow anchors candidates (depth.val + 1) stateAt σ →
    TermAt nodes.deref spell row.width.val ⟨index, 0#usize⟩ pat → stateAt result (pat.bind σ)

def CacheAt (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (row : machine.Row)
    (anchors : List Anchor) (candidates : List Usize) (depth first : Usize) (states : Vec (Option Usize)) : Prop :=
  ∀ {index result : Usize}, first.val ≤ index.val →
    states.val[index.val - first.val]? = some (some result) →
    NodeState scope nodes row anchors candidates depth index result

private theorem cached_state {scope nodes row depth index result} {work : RowSortReduction}
    (prior : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states)
    (ran : RowSortReduction.cached work index = .ok (some result)) :
    NodeState scope nodes row work.anchors.val work.candidates.val depth index result := by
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

private theorem assigned_reads {work : RowSortReduction} {depth slot result : Usize}
    (ran : RowSortReduction.assigned work depth slot = .ok (some result)) :
    ∃ (rank : Usize) (anchor : Anchor), rank.val ≤ depth.val ∧ work.anchors.val[rank.val]? = some anchor ∧
      anchor.slot = slot ∧ work.candidates.val[rank.val]? = some result := by
  simp only [RowSortReduction.assigned, TableScan.read_vec, bind_ok] at ran
  cases ranksAt : work.ranks.val[slot.val]? with
  | none => simp [ranksAt] at ran
  | some found =>
    cases found with
    | none => simp [ranksAt] at ran
    | some rank =>
      by_cases outside : depth < rank
      · simp [ranksAt, outside] at ran
      · have within : rank.val ≤ depth.val := Nat.le_of_not_gt outside
        cases anchorAt : work.anchors.val[rank.val]? with
        | none => simp [ranksAt, outside, anchorAt] at ran
        | some anchor =>
          cases candidateAt : work.candidates.val[rank.val]? with
          | none => simp [ranksAt, outside, anchorAt, candidateAt] at ran
          | some state =>
            by_cases same : anchor.slot = slot
            · have equal : state = result := by simpa [ranksAt, outside, anchorAt, candidateAt, same] using ran
              subst state
              exact ⟨rank, anchor, within, anchorAt, same, candidateAt⟩
            · simp [ranksAt, outside, anchorAt, candidateAt, same] at ran

theorem node_state {scope nodes row depth index node result} {work : RowSortReduction}
    (prior : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states)
    (stored : nodes.deref.val[index.val]? = some node)
    (ran : RowSortReduction.node_state work scope.automaton node depth = .ok (some result)) :
    NodeState scope nodes row work.anchors.val work.candidates.val depth index result := by
  intro spell M stateAt σ pat model fits typed
  unfold RowSortReduction.node_state at ran
  cases node_pattern typed stored with
  | var rawSlot =>
    obtain ⟨_, anchor, within, anchored, same, stored⟩ := assigned_reads ran
    exact same ▸ fits (Nat.lt_succ_of_le within) anchored stored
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
        exact model.apply (cached_state prior cachedLeft model fits lhs)
          (cached_state prior cachedRight model fits rhs) ran

theorem pushed {α : Type} {before after : Vec α} {item : α}
    (ran : before.push item = .ok after) : after.val = before.val ++ [item] := by
  unfold Vec.push at ran
  dsimp only at ran
  split at ran
  · cases Result.ok_injective ran
    simp
  · simp at ran

theorem cache_push {scope nodes row anchors candidates depth first states value written} {next : Usize}
    (prior : CacheAt scope nodes row anchors candidates depth first states)
    (address : next.val = first.val + states.val.length)
    (write : states.push value = .ok written)
    (fresh : ∀ {result}, value = some result → NodeState scope nodes row anchors candidates depth next result) :
    CacheAt scope nodes row anchors candidates depth first written := by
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

theorem excludes_state {scope nodes row depth} {work : RowSortReduction}
    {guards : ScopedSpans.Guards} {index handle : Usize}
    (cache : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states)
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : RowSortReduction.excludes work scope.automaton nodes.deref handle = .ok true) :
    ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
      RowSpanAt nodes.deref spell guards.val row span →
      (∀ guard ∈ span.c, guard.bind σ ∈ M) →
      FitsBelow work.anchors.val work.candidates.val (depth.val + 1) stateAt σ → False := by
  intro spell M stateAt span σ model rowAt valid fits
  obtain ⟨_, column, tested, recognized, read, rejected⟩ := excludes_reads ran
  obtain ⟨pat, belongs, typed⟩ := row_guard rowAt lower upper stored
  obtain ⟨code, arg, known, selected, termAt, rfl⟩ := requirement_read typed recognized
  have actual : stateAt tested (arg.bind σ) := cached_state cache read model fits termAt
  exact model.reject_column known selected actual rejected (valid _ belongs)

private theorem excludes_disequality_reads {scope : ground.Scope} {work : RowSortReduction} {nodes : Slice Node}
    {handle : Usize} (ran : work.excludes_disequality scope nodes handle = .ok true) :
    ∃ left right state, family_spans.residual_disequality scope.input nodes handle = .ok (some (left, right)) ∧
      work.cached left = .ok (some state) ∧ work.cached right = .ok (some state) ∧
      ground.singleton_state scope.automaton state = .ok true := by
  unfold RowSortReduction.excludes_disequality at ran
  obtain ⟨recognized, readGuard, ran⟩ := returnedBind ran
  cases recognized with
  | none => simp at ran
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain ⟨lhs, readLeft, ran⟩ := returnedBind ran
    obtain ⟨rhs, readRight, ran⟩ := returnedBind ran
    cases lhs with
    | none => simp at ran
    | some lhs =>
      cases rhs with
      | none => simp at ran
      | some rhs =>
        by_cases matching : lhs = rhs
        · subst rhs
          exact ⟨left, right, lhs, readGuard, readLeft, readRight, by simpa using ran⟩
        · simp [matching] at ran

theorem excludes_disequality_state {scope nodes row depth} {work : RowSortReduction}
    {guards : ScopedSpans.Guards} {index handle : Usize}
    (cache : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states)
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : work.excludes_disequality scope nodes.deref handle = .ok true) :
    ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
      TableScan.DisequalityAt scope spell M → RowSpanAt nodes.deref spell guards.val row span →
      (∀ guard ∈ span.c, guard.bind σ ∈ M) →
      FitsBelow work.anchors.val work.candidates.val (depth.val + 1) stateAt σ → False := by
  intro spell M stateAt span σ model disequality rowAt valid fits
  obtain ⟨_, _, _, recognized, leftAt, rightAt, singleton⟩ := excludes_disequality_reads ran
  refine SpanGuards.residual_rejects rowAt disequality lower upper stored recognized valid ?_
  intro p q left right
  exact model.singleton singleton (cached_state cache leftAt model fits left) (cached_state cache rightAt model fits right)

private theorem projection_read {work : RowSortReduction} {automaton : ground.Automaton}
    {nodes : Slice Node} {handle column : Usize} {projection : Projection}
    (ran : RowSortReduction.project work automaton nodes handle = .ok (some (projection, column))) :
    ∃ (argument left right : Usize),
      span_match.sort_requirement automaton (.Generated nodes) handle = .ok (some (argument, column)) ∧
      nodes.val[argument.val]? = some (.App left right) ∧
      match projection with
      | .Argument state => RowSortReduction.cached work left = .ok (some state)
      | .Function state => RowSortReduction.cached work right = .ok (some state) := by
  unfold RowSortReduction.project at ran
  obtain ⟨required, recognized, ran⟩ := returnedBind ran
  cases required with
  | none => simp at ran
  | some pair =>
    obtain ⟨argument, tested⟩ := pair
    simp only [slice_get_list, bind_ok] at ran
    cases read : nodes.val[argument.val]? with
    | none => simp [read] at ran
    | some node =>
      cases node with
      | Var _ | Sym _ => simp [read] at ran
      | App left right =>
        simp [read] at ran
        obtain ⟨leftState, cachedLeft, ran⟩ := returnedBind ran
        obtain ⟨rightState, cachedRight, ran⟩ := returnedBind ran
        cases leftState with
        | none =>
          cases rightState with
          | none => simp at ran
          | some state =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective ran))
            exact ⟨argument, left, right, recognized, read, cachedRight⟩
        | some state =>
          cases rightState with
          | none =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective ran))
            exact ⟨argument, left, right, recognized, read, cachedLeft⟩
          | some _ => simp at ran

private theorem projection_rejected {automaton : ground.Automaton} {column candidate : Usize}
    {projection : Projection} (ran : Projection.rejects projection automaton column candidate = .ok true) :
    ∃ output,
      (match projection with
      | .Argument function => ground.application_state automaton function candidate
      | .Function argument => ground.application_state automaton candidate argument) = .ok (some output) ∧
      ground.column_member automaton column output = .ok (some false) := by
  unfold Projection.rejects at ran
  obtain ⟨output, transitioned, ran⟩ := returnedBind ran
  cases output with
  | none => simp at ran
  | some output =>
    obtain ⟨answer, tested, ran⟩ := returnedBind ran
    cases answer with
    | none => simp at ran
    | some answer =>
      cases answer with
      | false => exact ⟨output, transitioned, tested⟩
      | true => simp at ran

theorem projected_guard_false {scope nodes row depth} {work : RowSortReduction}
    {guards : ScopedSpans.Guards} {index handle column : Usize} {projection : Projection}
    (cache : CacheAt scope nodes row work.anchors.val work.candidates.val depth work.first_node work.states)
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : RowSortReduction.project work scope.automaton nodes.deref handle = .ok (some (projection, column)))
    (excluded : ∀ {candidate : Usize}, candidate.val < scope.automaton.width.val →
      Projection.rejects projection scope.automaton column candidate = .ok true) :
    ∀ {spell M stateAt span σ}, TableScan.SortStatesAt scope spell M stateAt →
      RowSpanAt nodes.deref spell guards.val row span →
      (∀ guard ∈ span.c, guard.bind σ ∈ M) →
      FitsBelow work.anchors.val work.candidates.val (depth.val + 1) stateAt σ → False := by
  intro spell M stateAt span σ model rowAt valid fits
  obtain ⟨_, _, _, recognized, read, cached⟩ := projection_read ran
  obtain ⟨pat, belongs, typed⟩ := row_guard rowAt lower upper stored
  obtain ⟨code, _, known, selected, termAt, rfl⟩ := requirement_read typed recognized
  cases node_pattern termAt read with
  | @app _ _ leftPat rightPat lhs rhs =>
    cases projection with
    | Argument _ =>
      obtain ⟨candidate, inside, argumentAt⟩ := model.total selected (rightPat.bind σ)
      obtain ⟨_, transitioned, rejected⟩ := projection_rejected (excluded inside)
      have functionAt := cached_state cache cached model fits lhs
      exact model.reject_column known selected (model.apply functionAt argumentAt transitioned) rejected (valid _ belongs)
    | Function _ =>
      obtain ⟨candidate, inside, functionAt⟩ := model.total selected (leftPat.bind σ)
      obtain ⟨_, transitioned, rejected⟩ := projection_rejected (excluded inside)
      have argumentAt := cached_state cache cached model fits rhs
      exact model.reject_column known selected (model.apply functionAt argumentAt transitioned) rejected (valid _ belongs)

structure AnchorAt (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (anchor : Anchor) : Prop where
  column : ∃ code, ground.sort_column scope.automaton code = .ok (some anchor.column)
  reject : anchor.direct = true → ∀ {spell M stateAt span σ actual}, TableScan.SortStatesAt scope spell M stateAt →
    RowSpanAt nodes.deref spell guards.val row span → (∀ guard ∈ span.c, guard.bind σ ∈ M) →
    stateAt actual (σ anchor.slot.val) → ground.column_member scope.automaton anchor.column actual = .ok (some false) → False

def AnchorsAt (scope : ground.Scope) (nodes : ScopedSpans.Nodes) (guards : ScopedSpans.Guards)
    (row : machine.Row) (anchors : List Anchor) : Prop :=
  ∀ {i : Nat} {anchor : Anchor}, anchors[i]? = some anchor → AnchorAt scope nodes guards row anchor

private theorem anchor_reads {work : RowSortReduction} {auto : ground.Automaton} {nodes : Slice Node}
    {handle : Usize} {anchor : Anchor}
    (ran : RowSortReduction.anchor_slot work auto nodes handle = .ok (some anchor)) :
    ∃ argument, span_match.sort_requirement auto (.Generated nodes) handle = .ok (some (argument, anchor.column)) ∧
      nodes.val[argument.val]? = some (.Var anchor.slot) := by
  unfold RowSortReduction.anchor_slot at ran
  obtain ⟨found, required, ran⟩ := returnedBind ran
  cases found with
  | none => simp at ran
  | some pair =>
    obtain ⟨argument, column⟩ := pair
    simp only [slice_get_list, bind_ok] at ran
    cases read : nodes.val[argument.val]? with
    | none => simp [read] at ran
    | some node =>
      cases node with
      | Var slot =>
        by_cases within : slot.val < work.row.width.val
        · have equal : (⟨slot, column, true⟩ : Anchor) = anchor := by simpa [read, within] using ran
          subst anchor
          exact ⟨argument, required, read⟩
        · simp [read, within] at ran
      | Sym _ | App _ _ => simp [read] at ran

theorem anchor_at {scope nodes row} {guards : ScopedSpans.Guards} {work : RowSortReduction}
    {index handle : Usize} {anchor : Anchor}
    (lower : row.first_guard.val ≤ index.val) (upper : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : RowSortReduction.anchor_slot work scope.automaton nodes.deref handle = .ok (some anchor)) :
    AnchorAt scope nodes guards row anchor := by
  obtain ⟨_, required, read⟩ := anchor_reads ran
  refine ⟨sort_requirement_column required, ?_⟩
  intro _ spell M stateAt span σ actual model rowAt valid anchored bit
  obtain ⟨pat, belongs, typed⟩ := row_guard rowAt lower upper stored
  obtain ⟨code, arg, known, selected, termAt, rfl⟩ := requirement_read typed required
  cases node_pattern termAt read with
  | var _ => exact model.reject_column known selected anchored bit (valid _ belongs)

theorem derived_anchor_at {scope nodes guards row} {anchor : Anchor}
    (checkedColumn : ∃ code, ground.sort_column scope.automaton code = .ok (some anchor.column))
    (indirect : anchor.direct = false) : AnchorAt scope nodes guards row anchor := by
  refine ⟨checkedColumn, ?_⟩
  intro direct
  simp [indirect] at direct

theorem anchor_rejects {automaton : ground.Automaton} {anchor : Anchor} {state : Usize}
    (ran : Anchor.rejects anchor automaton state = .ok true) :
    anchor.direct = true ∧ ground.column_member automaton anchor.column state = .ok (some false) := by
  unfold Anchor.rejects at ran
  cases directAt : anchor.direct with
  | false => simp [directAt] at ran
  | true =>
    simp only [directAt, ite_true] at ran
    obtain ⟨read, tested, ran⟩ := returnedBind ran
    cases read with
    | none => simp at ran
    | some answer =>
      cases answer with
      | false => exact ⟨rfl, tested⟩
      | true => simp at ran

theorem anchors_push {scope nodes guards row anchor} {before after : Vec Anchor}
    (prior : AnchorsAt scope nodes guards row before.val)
    (write : before.push anchor = .ok after)
    (checked : AnchorAt scope nodes guards row anchor) : AnchorsAt scope nodes guards row after.val := by
  intro i item stored
  have member := List.mem_of_getElem? stored
  rw [pushed write] at member
  rcases List.mem_append.mp member with old | added
  · obtain ⟨_, found⟩ := List.mem_iff_getElem?.mp old
    exact prior found
  · cases List.mem_singleton.mp added
    exact checked

theorem register_preserves {scope nodes guards row} {before after : RowSortReduction} {anchor : Anchor} {done : Bool}
    (prior : AnchorsAt scope nodes guards row before.anchors.val)
    (checked : AnchorAt scope nodes guards row anchor)
    (ran : RowSortReduction.register before anchor = .ok (done, after)) :
    AnchorsAt scope nodes guards row after.anchors.val ∧ ∃ ranks anchors, after = { before with ranks, anchors } := by
  unfold RowSortReduction.register at ran
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := returnedBind ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact ⟨prior, _, _, rfl⟩
  · obtain ⟨rank, _, ran⟩ := returnedBind ran
    cases rank with
    | none =>
      dsimp only [core.option.Option.is_none, Option.isNone] at ran
      obtain ⟨⟨_, writeRank⟩, _, ran⟩ := returnedBind ran
      obtain ⟨_, pushed, ran⟩ := returnedBind ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      exact ⟨anchors_push prior pushed checked, writeRank (some before.anchors.len), _, rfl⟩
    | some rank =>
      dsimp only [core.option.Option.is_none, Option.isNone] at ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      exact ⟨prior, _, _, rfl⟩

end RwLogVerified.SortReduction
