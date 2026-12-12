import RwLogVerified.Runtime.Term.Control
import RwLogVerified.Runtime.Term.GuardHead

/-! The live primitive scan collects local variable handles in the immutable
DAG. Cached visits keep the same scope coverage across pauses. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_term RwLog

namespace RwLogVerified.Runtime.Term.Locals

abbrev Slot := Usize × Usize

structure StoreAt {S : Type} (native : locals.LocalCollector S)
    (visited : S → Set Usize) (slots : S → Set Slot) : Prop where
  pop : ∀ before, native.pop before ⦃ (result, after) => Taken before.val result after.val ⦄
  visit : ∀ state id, native.visit state id ⦃ (result, after) =>
    ∀ fresh, result = some fresh →
      (fresh = true ↔ id ∉ visited state) ∧ visited after = insert id (visited state) ∧ slots after = slots state ⦄
  record : ∀ state slot id, native.«variable» state slot id ⦃ (result, after) =>
    result = true → visited after = visited state ∧ slots after = insert (slot, id) (slots state) ⦄
  reserve : ∀ before, native.reserve_children before ⦃ (result, after) =>
    after.val = before.val ∧ (result = true → before.val.length + 2 ≤ Usize.max) ⦄

def Collects (id : Usize) : Node → Set Slot
  | .Var slot => {(slot, id)}
  | .Sym _ | .App _ _ => ∅

def Children : Node → List Usize
  | .App left right => [right, left]
  | .Sym _ | .Var _ => []

def StepAt {S : Type} (nodes : Slice Node) (visited : S → Set Usize) (slots : S → Set Slot)
    (before : List Usize) (state : S) (out : locals.LocalScan × Vec Usize × S) : Prop :=
  match out.1 with
  | .Done => before = [] ∧ out.2.1.val = [] ∧ out.2.2 = state
  | .Invalid | .Capacity => True
  | .Pending => ∃ id tail, before = tail ++ [id] ∧ visited out.2.2 = insert id (visited state) ∧
    ((id ∈ visited state ∧ slots out.2.2 = slots state ∧ out.2.1.val = tail) ∨
      ∃ node, id ∉ visited state ∧ nodes.val[id.val]? = some node ∧ slots out.2.2 = slots state ∪ Collects id node ∧
        out.2.1.val = tail ++ Children node)

theorem step_spec {S : Type} (native : locals.LocalCollector S)
    (nodes : Slice Node) (frontier : Vec Usize) (state : S)
    (visited : S → Set Usize) (slots : S → Set Slot) (laws : StoreAt native visited slots) :
    locals.step native nodes frontier state ⦃ out => StepAt nodes visited slots frontier.val state out ⦄ := by
  unfold locals.step
  step with laws.pop frontier as ⟨next, tail, popped⟩
  cases next with
  | none => exact (WP.spec_ok _).mpr ⟨popped.1, popped.2, rfl⟩
  | some id =>
    step with laws.visit state id as ⟨visit, updated, observation⟩
    cases visit with
    | none => exact (WP.spec_ok _).mpr trivial
    | some fresh =>
      obtain ⟨freshExactly, known, records⟩ := observation fresh rfl
      cases fresh with
      | false =>
        have old : id ∈ visited state := by
          by_contra absent
          exact Bool.noConfusion (freshExactly.mpr absent)
        exact (WP.spec_ok _).mpr ⟨id, tail.val, popped, known, .inl ⟨old, records, rfl⟩⟩
      | true =>
        simp only [ite_true, slice_get_list, Std.bind_ok]
        cases atNode : nodes.val[id.val]? with
        | none => exact (WP.spec_ok _).mpr trivial
        | some node =>
          cases node with
          | Var slot =>
            step with laws.«record» updated slot id as ⟨added, after, write⟩
            split
            · rename_i yes
              have updatedVisit := (write yes).1.trans known
              have recorded : slots after = slots state ∪ Collects id (.Var slot) := by
                rw [(write yes).2, records]
                ext item
                simp [Collects, or_comm]
              exact (WP.spec_ok _).mpr ⟨id, tail.val, popped, updatedVisit,
                .inr ⟨.Var slot, freshExactly.mp rfl, atNode, recorded, by simp [Children]⟩⟩
            · exact (WP.spec_ok _).mpr trivial
          | Sym symbol =>
            exact (WP.spec_ok _).mpr ⟨id, tail.val, popped, known,
              .inr ⟨.Sym symbol, freshExactly.mp rfl, atNode, by simp [records, Collects], by simp [Children]⟩⟩
          | App left right =>
            dsimp only
            split
            · split
              · step with laws.reserve tail as ⟨reserved, buffer, unchanged, room⟩
                split
                · rename_i success
                  have capacity := room success
                  have firstRoom : buffer.val.length < Usize.max := by rw [unchanged]; omega
                  step with Vec.push_spec buffer right firstRoom as ⟨first, appendedRight⟩
                  have secondRoom : first.val.length < Usize.max := by
                    simp [appendedRight, unchanged]
                    omega
                  step with Vec.push_spec first left secondRoom as ⟨after, appendedLeft⟩
                  exact ⟨id, tail.val, popped, known, .inr ⟨.App left right, freshExactly.mp rfl, atNode,
                    by simp [records, Collects], by simp [Children, appendedLeft, appendedRight, unchanged, List.append_assoc]⟩⟩
                · exact (WP.spec_ok _).mpr trivial
              · exact (WP.spec_ok _).mpr trivial
            · exact (WP.spec_ok _).mpr trivial

private noncomputable def unvisited (available : Finset Usize) (visited : Set Usize) : Finset Usize := by
  classical
  exact available.filter fun id => id ∉ visited

noncomputable def remainingWork (available : Finset Usize) (visited : Set Usize)
    (frontier : List Usize) : Nat :=
  3 * (unvisited available visited).card + frontier.length

/-- A fresh descriptor can add at most two visits. Previously seen
descriptors pop without adding work. -/
theorem pending_work_decreases {S : Type} {nodes : Slice Node}
    {visited : S → Set Usize} {slots : S → Set Slot} {state updated : S}
    {frontier : List Usize} {after : Vec Usize}
    (available : Finset Usize) (captured : ∀ id ∈ frontier, id ∈ available)
    (step : StepAt nodes visited slots frontier state (.Pending, after, updated)) :
    remainingWork available (visited updated) after.val < remainingWork available (visited state) frontier := by
  classical
  obtain ⟨id, tail, popped, known, receipt⟩ := step
  have inScope : id ∈ available := captured id (by simp [popped])
  change visited updated = insert id (visited state) at known
  rw [known, popped]
  rcases receipt with ⟨seen, _, next⟩ | ⟨node, fresh, _, _, next⟩
  · change after.val = tail at next
    simp [remainingWork, Set.insert_eq_of_mem seen, next]
  · change after.val = tail ++ Children node at next
    let unseen := unvisited available (visited state)
    have removes : unvisited available (insert id (visited state)) = unseen.erase id := by
      ext key
      simp [unvisited, unseen, and_left_comm]
    have unseenId : id ∈ unseen := by simp [unvisited, unseen, inScope, fresh]
    have lost : (unseen.erase id).card + 1 = unseen.card :=
      Finset.card_erase_add_one unseenId
    have children : (Children node).length ≤ 2 := by cases node <;> simp [Children]
    unfold remainingWork
    rw [removes, next]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change 3 * (unseen.erase id).card + (tail.length + (Children node).length) <
      3 * unseen.card + (tail.length + 1)
    omega

/-- The scan reads the descriptor of a captured handle even when
another job has appended nodes to the arena. -/
theorem StepAt.on_captured_prefix {S : Type} {original current : Slice Node}
    {visited : S → Set Usize} {slots : S → Set Slot} {frontier : List Usize}
    {state : S} {out : locals.LocalScan × Vec Usize × S}
    (step : StepAt current visited slots frontier state out)
    (stable : ∀ (address : Nat) node, original.val[address]? = some node → current.val[address]? = some node)
    (captured : ∀ id ∈ frontier, ∃ node, original.val[id.val]? = some node) :
    StepAt original visited slots frontier state out := by
  obtain ⟨result, after, updated⟩ := out
  cases result with
  | Done | Invalid | Capacity => exact step
  | Pending =>
    obtain ⟨id, tail, popped, known, seen | ⟨node, fresh, currentAt, recorded, next⟩⟩ := step
    · exact ⟨id, tail, popped, known, .inl seen⟩
    · obtain ⟨prior, stored⟩ := captured id (by simp [popped])
      have same := Option.some.inj ((stable id.val prior stored).symm.trans currentAt)
      exact ⟨id, tail, popped, known, .inr ⟨node, fresh, same ▸ stored, recorded, next⟩⟩

inductive Reaches (nodes : Slice Node) (roots : List Usize) : Usize → Prop where
  | root {id : Usize} : id ∈ roots → Reaches nodes roots id
  | child {id next : Usize} {node : Node} : Reaches nodes roots id →
      nodes.val[id.val]? = some node → next ∈ Children node → Reaches nodes roots next

def Pending (visited : Set Usize) (frontier : List Usize) (id : Usize) : Prop :=
  id ∈ visited ∨ id ∈ frontier

structure ScanAt (nodes : Slice Node) (roots frontier : List Usize) (visited : Set Usize) (slots : Set Slot) : Prop where
  starts : ∀ id ∈ roots, Pending visited frontier id
  frontierSound : ∀ id ∈ frontier, Reaches nodes roots id
  visitedSound : ∀ id ∈ visited, Reaches nodes roots id
  follows : ∀ id ∈ visited, ∀ node, nodes.val[id.val]? = some node →
    ∀ child ∈ Children node, Pending visited frontier child
  recorded : ∀ slot id, (slot, id) ∈ slots ↔ id ∈ visited ∧ nodes.val[id.val]? = some (.Var slot)

theorem first (nodes : Slice Node) (roots : List Usize) : ScanAt nodes roots roots ∅ ∅ := by
  refine ⟨fun id present => .inr present, fun id present => .root present, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

private theorem pending_retained {visited : Set Usize} {frontier tail after : List Usize} {id : Usize}
    (picked : frontier = tail ++ [id]) (stable : ∀ next ∈ tail, next ∈ after) {next : Usize}
    (prior : Pending visited frontier next) : Pending (insert id visited) after next := by
  rcases prior with seen | queued
  · exact Or.inl (Or.inr seen)
  · rw [picked, List.mem_append, List.mem_singleton] at queued
    exact queued.elim (fun keep => .inr (stable _ keep)) (fun same => .inl (.inl same))

private theorem variables_after {nodes : Slice Node} {roots frontier : List Usize}
    {visited : Set Usize} {slots : Set Slot} {id : Usize} {node : Node}
    (model : ScanAt nodes roots frontier visited slots) (loaded : nodes.val[id.val]? = some node)
    (slot term : Usize) :
    (slot, term) ∈ slots ∪ Collects id node ↔
      term ∈ insert id visited ∧ nodes.val[term.val]? = some (.Var slot) := by
  by_cases selected : term = id
  · subst term
    rw [Set.mem_union, model.recorded, loaded]
    cases node <;> simp [Collects, eq_comm]
  · have notNew : (slot, term) ∉ Collects id node := by
      cases node <;> simp [Collects, selected]
    simpa [Set.mem_union, notNew, selected] using model.recorded slot term

private theorem ScanAt.advance {S : Type} {nodes : Slice Node} {roots : List Usize}
    {frontier : Vec Usize} {state : S} {visited : S → Set Usize} {slots : S → Set Slot}
    {after : Vec Usize} {updated : S}
    (prior : ScanAt nodes roots frontier.val (visited state) (slots state))
    (step : StepAt nodes visited slots frontier.val state (.Pending, after, updated)) :
    ScanAt nodes roots after.val (visited updated) (slots updated) := by
  obtain ⟨id, tail, picked, known, receipt⟩ := step
  have reached : Reaches nodes roots id := prior.frontierSound id (by rw [picked]; simp)
  have liftTail : ∀ term ∈ tail, Reaches nodes roots term := by
    intro term present
    exact prior.frontierSound term (by rw [picked]; exact List.mem_append_left _ present)
  rw [known]
  rcases receipt with ⟨previous, sameSlots, stored⟩ | ⟨node, _, read, recorded, stored⟩
  · rw [Set.insert_eq_of_mem previous, sameSlots, stored]
    have keeps : ∀ term, Pending (visited state) frontier.val term → Pending (visited state) tail term := by
      intro term membership
      simpa [Set.insert_eq_of_mem previous] using pending_retained picked (fun _ h => h) membership
    exact ⟨fun term present => keeps term (prior.starts term present), liftTail, prior.visitedSound,
      fun term seen node found child needed => keeps child (prior.follows term seen node found child needed),
      prior.recorded⟩
  · rw [stored, recorded]
    have keeps : ∀ term, Pending (visited state) frontier.val term →
        Pending (insert id (visited state)) (tail ++ Children node) term :=
      fun _ => pending_retained picked (fun _ h => List.mem_append_left _ h)
    refine ⟨fun term present => keeps term (prior.starts term present), ?_, ?_, ?_, variables_after prior read⟩
    · intro term present
      rcases List.mem_append.mp present with earlier | child
      · exact liftTail term earlier
      · exact .child reached read child
    · intro term present
      rcases present with rfl | previous
      · exact reached
      · exact prior.visitedSound term previous
    · intro term present raw loaded child needed
      rcases present with rfl | previous
      · obtain rfl := Option.some.inj (read.symm.trans loaded)
        exact .inr (List.mem_append_right _ needed)
      · exact keeps child (prior.follows term previous raw loaded child needed)

private theorem all_reached {nodes : Slice Node} {roots : List Usize}
    {visited : Set Usize} {slots : Set Slot}
    (model : ScanAt nodes roots [] visited slots) {term : Usize} (reached : Reaches nodes roots term) :
    term ∈ visited := by
  induction reached with
  | root present => simpa [Pending] using model.starts _ present
  | child _ read edge known => simpa [Pending] using model.follows _ known _ read _ edge

/-- The live scan stores every reachable variable handle once. Its empty
frontier justifies the exact variable columns later drained by the heap. -/
theorem step_covers_slots {S : Type} (native : locals.LocalCollector S)
    (nodes current : Slice Node) (roots : List Usize) (frontier : Vec Usize) (state : S)
    (visited : S → Set Usize) (slots : S → Set Slot) (laws : StoreAt native visited slots)
    (stable : ∀ (address : Nat) node, nodes.val[address]? = some node → current.val[address]? = some node)
    (available : Finset Usize) (captured : ∀ id, Reaches nodes roots id →
      id ∈ available ∧ ∃ node, nodes.val[id.val]? = some node)
    (running : ScanAt nodes roots frontier.val (visited state) (slots state)) :
    locals.step native current frontier state ⦃ out =>
      match out.1 with
      | .Pending => ScanAt nodes roots out.2.1.val (visited out.2.2) (slots out.2.2) ∧
          remainingWork available (visited out.2.2) out.2.1.val < remainingWork available (visited state) frontier.val
      | .Done => ∀ slot term, (slot, term) ∈ slots out.2.2 ↔
          Reaches nodes roots term ∧ nodes.val[term.val]? = some (.Var slot)
      | .Invalid | .Capacity => True ⦄ := by
  refine WP.spec_mono (step_spec native current frontier state visited slots laws) ?_
  rintro ⟨result, after, updated⟩ effect
  have decoded := effect.on_captured_prefix stable (fun id seen => (captured id (running.frontierSound id seen)).2)
  cases result with
  | Invalid | Capacity => trivial
  | Pending => exact ⟨running.advance decoded,
      pending_work_decreases available (fun id seen => (captured id (running.frontierSound id seen)).1) decoded⟩
  | Done =>
    obtain ⟨empty, _, same⟩ := decoded
    have equal : updated = state := same
    subst updated
    have settled : ScanAt nodes roots [] (visited state) (slots state) := empty ▸ running
    intro slot term
    rw [settled.recorded]
    exact and_congr ⟨settled.visitedSound term, all_reached settled⟩ Iff.rfl

open GuardHead (TermIdAt describe)

private theorem Reaches.decoded {nodes : Slice Node} {roots : List (Usize × Pat)}
    {symbol : Nat → Sym} {width : Nat} {id : Usize}
    (inputs : ∀ root ∈ roots, TermIdAt nodes symbol width root.1 root.2)
    (reached : Reaches nodes (roots.map Prod.fst) id) :
    ∃ pattern, TermIdAt nodes symbol width id pattern ∧
      ∀ slot ∈ pattern.vars, ∃ root ∈ roots, slot ∈ root.2.vars := by
  induction reached with
  | root inRoots =>
    obtain ⟨root, input, rfl⟩ := List.mem_map.mp inRoots
    exact ⟨root.2, inputs root input, fun slot present => ⟨root, input, present⟩⟩
  | @child parent next node _ read edge ih =>
    obtain ⟨pattern, represents, included⟩ := ih
    obtain ⟨raw, actual, children⟩ := describe represents
    rw [read] at actual
    have exactNode : node = raw := Option.some.inj actual
    subst raw
    cases node with
    | Var _ | Sym _ => simp [Children] at edge
    | App l r =>
      obtain ⟨lhs, rhs, rfl, leftAt, rightAt, _, _⟩ := children
      simp only [Children, List.mem_cons, List.not_mem_nil, or_false] at edge
      rcases edge with rfl | rfl
      · exact ⟨rhs, rightAt, fun slot present => included slot (List.mem_append_right _ present)⟩
      · exact ⟨lhs, leftAt, fun slot present => included slot (List.mem_append_left _ present)⟩

private theorem stored_variable {nodes : Slice Node} {roots : List Usize} {symbol : Nat → Sym}
    {width index : Nat} {id : Usize} {pattern : Pat}
    (decoded : TermIdAt nodes symbol width id pattern) (reached : Reaches nodes roots id)
    (needed : index ∈ pattern.vars) :
    ∃ slot handle, index = slot.val ∧
      Reaches nodes roots handle ∧ nodes.val[handle.val]? = some (.Var slot) := by
  induction pattern generalizing id with
  | var _ =>
    cases decoded with
    | @var v mapped root =>
      obtain ⟨raw, read, offset, _⟩ := root
      have pos : mapped.val = raw.val := by simpa using offset
      exact ⟨raw, id, (List.mem_singleton.mp needed).trans pos, reached, read⟩
  | sym symbol => simp [Term.vars] at needed
  | app a b ihLeft ihRight =>
    cases decoded with
    | @app v l r lhs rhs root leftAt rightAt =>
      obtain ⟨read, leftOffset, rightOffset, _, _⟩ := root
      rcases List.mem_append.mp needed with leftVar | rightVar
      · have decodedLeft : TermIdAt nodes symbol width l.term a :=
          (view_eq (left := l) (right := ⟨l.term, 0#usize⟩) rfl leftOffset) ▸ leftAt
        exact ihLeft decodedLeft (.child reached read (by simp [Children])) leftVar
      · have decodedRight : TermIdAt nodes symbol width r.term b :=
          (view_eq (left := r) (right := ⟨r.term, 0#usize⟩) rfl rightOffset) ▸ rightAt
        exact ihRight decodedRight (.child reached read (by simp [Children])) rightVar

/-- The scan's exact handle set is precisely the original patterns'
variable set. Repeated occurrences use the same arena handle. -/
theorem captured_variables {nodes : Slice Node} {roots : List (Usize × Pat)} {symbol : Nat → Sym}
    {width : Nat} {slots : Set Slot} (inputs : ∀ root ∈ roots, TermIdAt nodes symbol width root.1 root.2)
    (recorded : ∀ slot id, (slot, id) ∈ slots ↔ Reaches nodes (roots.map Prod.fst) id ∧
      nodes.val[id.val]? = some (.Var slot)) (index : Nat) :
    (∃ slot id, (slot, id) ∈ slots ∧ slot.val = index) ↔ ∃ root ∈ roots, index ∈ root.2.vars := by
  constructor
  · rintro ⟨slot, id, found, rfl⟩
    obtain ⟨reached, stored⟩ := (recorded slot id).mp found
    obtain ⟨pattern, decoded, inRoot⟩ := reached.decoded inputs
    exact inRoot slot.val (by
      cases decoded with
      | @var v mapped evidence =>
        obtain ⟨raw, read, offset, _⟩ := evidence
        have same : raw = slot := view.Node.Var.inj (Option.some.inj (read.symm.trans stored))
        have position : mapped.val = slot.val := by simpa [same] using offset
        simp [Term.vars, position]
      | sym evidence => simp [HeadAt, stored] at evidence
      | app evidence _ _ => simp [HeadAt, stored] at evidence)
  · rintro ⟨root, present, needed⟩
    have reached : Reaches nodes (roots.map Prod.fst) root.1 := .root (List.mem_map.mpr ⟨root, present, rfl⟩)
    obtain ⟨slot, id, indexAt, known, loaded⟩ := stored_variable (inputs root present) reached needed
    exact ⟨slot, id, (recorded slot id).mpr ⟨known, loaded⟩, indexAt.symm⟩

end RwLogVerified.Runtime.Term.Locals
