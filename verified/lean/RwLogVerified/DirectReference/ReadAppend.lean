import RwLogVerified.DirectReference.ReadAlpha

/-! The live reifier appends an exact descriptor while retaining
the interpretation of all earlier arena handles. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View TermAt)

def Topological (nodes : Slice Node) : Prop :=
  ∀ (id : Nat) (f x : Usize), nodes.val[id]? = some (.App f x) → f.val < id ∧ x.val < id

def NodeAt (spell : Nat → Sym) (nodes : Slice Node) (names : List Usize) : Node → Pat → Prop
  | .Var index, p => ∃ raw, names[index.val]? = some raw ∧ p = .var raw.val
  | .Sym code, p => p = .sym (spell code.val)
  | .App f x, p => ∃ a b, OutputAt spell nodes names f a ∧ OutputAt spell nodes names x b ∧ p = .app a b

theorem output_inside {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize} {id : Usize} {p : Pat}
    (output : OutputAt spell nodes names id p) : id.val < nodes.val.length := by
  obtain ⟨dense, stored, _⟩ := output
  cases stored with
  | var root =>
    obtain ⟨_, read, _⟩ := root
    exact (List.getElem?_eq_some_iff.mp read).1
  | sym root => exact (List.getElem?_eq_some_iff.mp root).1
  | app root _ _ => exact (List.getElem?_eq_some_iff.mp root.1).1

theorem node_kept {spell : Nat → Sym} {before after : Slice Node} {names oldNames : List Usize} {node : Node} {p : Pat}
    (meaning : NodeAt spell before oldNames node p) (retains : Keeps before after)
    (same : NamesKept oldNames names) : NodeAt spell after names node p := by
  cases node with
  | Var index =>
    obtain ⟨raw, read, exactVar⟩ := meaning
    exact ⟨raw, same _ _ read, exactVar⟩
  | Sym _ => exact meaning
  | App _ _ =>
    obtain ⟨a, b, left, right, exactApp⟩ := meaning
    exact ⟨a, b, output_kept left retains same, output_kept right retains same, exactApp⟩

theorem node_children_older {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize} {f x : Usize} {p : Pat}
    (meaning : NodeAt spell nodes names (.App f x) p) : f.val < nodes.val.length ∧ x.val < nodes.val.length := by
  obtain ⟨_, _, left, right, _⟩ := meaning
  exact ⟨output_inside left, output_inside right⟩

theorem topological_append {spell : Nat → Sym} {before after : Slice Node} {names : List Usize} {node : Node} {p : Pat}
    (topo : Topological before) (append : after.val = before.val ++ [node])
    (meaning : NodeAt spell before names node p) : Topological after := by
  intro id f x stored
  rw [append] at stored
  by_cases older : id < before.val.length
  · rw [List.getElem?_append_left older] at stored
    exact topo _ _ _ stored
  · rw [List.getElem?_append_right (Nat.le_of_not_lt older)] at stored
    have here : id = before.val.length := by
      have enough := (List.getElem?_eq_some_iff.mp stored).1
      simp at enough
      omega
    subst id
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at stored
    exact node_children_older (stored ▸ meaning)

theorem output_checked_node {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize} {id : Usize} {node : Node} {p : Pat}
    (topo : Topological nodes) (stored : nodes.val[id.val]? = some node) (meaning : NodeAt spell nodes names node p) :
    OutputAt spell nodes names id p := by
  cases node with
  | Var index =>
    obtain ⟨raw, read, rfl⟩ := meaning
    exact ⟨.var index.val, .var ⟨index, stored, by simp, (List.getElem?_eq_some_iff.mp read).1⟩,
      by simp [alpha, read]⟩
  | Sym code =>
    subst p
    exact ⟨.sym (spell code.val), .sym stored, rfl⟩
  | App f x =>
    obtain ⟨a, b, ⟨aDense, left, ha⟩, ⟨bDense, right, hb⟩, rfl⟩ := meaning
    obtain ⟨lf, rx⟩ := topo _ _ _ stored
    exact ⟨.app aDense bDense, .app (left := ⟨f, 0#usize⟩) (right := ⟨x, 0#usize⟩) ⟨stored, rfl, rfl, lf, rx⟩ left right,
      by simp [RwLog.Term.bind_app, ha, hb]⟩

theorem record_spec (before : readback.Reifier) (root : View) (id : Usize)
    (roomMemo : before.memo.val.length < Usize.max) (roomValues : before.values.val.length < Usize.max) :
    before.record root id ⦃ after =>
      after.memo.val = before.memo.val ++ [(root, id)] ∧ after.values.val = before.values.val ++ [id] ∧
      after = { before with phase := .Stack, memo := after.memo, values := after.values } ⦄ := by
  unfold readback.Reifier.record
  step with alloc.vec.Vec.push_spec before.memo (root, id) roomMemo as ⟨memo, stored⟩
  step with alloc.vec.Vec.push_spec before.values id roomValues as ⟨values, added⟩
  exact ⟨stored, added⟩

/-- One fresh descriptor is stored at the old arena length. Its handle is
also recorded as the meaning of this exact scoped input view. -/
structure AppendAt (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root : View) (node : Node) (p : Pat) (after : readback.Reifier) (recent : alloc.vec.Vec Node) : Prop where
  appended : recent.val = nodes.val ++ [node]
  kept : Keeps nodes.deref recent.deref
  topological : Topological recent.deref
  exact : OutputAt ctx.spell recent.deref before.names.val nodes.len p
  memo : after.memo.val = before.memo.val ++ [(root, nodes.len)]
  values : after.values.val = before.values.val ++ [nodes.len]
  reifier : after = { before with phase := .Stack, memo := after.memo, values := after.values }

/-- The actual append credit allocates one accurately interpreted result
and records its handle without rescanning the arena. -/
theorem append_step_spec (ctx : ReadContext) (before : readback.Reifier) (nodes : alloc.vec.Vec Node)
    (root : View) (node : Node) (p : Pat) (phase : before.phase = .Append root node)
    (topological : Topological nodes.deref) (meaning : NodeAt ctx.spell nodes.deref before.names.val node p)
    (nodeRoom : nodes.val.length < Usize.max) (memoRoom : before.memo.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      event = .Pending ∧ AppendAt ctx before nodes root node p after recent ⦄ := by
  simp only [readback.Reifier.step, phase]
  step with alloc.vec.Vec.push_spec nodes node nodeRoom as ⟨recent, appended⟩
  have append : recent.deref.val = nodes.deref.val ++ [node] := by
    simpa only [Runtime.Term.deref_list] using appended
  have retained := keeps_append append
  have recentTopo := topological_append topological append meaning
  have stored : recent.deref.val[nodes.len.val]? = some node := by
    rw [Runtime.Term.deref_list, appended]
    simp
  have exactOut := output_checked_node recentTopo stored (node_kept meaning retained (.refl _))
  step with record_spec before root nodes.len memoRoom valueRoom as ⟨after, memo, values, state⟩
  exact ⟨appended, retained, recentTopo, exactOut, memo, values, state⟩

end RwLogVerified.DirectReference
