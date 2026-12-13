import RwLogVerified.DirectTerm.Unifier

/-! Region construction in the extracted, shared equation arena. -/

namespace RwLogVerified.RegionArena

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term
open Runtime.Term (Equation HeadAt HopAt TermAt)
open alloc.vec (Vec)
open direct (System)

def atZero (term : Usize) : view.View := ⟨term, 0#usize⟩

private def variableSlot : view.Node → Option Nat
  | .Var slot => some slot.val
  | _ => none

/-- Variable nodes occur exactly once, in consecutive slot order, across the arena. -/
def Dense (state : System) : Prop :=
  state.nodes.val.filterMap variableSlot = List.range state.solver.width.val

structure Added (before after : System) (id : Usize) (node : view.Node) : Prop where
  index : id.val = before.nodes.val.length
  nodes : after.nodes.val = before.nodes.val ++ [node]
  work : after.solver.state = before.solver.state

theorem Added.read_new {before after : System} {id : Usize} {node : view.Node}
    (added : Added before after id node) : after.nodes.val[id.val]? = some node := by
  rw [added.nodes, added.index, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem Added.read_old {before after : System} {id : Usize} {node : view.Node}
    (added : Added before after id node) {position : Usize} (inside : position.val < before.nodes.val.length) :
    after.nodes.val[position.val]? = before.nodes.val[position.val]? := by
  rw [added.nodes, List.getElem?_append_left inside]

structure Equated (before after : System) (left right : Usize) : Prop where
  pending : after.solver.state.pending.val = before.solver.state.pending.val ++ [(atZero left, atZero right)]
  frame : after = { before with solver := { before.solver with state :=
    { before.solver.state with pending := after.solver.state.pending } } }

def ZeroEquations (state : System) : Prop :=
  ∀ eq : Equation, eq ∈ state.solver.state.pending.val → eq.1.offset = 0#usize ∧ eq.2.offset = 0#usize

theorem Equated.zero_equations {before after : System} {left right : Usize}
    (added : Equated before after left right) (zero : ZeroEquations before) : ZeroEquations after := by
  intro eq member
  rw [added.pending, List.mem_append, List.mem_singleton] at member
  rcases member with prior | rfl
  · exact zero eq prior
  · exact ⟨rfl, rfl⟩

theorem new_spec : System.new ⦃ state =>
    state.nodes.val = [] ∧ state.solver.width = 0#usize ∧
    Runtime.Term.BootAt [] 0#usize state.solver ∧ Dense state ∧ ZeroEquations state ⦄ := by
  simp [System.new, direct.Unifier.new, direct.Kernel.empty, Dense, Runtime.Term.BootAt,
    Runtime.Term.slot, Runtime.Term.memoMembers, ZeroEquations]

theorem fresh_spec (before : System) (arenaRoom : before.nodes.val.length < Usize.max)
    (slotRoom : before.solver.width.val < Usize.max) : before.fresh ⦃ id after =>
      Added before after id (.Var before.solver.width) ∧
      after.solver.width.val = before.solver.width.val + 1 ∧ (Dense before → Dense after) ⦄ := by
  unfold System.fresh
  step with Vec.push_spec before.nodes (.Var before.solver.width) arenaRoom as ⟨nodes, stored⟩
  step with Usize.add_spec (x := before.solver.width) (y := 1#usize) (by simpa using slotRoom) as ⟨width, raised⟩
  have grew : width.val = before.solver.width.val + 1 := raised
  refine ⟨⟨Vec.len_val _, stored, rfl⟩, grew, ?_⟩
  intro dense
  change nodes.val.filterMap variableSlot = List.range width.val
  change before.nodes.val.filterMap variableSlot = _ at dense
  rw [stored, List.filterMap_append, grew, List.range_succ, dense]
  rfl

private theorem dense_fixed {before after : System} {id : Usize} {node : view.Node}
    (added : Added before after id node) (same : after.solver.width = before.solver.width)
    (noSlot : variableSlot node = none) (dense : Dense before) : Dense after := by
  change before.nodes.val.filterMap variableSlot = _ at dense
  simp [Dense, added.nodes, List.filterMap_append, noSlot, same, dense]

theorem symbol_spec (before : System) (code : Usize) (room : before.nodes.val.length < Usize.max) :
    before.symbol code ⦃ id after => Added before after id (.Sym code) ∧ after.solver = before.solver ∧
      (Dense before → Dense after) ⦄ := by
  unfold System.symbol
  step with Vec.push_spec before.nodes (.Sym code) room as ⟨nodes, stored⟩
  have added : Added before ⟨nodes, before.solver⟩ before.nodes.len (.Sym code) := ⟨Vec.len_val _, stored, rfl⟩
  exact ⟨added, dense_fixed added rfl rfl⟩

theorem apply_spec (before : System) (left right : Usize) (room : before.nodes.val.length < Usize.max) :
    before.apply left right ⦃ id after => Added before after id (.App left right) ∧ after.solver = before.solver ∧
      (Dense before → Dense after) ⦄ := by
  unfold System.apply
  step with Vec.push_spec before.nodes (.App left right) room as ⟨nodes, stored⟩
  have added : Added before ⟨nodes, before.solver⟩ before.nodes.len (.App left right) := ⟨Vec.len_val _, stored, rfl⟩
  exact ⟨added, dense_fixed added rfl rfl⟩

theorem equate_spec (before : System) (left right : Usize)
    (room : before.solver.state.pending.val.length < Usize.max) :
    before.equate left right ⦃ after => Equated before after left right ⦄ := by
  unfold System.equate
  step with Vec.push_spec before.solver.state.pending (⟨left, 0#usize⟩, ⟨right, 0#usize⟩) room as ⟨pending, stored⟩
  exact ⟨stored, rfl⟩

private theorem term_preserved {nodes larger : Slice view.Node} {names : Nat → Sym} {width wide : Nat}
    {v : view.View} {pat : Pat} (typed : TermAt nodes names width v pat) (growth : width ≤ wide)
    (same : ∀ (p : Nat) {n}, nodes.val[p]? = some n → larger.val[p]? = some n) : TermAt larger names wide v pat := by
  induction typed with
  | var root =>
    obtain ⟨raw, found, slot, inside⟩ := root
    exact .var ⟨raw, same _ found, slot, Nat.lt_of_lt_of_le inside growth⟩
  | sym root => exact .sym (same _ root)
  | app root _ _ left right =>
    obtain ⟨found, offL, offR, earlierL, earlierR⟩ := root
    exact .app ⟨same _ found, offL, offR, earlierL, earlierR⟩ left right

theorem append_term {before after : System} {id : Usize} {node : view.Node} {names : Nat → Sym}
    {address : view.View} {pat : Pat} (added : Added before after id node)
    (growth : before.solver.width.val ≤ after.solver.width.val)
    (typed : TermAt before.nodes.deref names before.solver.width.val address pat) :
    TermAt after.nodes.deref names after.solver.width.val address pat := by
  refine term_preserved typed growth ?_
  intro position raw found
  simp only [Runtime.Term.deref_list] at found ⊢
  rw [added.nodes, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
  exact found

theorem fresh_term {before after : System} {id : Usize} {names : Nat → Sym}
    (added : Added before after id (.Var before.solver.width))
    (growth : after.solver.width.val = before.solver.width.val + 1) :
    TermAt after.nodes.deref names after.solver.width.val (atZero id) (.var before.solver.width.val) := by
  apply TermAt.var (slot := before.solver.width)
  exact ⟨before.solver.width, by simpa only [atZero, Runtime.Term.deref_list] using added.read_new,
    by simp [atZero], by omega⟩

theorem symbol_term {before after : System} {id code : Usize} {names : Nat → Sym}
    (added : Added before after id (.Sym code)) :
    TermAt after.nodes.deref names after.solver.width.val (atZero id) (.sym (names code.val)) := by
  exact .sym (code := code) (by simpa only [HeadAt, atZero, Runtime.Term.deref_list] using added.read_new)

private theorem term_root {nodes : Slice view.Node} {names : Nat → Sym} {width : Nat}
    {address : view.View} {term : Pat} (typed : TermAt nodes names width address term) :
    ∃ cell, nodes.val[address.term.val]? = some cell := by
  cases typed with
  | var root =>
    obtain ⟨raw, found, _, _⟩ := root
    exact ⟨.Var raw, found⟩
  | sym root => exact ⟨_, root⟩
  | app root _ _ => exact ⟨_, root.1⟩

theorem apply_term {before after : System} {id left right : Usize} {names : Nat → Sym} {first second : Pat}
    (added : Added before after id (.App left right))
    (growth : before.solver.width.val ≤ after.solver.width.val)
    (firstAt : TermAt before.nodes.deref names before.solver.width.val (atZero left) first)
    (secondAt : TermAt before.nodes.deref names before.solver.width.val (atZero right) second) :
    TermAt after.nodes.deref names after.solver.width.val (atZero id) (.app first second) := by
  have earlier (v : Usize) (term : Pat)
      (typed : TermAt before.nodes.deref names before.solver.width.val (atZero v) term) : v.val < id.val := by
    obtain ⟨_, found⟩ := term_root typed
    simp only [Runtime.Term.deref_list, atZero] at found
    rw [added.index]
    exact (List.getElem?_eq_some_iff.mp found).choose
  exact .app (left := atZero left) (right := atZero right)
    ⟨by simpa only [atZero, Runtime.Term.deref_list] using added.read_new, rfl, rfl,
    earlier left first firstAt, earlier right second secondAt⟩
    (append_term added growth firstAt) (append_term added growth secondAt)

/-- Adding a port equation requires exactly equality of the two decoded terms. -/
theorem equate_readback {W : Type} {before after : System} {left right : Usize} {names : Nat → Sym}
    {first second : Pat} (added : Equated before after left right) (σ : Nat → RwLog.Term W)
    (firstAt : TermAt before.nodes.deref names before.solver.width.val (atZero left) first)
    (secondAt : TermAt before.nodes.deref names before.solver.width.val (atZero right) second) :
    Runtime.Term.EqsSat after.nodes.deref names after.solver.width.val σ after.solver.state.pending.val ↔
      Runtime.Term.EqsSat before.nodes.deref names before.solver.width.val σ before.solver.state.pending.val ∧
      first.bind σ = second.bind σ := by
  have nodes := congrArg System.nodes added.frame
  have width := congrArg (fun system => system.solver.width) added.frame
  change after.nodes = before.nodes at nodes
  change after.solver.width = before.solver.width at width
  rw [nodes, width, added.pending]
  simp only [Runtime.Term.EqsSat, List.mem_append, List.mem_singleton]
  constructor
  · intro read
    exact ⟨fun eq found => read eq (.inl found),
      (Runtime.Term.eq_sat_exact σ firstAt secondAt).mp (read _ (.inr rfl))⟩
  · rintro ⟨prior, equal⟩ eq (found | rfl)
    · exact prior eq found
    · exact (Runtime.Term.eq_sat_exact σ firstAt secondAt).mpr equal

def encodeHop : core.result.Result view.Hop view.Error → Option (U8 × Usize × Usize)
  | .Ok (.Link next) => some (3#u8, next.term, 0#usize)
  | .Ok (.Ready (.Var slot)) => some (0#u8, slot, 0#usize)
  | .Ok (.Ready (.Sym code)) => some (1#u8, code, 0#usize)
  | .Ok (.Ready (.App left right)) => some (2#u8, left.term, right.term)
  | .Err _ => none

/-- Inspection reports one link or one ready head from the verified scoped arena walk. -/
theorem inspect_spec (state : System) (term : Usize) : state.inspect term ⦃ output =>
    ∃ answer, HopAt state.nodes.deref state.solver.state.bindings.deref (atZero term) answer ∧
      output = encodeHop answer ⦄ := by
  simp only [System.inspect, direct.Unifier.bindings, bind_ok]
  step with Runtime.Term.hop_spec state.nodes.deref state.solver.state.bindings.deref ⟨term, 0#usize⟩ as ⟨answer, looked⟩
  cases answer with
  | Err error => exact (WP.spec_ok _).mpr ⟨_, looked, rfl⟩
  | Ok hop =>
    cases hop with
    | Link next => exact (WP.spec_ok _).mpr ⟨_, looked, rfl⟩
    | Ready head => cases head <;> exact (WP.spec_ok _).mpr ⟨_, looked, rfl⟩

end RwLogVerified.RegionArena
