import RwLogVerified.Runtime.Term.Compare

/-! Solution sets of suspended finite-term unification states. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

variable {M : Type} (members : M → Set View)

abbrev Equation := View × View

def WellEquation (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (pair : Equation) : Prop :=
  ValidView nodes symbol width pair.1 ∧ ValidView nodes symbol width pair.2

def EqSat {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) (pair : Equation) : Prop :=
  ∃ a b, TermAt nodes symbol width pair.1 a ∧ TermAt nodes symbol width pair.2 b ∧ a.bind σ = b.bind σ

def EqsSat {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) (pending : List Equation) : Prop :=
  ∀ eq ∈ pending, EqSat nodes symbol width σ eq

def BoundSat {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) (target : Usize) (rhs : View) : Prop :=
  ∃ term, TermAt nodes symbol width rhs term ∧ σ target.val = term.bind σ

theorem eq_sat_exact {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {left right : View} {a b : Pat} (σ : Nat → RwLog.Term W)
    (l : TermAt nodes symbol width left a) (r : TermAt nodes symbol width right b) :
    EqSat nodes symbol width σ (left, right) ↔ a.bind σ = b.bind σ := by
  constructor
  · rintro ⟨rawL, rawR, hl, hr, equal⟩
    obtain rfl := term_unique hl l
    obtain rfl := term_unique hr r
    exact equal
  · intro equal
    exact ⟨a, b, l, r, equal⟩

theorem bound_sat_exact {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {rhs : View} {t : Pat} (σ : Nat → RwLog.Term W) (target : Usize) (represented : TermAt nodes symbol width rhs t) :
    BoundSat nodes symbol width σ target rhs ↔ σ target.val = t.bind σ := by
  constructor
  · rintro ⟨raw, hr, equal⟩
    obtain rfl := term_unique hr represented
    exact equal
  · intro equal
    exact ⟨t, represented, equal⟩

@[simp] theorem eqs_sat_nil {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) : EqsSat nodes symbol width σ [] := by
  simp [EqsSat]

theorem eqs_sat_append {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) (before after : List Equation) :
    EqsSat nodes symbol width σ (before ++ after) ↔
      EqsSat nodes symbol width σ before ∧ EqsSat nodes symbol width σ after := by
  constructor
  · intro both
    exact ⟨fun eq member => both eq (List.mem_append_left _ member),
      fun eq member => both eq (List.mem_append_right _ member)⟩
  · rintro ⟨honorsBefore, honorsAfter⟩ eq member
    exact (List.mem_append.mp member).elim (honorsBefore eq) (honorsAfter eq)

@[simp] theorem eqs_sat_one {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) (eq : Equation) : EqsSat nodes symbol width σ [eq] ↔ EqSat nodes symbol width σ eq := by
  simp [EqsSat]

def ActiveSat {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (σ : Nat → RwLog.Term W) : Phase → Prop
  | .Pending | .Done .Solved => True
  | .Left l r | .Right l _ r => EqSat nodes symbol width σ (l, r)
  | .Occurs target rhs => BoundSat nodes symbol width σ target rhs
  | .Done _ => False

def Meaning {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (s : KernelState M)
    (σ : Nat → RwLog.Term W) : Prop :=
  Satisfies nodes symbol s.bindings.val.length s.bindings.val σ ∧
  EqsSat nodes symbol s.bindings.val.length σ s.pending.val ∧
  ActiveSat nodes symbol s.bindings.val.length σ s.phase

def PhaseWell (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat) (state : KernelState M) : Phase → Prop
  | .Pending => state.occurs.val = [] ∧ members state.memo = ∅
  | .Left left right => state.occurs.val = [] ∧ members state.memo = ∅ ∧ WellEquation nodes symbol state.bindings.val.length (left, right)
  | .Right left head right => state.occurs.val = [] ∧ members state.memo = ∅ ∧ WellEquation nodes symbol state.bindings.val.length (left, right) ∧
      Ready nodes state.bindings.deref left head
  | .Occurs target rhs => ∃ t, TermAt nodes symbol state.bindings.val.length rhs t ∧
      target.val < state.bindings.val.length ∧ slot state.bindings.val target.val = none ∧
      t.bind θ ≠ .var target.val ∧ OccursInvariant nodes symbol state.bindings.val.length θ target.val t state.occurs.val (members state.memo)
  | .Done .Solved => state.pending.val = []
  | .Done .NoSolution => True
  | .Done _ => False

structure KernelWell (nodes : Slice Node) (symbol : Nat → Sym) (state : KernelState M) (θ : Nat → Pat) : Prop where
  model : Model nodes symbol state.bindings.val.length state.bindings.val θ
  pending : ∀ pair ∈ state.pending.val, WellEquation nodes symbol state.bindings.val.length pair
  phase : PhaseWell members nodes symbol θ state state.phase

theorem link_value {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {σ : Nat → RwLog.Term W} {sourceView targetView : View}
    (satisfied : Satisfies nodes symbol bindings.val.length bindings.val σ) (edge : Link nodes bindings sourceView targetView)
    {before after : Pat} (source : TermAt nodes symbol bindings.val.length sourceView before)
    (target : TermAt nodes symbol bindings.val.length targetView after) : before.bind σ = after.bind σ := by
  obtain ⟨index, root, existing⟩ := edge
  obtain ⟨t, ht, assigned⟩ := satisfied index.val targetView (by simp [slot, existing])
  have sourceShape := term_unique source (.var root)
  have targetShape := term_unique target ht
  rw [sourceShape, targetShape, RwLog.Term.bind_var, assigned]

theorem link_valid {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)} {θ : Nat → Pat}
    {sourceView targetView : View} (model : Model nodes symbol bindings.val.length bindings.val θ) (edge : Link nodes bindings sourceView targetView) :
    ValidView nodes symbol bindings.val.length targetView := by
  obtain ⟨index, _, backed⟩ := edge
  obtain ⟨t, known, _⟩ := model.solves index.val targetView (by simp [slot, backed])
  exact ⟨t, known⟩

theorem rejecting_occurrence {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {θ : Nat → Pat} (model : Model nodes symbol width env θ) {x : Nat} {t : Pat} {σ : Nat → RwLog.Term W}
    (proper : t.bind θ ≠ .var x) (occurs : x ∈ (t.bind θ).vars)
    (old : Satisfies nodes symbol width env σ) : σ x ≠ t.bind σ := by
  have nonvar : ∀ v, t.bind θ ≠ .var v := by
    intro v changed
    rw [changed] at occurs
    have equal : x = v := by simpa [RwLog.Term.vars] using occurs
    exact proper (equal ▸ changed)
  have reject := RwLog.Term.occurs_ne σ occurs nonvar
  rwa [RwLog.Term.bind_bind, RwLog.Term.bind_congr (t := t) (fun v _ => model.factors σ old v)] at reject

end RwLogVerified.Runtime.Term
