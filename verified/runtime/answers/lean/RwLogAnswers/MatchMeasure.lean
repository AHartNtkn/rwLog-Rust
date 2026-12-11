import RwLogAnswers.OccursPulse
import RwLogAnswers.RootHopBudget

/-! Compare progress under one unchanged binding vector. Elimination has
a separate primary measure, the number of unbound registers. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

noncomputable section

private def decodedTerm (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (v : View) : Pat :=
  open Classical in
  if known : ∃ t, TermAt nodes symbol width v t then known.choose else .var 0

private theorem decoded_exact {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View} {t : Pat}
    (represented : TermAt nodes symbol width v t) : decodedTerm nodes symbol width v = t := by
  unfold decodedTerm
  rw [dite_eq_left (show ∃ a, TermAt nodes symbol width v a from ⟨t, represented⟩)]
  exact term_unique (Exists.choose_spec ⟨t, represented⟩) represented

def viewWeight (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) (v : View) : Nat :=
  ((decodedTerm nodes symbol width v).bind θ).size

theorem view_weight {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View} {term : Pat}
    (θ : Nat → Pat) (represented : TermAt nodes symbol width v term) :
    viewWeight nodes symbol width θ v = (term.bind θ).size := by simp [viewWeight, decoded_exact represented]

def equationWeight (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) (entry : Equation) : Nat :=
  viewWeight nodes symbol width θ entry.1 + viewWeight nodes symbol width θ entry.2

def pendingWeight (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat)
    (pending : List Equation) : Nat :=
  (pending.map (equationWeight nodes symbol width θ)).sum

def activeWeight (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) : Phase → Nat
  | .Pending | .Done _ => 0
  | .Left left right | .Right left _ right => equationWeight nodes symbol width θ (left, right)
  | .Occurs target rhs => (θ target.val).size + viewWeight nodes symbol width θ rhs

def matchWeight {M : Type} (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat)
    (state : KernelState M) (phase : Phase) : Nat :=
  pendingWeight nodes symbol state.bindings.val.length θ state.pending.val +
    activeWeight nodes symbol state.bindings.val.length θ phase

theorem unbound_slots_decrease (env : Slots) (target : Nat) (rhs : View)
    (inside : target < env.length) (free : slot env target = none) :
    (env.set target (some rhs)).countP Option.isNone < env.countP Option.isNone := by
  have vacant : env[target] = none := by
    simpa [slot, List.getElem?_eq_getElem inside] using free
  have positive := List.boole_getElem_le_countP (p := Option.isNone) inside
  rw [List.countP_set inside, vacant]
  simp only [Option.isNone_none, Option.isNone_some, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
  rw [vacant] at positive
  simp only [Option.isNone_none, ite_true] at positive
  omega

theorem model_unique {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {first second : Nat → Pat} (a : Model nodes symbol width env first) (b : Model nodes symbol width env second) :
    first = second := by
  funext i
  have keep : (first i).bind second = first i := by
    conv_rhs => rw [← Term.bind_var_id (first i)]
    apply Term.bind_congr
    intro v appears
    exact b.identity v (a.normal i v appears)
  exact keep.symm.trans (a.factors second b.solves i)

theorem view_weight_link {nodes : Slice Node} {symbol : Nat → Sym} {env : Slice (Option View)}
    {θ : Nat → Pat} {start next : View} {before after : Pat}
    (model : Model nodes symbol env.val.length env.val θ)
    (edge : Link nodes env start next)
    (readBefore : TermAt nodes symbol env.val.length start before)
    (readAfter : TermAt nodes symbol env.val.length next after) :
    viewWeight nodes symbol env.val.length θ start = viewWeight nodes symbol env.val.length θ next := by
  rw [view_weight θ readBefore, view_weight θ readAfter, link_value model.solves edge readBefore readAfter]

theorem match_pop_weight {M : Type} {nodes : Slice Node} {symbol : Nat → Sym} {θ : Nat → Pat}
    (before : KernelState M) (pending : alloc.vec.Vec Equation) (left right : View)
    (split : before.pending.val = pending.val ++ [(left, right)]) :
    matchWeight nodes symbol θ { before with pending } (.Left left right) =
      matchWeight nodes symbol θ before .Pending := by
  simp [matchWeight, pendingWeight, activeWeight, split]

/-- The concrete head comparison either consumes a positive equation,
decomposes it into smaller child obligations, or retains its full weight
while the occurs traversal is held. -/
theorem compared_work {M : Type} {nodes : Slice Node} {symbol : Nat → Sym}
    {before after : KernelState M} {θ : Nat → Pat} {phase : Phase} {left right : View} {a b : Pat}
    (l : TermAt nodes symbol before.bindings.val.length left a)
    (r : TermAt nodes symbol before.bindings.val.length right b)
    (previous : Compared nodes symbol before θ a b phase after) :
    match phase with
    | .Pending => matchWeight nodes symbol θ after .Pending <
        matchWeight nodes symbol θ before (.Left left right)
    | .Occurs target rhs => matchWeight nodes symbol θ after (.Occurs target rhs) =
        matchWeight nodes symbol θ before (.Left left right)
    | .Done .NoSolution => True
    | _ => False := by
  cases previous with
  | equal same =>
    have positive : 0 < (a.bind θ).size := Term.size_pos _
    simp only [matchWeight, activeWeight, equationWeight, view_weight θ l, view_weight θ r, Nat.add_zero]
    omega
  | assign raw orientation _ _ _ _ =>
    simp only [matchWeight, activeWeight, equationWeight, view_weight θ l, view_weight θ r, view_weight θ raw]
    rcases orientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [Term.bind_var]
      omega
  | decompose leftShape rightShape ll lr rl rr attached =>
    simp only [matchWeight, activeWeight, equationWeight, view_weight θ l, view_weight θ r,
      pendingWeight, attached, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rw [leftShape, rightShape]
    simp only [view_weight θ ll, view_weight θ lr, view_weight θ rl, view_weight θ rr,
      Term.bind_app, Term.size]
    omega
  | conflict _ => trivial

end

end RwLogAnswers
