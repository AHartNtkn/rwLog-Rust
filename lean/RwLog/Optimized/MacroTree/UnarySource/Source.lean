import RwLog.Optimized.MacroTreeEmpty
import RwLog.Optimized.Recurrence

/-! Source recognition for ranked unary transformations with fixed per-level output growth. -/

namespace RwLog.Optimized.MacroTree.UnarySource

open Recurrence (Signature encode tower)

structure Shape where
  input : Signature
  output : Signature
  stride : Nat
  deriving DecidableEq

def Shape.seed (shape : Shape) : Rel :=
  .span ⟨.sym shape.input.zero, .sym shape.output.zero, []⟩

def Shape.peel (shape : Shape) : Rel :=
  .span ⟨.app (.sym shape.input.successor) (.var 0), .var 0, []⟩

def Shape.grow (shape : Shape) : Rel :=
  .span ⟨.var 0, tower shape.output.successor shape.stride (.var 0), []⟩

def Shape.body (shape : Shape) (name : Name) : Rel :=
  .or shape.seed (.seq shape.peel (.seq (.call name) shape.grow))

def Shape.pairs (shape : Shape) : PRel :=
  {pair | ∃ depth, pair.1 = encode shape.input depth ∧ pair.2 = encode shape.output (shape.stride * depth)}

private theorem tower_add {V : Type} (symbol : Sym) (first second : Nat) (tail : Term V) :
    tower symbol (first + second) tail = tower symbol first (tower symbol second tail) := by
  induction first with
  | zero => simp [tower]
  | succ first ih => simp [tower, Nat.succ_add, ih]

private theorem tower_bind {V W : Type} (symbol : Sym) (length : Nat) (tail : Term V) (env : V → Term W) :
    (tower symbol length tail).bind env = tower symbol length (tail.bind env) := by
  induction length with
  | zero => rfl
  | succ length ih => simp [tower, Term.bind, ih]

theorem Shape.encode_next (shape : Shape) (depth : Nat) :
    encode shape.output (shape.stride * (depth + 1)) =
      tower shape.output.successor shape.stride (encode shape.output (shape.stride * depth)) := by
  simp only [encode, Nat.mul_succ, Nat.add_comm (shape.stride * depth), tower_add]

private theorem denote_seed (shape : Shape) (M : Interp) (env : Name → PRel) :
    denoteAt M env shape.seed = {p | p = (encode shape.input 0, encode shape.output 0)} := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = (.sym shape.input.zero : Pat).bind σ ∧
    p.2 = (.sym shape.output.zero : Pat).bind σ ∧ ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔
    p = (encode shape.input 0, encode shape.output 0)
  simp only [encode, tower, Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, Prod.ext_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => .sym shape.input.zero, h⟩⟩

private theorem denote_peel (shape : Shape) (M : Interp) (env : Name → PRel) :
    denoteAt M env shape.peel = {p | p.1 = .app (.sym shape.input.successor) p.2} := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = (.app (.sym shape.input.successor) (.var 0) : Pat).bind σ ∧
    p.2 = (.var 0 : Pat).bind σ ∧ ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
  simp only [Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, Set.mem_ofPred_eq]
  exact ⟨fun ⟨σ, left, right⟩ => right.symm ▸ left, fun mapping => ⟨fun _ => p.2, mapping, rfl⟩⟩

private theorem denote_grow (shape : Shape) (M : Interp) (env : Name → PRel) :
    denoteAt M env shape.grow = {p | p.2 = tower shape.output.successor shape.stride p.1} := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = (.var 0 : Pat).bind σ ∧
    p.2 = (tower shape.output.successor shape.stride (.var 0) : Pat).bind σ ∧ ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ _
  simp only [tower_bind, Term.bind, List.not_mem_nil, false_implies, implies_true, and_true, Set.mem_ofPred_eq]
  exact ⟨fun ⟨σ, left, right⟩ => left.symm ▸ right, fun mapping => ⟨fun _ => p.1, rfl, mapping⟩⟩

private def Shape.next (shape : Shape) (previous : PRel) : PRel :=
  {p | p = (encode shape.input 0, encode shape.output 0) ∨
    ∃ left right, (left, right) ∈ previous ∧
      p.1 = .app (.sym shape.input.successor) left ∧
      p.2 = tower shape.output.successor shape.stride right}

private theorem denote_body (shape : Shape) (name : Name) (M : Interp) (env : Name → PRel) :
    denoteAt M env (shape.body name) = shape.next (env name) := by
  unfold Shape.body
  change denoteAt M env shape.seed ∪
    (denoteAt M env shape.peel).comp ((env name).comp (denoteAt M env shape.grow)) = _
  rw [denote_seed, denote_peel, denote_grow]
  ext p
  constructor
  · rintro (seeded | ⟨left, peeled, right, previous, grown⟩)
    · exact Or.inl seeded
    · exact Or.inr ⟨left, right, previous, peeled, grown⟩
  · rintro (seeded | ⟨left, right, previous, peeled, grown⟩)
    · exact Or.inl seeded
    · exact Or.inr ⟨left, peeled, right, previous, grown⟩

theorem Shape.source_pairs (shape : Shape) (program : Program) (interp : Interp) (name : Name)
    (bodyAt : program.body name = shape.body name) : program.semAt interp (.call name) = shape.pairs := by
  change program.meaningAt interp name = shape.pairs
  apply le_antisymm
  · let candidate : Name → PRel := fun key => if key = name then shape.pairs else Set.univ
    have selected : candidate name = shape.pairs := ite_eq_left rfl
    have closed : program.stepAt interp candidate ≤ candidate := by
      intro key pair found
      by_cases same : key = name
      · subst key
        change pair ∈ denoteAt interp candidate (program.body name) at found
        rw [bodyAt, denote_body, selected] at found
        rw [selected]
        change pair ∈ shape.next shape.pairs at found
        rcases found with seeded | ⟨left, right, previous, peeled, grown⟩
        · exact ⟨0, congrArg Prod.fst seeded, by simpa using congrArg Prod.snd seeded⟩
        · obtain ⟨depth, leftAt, rightAt⟩ := previous
          refine ⟨depth + 1, ?_, ?_⟩
          · exact peeled.trans (congrArg (Term.app (.sym shape.input.successor)) leftAt)
          · change right = encode shape.output (shape.stride * depth) at rightAt
            exact grown.trans (by rw [rightAt, shape.encode_next])
      · have outside : candidate key = Set.univ := ite_eq_right same
        rw [outside]
        exact Set.mem_univ pair
    rw [← selected]
    exact OrderHom.lfp_le _ closed name
  · rintro pair ⟨depth, hp, hq⟩
    have unfolding : program.meaningAt interp name = shape.next (program.meaningAt interp name) := by
      conv_lhs => rw [program.meaningAt_eq interp name, bodyAt, denote_body]
    have covered (n : Nat) : (encode shape.input n, encode shape.output (shape.stride * n)) ∈ program.meaningAt interp name := by
      induction n with
      | zero => rw [unfolding]; exact Or.inl (by simp)
      | succ n ih =>
        rw [unfolding]
        exact Or.inr ⟨encode shape.input n, encode shape.output (shape.stride * n), ih, rfl, shape.encode_next n⟩
    rw [show pair = (encode shape.input depth, encode shape.output (shape.stride * depth)) from Prod.ext hp hq]
    exact covered depth

end RwLog.Optimized.MacroTree.UnarySource
