import RwLog.Optimized.TreePair

/-! # Feasibility over a shared tree-automaton transition layout -/

namespace RwLog.Optimized.TreePair

/-- Endpoint masks over a common carrier. The shared-variable test is positive. -/
inductive StateFamily where
  | empty
  | leaf (mode : Mode) (left right : Set Nat)
  | gate (operation : Operation) (left right : StateFamily)

def StateFamily.holds : StateFamily → Nat → Nat → Prop → Prop
  | .empty, _, _, _ => False
  | .leaf mode left right, l, r, equal => l ∈ left ∧ r ∈ right ∧
      match mode with
      | .independent => True
      | .linked => equal
  | .gate .union a b, l, r, equal => a.holds l r equal ∨ b.holds l r equal
  | .gate .intersection a b, l, r, equal => a.holds l r equal ∧ b.holds l r equal

/-- Interpret the masks by running the common transition system on ground trees. -/
def StateFamily.inflate (run : GTerm → Nat) : StateFamily → Family
  | .empty => .empty
  | .leaf mode left right => .leaf mode (run ⁻¹' left) (run ⁻¹' right)
  | .gate op left right => .gate op (left.inflate run) (right.inflate run)

theorem StateFamily.holds_mono (family : StateFamily) (left right : Nat) {a b : Prop}
    (h : a → b) : family.holds left right a → family.holds left right b := by
  induction family with
  | empty => exact id
  | leaf mode l r =>
    cases mode with
    | independent => exact id
    | linked => exact fun ⟨hl, hr, he⟩ => ⟨hl, hr, h he⟩
  | gate op l r ihl ihr =>
    cases op
    · exact Or.imp ihl ihr
    · exact And.imp ihl ihr

theorem StateFamily.mem_inflate (family : StateFamily) (run : GTerm → Nat) (left right : GTerm) :
    (left, right) ∈ (family.inflate run).den ↔ family.holds (run left) (run right) (left = right) := by
  induction family with
  | empty => rfl
  | leaf mode l r => cases mode <;> rfl
  | gate op l r ihl ihr =>
    cases op
    · exact or_congr ihl ihr
    · exact and_congr ihl ihr

/-- Equal reached states admit a common tree witness. For different states,
any pair of representatives has distinct trees. Thus testing equality on
state codes is sufficient for existential feasibility, with no term enumeration. -/
theorem StateFamily.nonempty_iff (family : StateFamily) (run : GTerm → Nat) :
    (family.inflate run).den.Nonempty ↔ ∃ l ∈ Set.range run, ∃ r ∈ Set.range run,
      family.holds l r (l = r) := by
  constructor
  · rintro ⟨⟨left, right⟩, hm⟩
    refine ⟨run left, ⟨left, rfl⟩, run right, ⟨right, rfl⟩, ?_⟩
    exact family.holds_mono _ _ (congrArg run) ((family.mem_inflate run left right).mp hm)
  · rintro ⟨l, ⟨left, rfl⟩, r, ⟨right, rfl⟩, hm⟩
    by_cases h : run left = run right
    · refine ⟨(left, left), (family.mem_inflate run left left).mpr ?_⟩
      rw [← h] at hm
      exact family.holds_mono _ _ (fun _ => rfl) hm
    · exact ⟨(left, right), (family.mem_inflate run left right).mpr
        (family.holds_mono _ _ (fun he => (h he).elim) hm)⟩

end RwLog.Optimized.TreePair
