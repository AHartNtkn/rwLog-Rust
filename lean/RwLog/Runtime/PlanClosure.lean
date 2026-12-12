import RwLog.Runtime.PlanSemantics

/-! An append can add a derivation at an old address only if an old
instruction refers beyond the old tape. -/

namespace RwLog.Runtime

open Optimized

/-- Each instruction address reachable in one step is within the specified
prefix. Scoped slots and decoded terms are separate from tape addresses. -/
def DecodedInstruction.ReferencesBelow (bound : Nat) : DecodedInstruction → Prop
  | .call target _ _ => target < bound
  | .choice left right | .both left right => left < bound ∧ right < bound
  | .hide _ body => body < bound
  | .empty | .unit | .equation .. | .domain _ => True

/-- Calls may refer forwards or recurse, but every reference names an
instruction in this tape. -/
def DecodedPlan.ReferencesClosed (plan : DecodedPlan) : Prop :=
  ∀ (pc : Nat) (instruction : DecodedInstruction), plan.nodes[pc]? = some instruction →
    DecodedInstruction.ReferencesBelow plan.nodes.size instruction

namespace DecodedPlan

private theorem lookup_prefix {old later : DecodedPlan} (kept : old.nodes.toList <+: later.nodes.toList)
    {pc : Nat} (inside : pc < old.nodes.size) : later.nodes[pc]? = old.nodes[pc]? := by
  obtain ⟨suffix, appended⟩ := kept
  have found : later.nodes.toList[pc]? = old.nodes.toList[pc]? := by
    rw [← appended, List.getElem?_append_left (by simpa using inside)]
  simpa using found

/-- Every later proof at an old address has the same proof in the
reference-closed old tape, at the same call depth and assignment. -/
theorem DerivesWithin.restrict {old later : DecodedPlan} {M : Interp} {depth pc : Nat}
    {σ : Assignment} (derived : later.DerivesWithin M depth pc σ)
    (kept : old.nodes.toList <+: later.nodes.toList) (closed : old.ReferencesClosed)
    (inside : pc < old.nodes.size) : old.DerivesWithin M depth pc σ := by
  have read {address : Nat} {instruction : DecodedInstruction}
      (found : later.nodes[address]? = some instruction) (past : address < old.nodes.size) :
      old.nodes[address]? = some instruction :=
    (lookup_prefix kept past).symm.trans found
  induction derived with
  | unit stored => exact .unit (read stored inside)
  | equation stored same => exact .equation (read stored inside) same
  | domain stored accepted => exact .domain (read stored inside) accepted
  | choiceLeft stored _ ih =>
    have earlier := read stored inside
    exact .choiceLeft earlier (ih (closed _ _ earlier).1)
  | choiceRight stored _ ih =>
    have earlier := read stored inside
    exact .choiceRight earlier (ih (closed _ _ earlier).2)
  | both stored _ _ lhs rhs =>
    have earlier := read stored inside
    exact .both earlier (lhs (closed _ _ earlier).1) (rhs (closed _ _ earlier).2)
  | hide stored _ ih =>
    have earlier := read stored inside
    exact .hide earlier (ih (closed _ _ earlier))
  | call stored left right _ ih =>
    have earlier := read stored inside
    exact .call earlier left right (ih (closed _ _ earlier))

theorem derivesWithin_prefix_iff {old later : DecodedPlan} (kept : old.nodes.toList <+: later.nodes.toList)
    (closed : old.ReferencesClosed) {pc : Nat} (inside : pc < old.nodes.size)
    (M : Interp) (depth : Nat) (σ : Assignment) :
    later.DerivesWithin M depth pc σ ↔ old.DerivesWithin M depth pc σ :=
  ⟨fun derived => derived.restrict kept closed inside, fun derived => derived.extend old kept⟩

end DecodedPlan

end RwLog.Runtime
