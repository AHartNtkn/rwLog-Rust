import RwLog.Runtime.PlanClosure
import RwLogVerified.GraphProgramDriver

/-! The compiled structural postorder and resolved call bounds give
reference closure of the decoded instruction vector. -/

namespace RwLogVerified.GraphLowering

open Aeneas Aeneas.Std RwLog RwLog.Runtime

/-- The native structural operands are strictly earlier than their parent.
A resolved call only needs a target within the whole native tape. -/
theorem referencesClosed_of_native {nodes : List Instruction} {plan : DecodedPlan} {term : Usize → Pat}
    (order : Postorder nodes) (targets : CallTargetsAt nodes) (reads : DecodesTape plan term nodes)
    (size : plan.nodes.size = nodes.length) : plan.ReferencesClosed := by
  intro pc instruction found
  have inside : pc < plan.nodes.size := (Array.getElem?_eq_some_iff.mp found).1
  have atRaw : pc < nodes.length := size ▸ inside
  have loaded := List.getElem?_eq_getElem atRaw
  have exactCode := Option.some.inj (found.symm.trans (reads _ _ loaded))
  subst instruction
  have structural := order pc nodes[pc] loaded
  generalize codeAt : nodes[pc] = code at loaded structural ⊢
  cases code with
  | Empty | Unit | Equation _ _ | Domain _ => trivial
  | Call target left right => exact size.symm ▸ targets pc target left right loaded
  | Choice left right | Both left right =>
    exact ⟨structural.1.trans inside, structural.2.trans inside⟩
  | Hide count body => exact structural.trans inside

theorem decodePlan_referencesClosed {nodes : alloc.vec.Vec Instruction} (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (sorts : Sorts)
    (ordered : Postorder nodes.val) (targets : CallTargetsAt nodes.val) :
    (GraphProgramDriver.decodePlan nodes root roots term sorts).ReferencesClosed := by
  apply referencesClosed_of_native ordered targets (term := term)
  · intro pc instruction found
    rw [GraphProgramDriver.decodePlan_read, found]
    rfl
  · simp [GraphProgramDriver.decodePlan]

end RwLogVerified.GraphLowering
