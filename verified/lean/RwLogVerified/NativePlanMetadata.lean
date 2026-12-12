import RwLogVerified.NativePlanBridge
import RwLogVerified.RuntimeSourceMetadata
import RwlogEngine.Entry

open Aeneas Aeneas.Std Result ControlFlow RwLog RwLog.Runtime rwlog_native_graph
open Aeneas.Std.alloc.vec (Vec)

namespace RwLogVerified.NativePlanMetadata

open RuntimeMetadata (RawNode Previous Cells FullReadout KeyCertified groundName)
open GroundSummary (GroundAt)
open rwlog_engine (returnedBind)

/-- The two actual passes check local indices against their built prefix.
    The anchored pass also reads each named target in the complete first pass. -/
private def OperandsAt (terms : Slice RawNode) (prefixLength : Nat) (previous : Previous) :
    plan.Instruction → Prop
  | .Equation left right => left.val < terms.val.length ∧ right.val < terms.val.length
  | .Choice left right | .Both left right => left.val < prefixLength ∧ right.val < prefixLength
  | .Hide _ body => body.val < prefixLength
  | .Call target _ _ => ∀ earlier, previous = some earlier → target.val < earlier.val.length
  | _ => True

private theorem in_bounds_of_read {T : Type} {values : Slice T} {pc : Usize} {value : T}
    (ran : Slice.index_usize values pc = .ok value) : pc.val < values.val.length := by
  by_contra absent
  simp [Slice.index_usize, absent] at ran

private theorem operands_of_instruction {terms : Slice RawNode} {slots : Slice demand.Slots}
    {facts : Slice (Option demand.GroundKey)} {previous : Previous} {code : plan.Instruction}
    {summary : Option demand.GroundKey}
    (ran : plan.mandatory_instruction code terms slots facts previous = .ok summary) :
    OperandsAt terms facts.val.length previous code := by
  cases code with
  | Empty | Unit | Domain => trivial
  | Equation left right =>
    unfold plan.mandatory_instruction at ran
    obtain ⟨_, readLeft, afterLeft⟩ := returnedBind ran
    obtain ⟨_, _, next⟩ := returnedBind afterLeft
    obtain ⟨_, readRight, _⟩ := returnedBind next
    exact ⟨in_bounds_of_read readLeft, in_bounds_of_read readRight⟩
  | Choice left right | Both left right =>
    unfold plan.mandatory_instruction at ran
    obtain ⟨_, readLeft, afterLeft⟩ := returnedBind ran
    obtain ⟨_, readRight, _⟩ := returnedBind afterLeft
    exact ⟨in_bounds_of_read readLeft, in_bounds_of_read readRight⟩
  | Hide count body =>
    unfold plan.mandatory_instruction at ran
    obtain ⟨_, read, _⟩ := returnedBind ran
    exact in_bounds_of_read read
  | Call target left right =>
    intro prior earlier
    subst previous
    unfold plan.mandatory_instruction at ran
    obtain ⟨_, read, _⟩ := returnedBind ran
    exact in_bounds_of_read read

private theorem pass_loop_returned (terms : Slice RawNode) (nodes : Slice plan.Instruction)
    (slots : Slice demand.Slots) (previous : Previous) (facts finished : Cells) (pc : Usize)
    (built : facts.val.length = pc.val) (ready : pc.val ≤ nodes.val.length)
    (ran : plan.mandatory_pass_loop terms nodes slots previous facts pc = .ok finished) :
    finished.val.length = nodes.val.length ∧
      ∀ i code, pc.val ≤ i → nodes.val[i]? = some code → OperandsAt terms i previous code := by
  unfold plan.mandatory_pass_loop loop at ran
  obtain ⟨out, stepRan, tailRan⟩ := returnedBind ran
  unfold plan.mandatory_pass_loop.body at stepRan
  dsimp only at stepRan
  split at stepRan
  · rename_i present
    have inside : pc.val < nodes.val.length := by scalar_tac
    obtain ⟨code, read, next⟩ := returnedBind stepRan
    obtain ⟨inferred, checked, next⟩ := returnedBind next
    obtain ⟨emitted, wrote, next⟩ := returnedBind next
    obtain ⟨nextPc, increased, same⟩ := returnedBind next
    have whereAt := Slice.index_usize_spec nodes pc inside
    rw [read, WP.spec_ok] at whereAt
    have known : nodes.val[pc.val]? = some code := by rw [List.getElem?_eq_getElem inside, whereAt]
    have safe := operands_of_instruction checked
    have safeHere : OperandsAt terms pc.val previous code := by simpa only [Vec.deref, Slice.from_val, built] using safe
    have add := Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac)
    rw [increased, WP.spec_ok] at add
    have advance : nextPc.val = pc.val + 1 := by scalar_tac
    have push := Vec.push_spec facts inferred (by scalar_tac)
    rw [wrote, WP.spec_ok] at push
    have emittedSize : emitted.val.length = nextPc.val := by
      rw [push, List.length_append, List.length_singleton, built, advance]
    have same := Result.ok_injective same
    subst out
    have later := pass_loop_returned terms nodes slots previous emitted finished nextPc emittedSize (by omega) tailRan
    refine ⟨later.1, ?_⟩
    intro i instruction afterI stored
    by_cases here : i = pc.val
    · subst i
      obtain rfl := Option.some.inj (stored.symm.trans known)
      exact safeHere
    · exact later.2 i instruction (by omega) stored
  · rename_i absent
    have ended : pc.val = nodes.val.length := by scalar_tac
    have same := Result.ok_injective stepRan
    subst out
    have final := Result.ok_injective tailRan
    subst finished
    refine ⟨built.trans ended, ?_⟩
    intro i instruction afterI stored
    have inside := (List.getElem?_eq_some_iff.mp stored).1
    omega
termination_by nodes.val.length - pc.val

decreasing_by omega

private theorem pass_returned (terms : Slice RawNode) (nodes : Slice plan.Instruction)
    (slots : Slice demand.Slots) (previous : Previous) (finished : Cells)
    (ran : plan.mandatory_pass terms nodes slots previous = .ok finished) :
    finished.val.length = nodes.val.length ∧
      ∀ i code, nodes.val[i]? = some code → OperandsAt terms i previous code := by
  have actual := pass_loop_returned terms nodes slots previous (Vec.with_capacity _ nodes.len) finished 0#usize
    (by simp [Vec.with_capacity]) (by scalar_tac) ran
  exact ⟨actual.1, fun i code stored => actual.2 i code (by scalar_tac) stored⟩

/-- Success of the actual metadata operation certifies the exact physical
    index reads required by its rules, including call targets in the first pass. -/
theorem source_metadata_bounds (terms : Slice RawNode) (nodes : Slice plan.Instruction)
    (slots : Vec demand.Slots) (summaries : Cells)
    (ran : plan.source_metadata terms nodes = .ok (slots, summaries)) :
    ∀ i (code : plan.Instruction), nodes.val[i]? = some code →
      match code with
      | .Equation left right => left.val < terms.val.length ∧ right.val < terms.val.length
      | .Choice left right | .Both left right => left.val < i ∧ right.val < i
      | .Hide _ body => body.val < i
      | .Call target _ _ => target.val < nodes.val.length
      | _ => True := by
  unfold plan.source_metadata at ran
  obtain ⟨builtSlots, _, next⟩ := returnedBind ran
  obtain ⟨builtSummaries, read, finished⟩ := returnedBind next
  obtain ⟨sameSlots, sameSummaries⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst builtSlots builtSummaries
  unfold plan.mandatory_metadata at read
  obtain ⟨firstPass, firstRun, secondRun⟩ := returnedBind read
  have first := pass_returned terms nodes slots.deref none firstPass firstRun
  have second := pass_returned terms nodes slots.deref (some firstPass.deref) summaries secondRun
  intro i instruction stored
  have checked := second.2 i instruction stored
  cases instruction with
  | Call target left right =>
    have earlier := checked firstPass.deref rfl
    simpa only [Vec.deref, Slice.from_val, first.1] using earlier
  | _ => exact checked

/-- The final compiled plan's actual metadata is certified at its physical tape
    addresses, including instructions appended by initial completion setup. -/
theorem of_compile_frame {program : source.SourceProgram} {query : source.Expr} {result : plan.Plan}
    (frame : NativePlanBridge.CompileFrame program query result)
    (sorts : Sorts) (pattern : Nat → Pat) (symbol : Nat → Sym)
    (ordered : RuntimeMetadata.OrderedArena result.arena.nodes.deref pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), result.arena.nodes.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (canonical : RuntimeMetadata.GroundIndexes result.arena.nodes.deref symbol)
    (absent : ∀ index, result.arena.nodes.val.length ≤ index → pattern index = .var 0) :
    FullReadout (KeyCertified (frame.finalPlan (fun id => pattern id.val) sorts) (groundName pattern)
      (fun id => GroundAt (pattern id.val) (groundName pattern id)))
      result.nodes.deref result.mandatory.val := by
  obtain ⟨slots, built⟩ := frame.metadata
  let decoded := frame.finalPlan (fun id => pattern id.val) sorts
  have tape : RuntimeMetadata.SourceTape decoded pattern result.arena.nodes.deref result.nodes.deref := by
    constructor
    · intro pc code found
      have read : result.nodes.val[pc]? = some code := by
        simpa only [Vec.deref, Slice.from_val] using found
      unfold decoded NativePlanBridge.CompileFrame.finalPlan
      rw [GraphProgramDriver.decodePlan_read, read, Option.map_some]
      cases code <;> rfl
    · exact source_metadata_bounds _ _ slots result.mandatory built
  have verified := RuntimeMetadata.source_metadata_spec decoded pattern symbol result.arena.nodes.deref
    result.nodes.deref tape ordered (by simpa only [Vec.deref, Slice.from_val] using spellings) canonical
    (by simpa only [Vec.deref, Slice.from_val] using absent)
  rw [built, WP.spec_ok] at verified
  exact verified.2

end RwLogVerified.NativePlanMetadata
