import RwLogVerified.GraphLowering
import RwLog.Runtime.OpenCalls
import Mathlib.Data.List.Induction

/-! The native completion cut appends ordinary graph instructions. Their
semantics are independent of the stage of external calls. -/

namespace RwLogVerified.GraphOpenCalls

open Aeneas Aeneas.Std Result rwlog_native_graph RwLog RwLog.Optimized RwLog.Runtime
open GraphLowering (DecodesTape)
open RwLog.Runtime.OpenCalls (possible_choice possible_both possible_hide)

abbrev Instruction := plan.Instruction
abbrev Builder := open_calls.Builder

def tape (original : List Instruction) (state : Builder) : List Instruction :=
  original ++ state.cut.instructions.val

def LeafInstruction : Instruction → Prop
  | .Empty | .Unit | .Equation _ _ | .Domain _ => True
  | _ => False

/-- A finite producer uses only non-call instructions whose operands precede
their parent. The address is therefore a rank for all reachable dependencies. -/
inductive FiniteAt (nodes : List Instruction) : Nat → Prop where
  | leaf {pc : Nat} {code : Instruction} (read : nodes[pc]? = some code)
      (terminal : LeafInstruction code) : FiniteAt nodes pc
  | choice {pc : Nat} {left right : Usize} (read : nodes[pc]? = some (.Choice left right))
      (leftPrior : left.val < pc) (rightPrior : right.val < pc)
      (first : FiniteAt nodes left.val) (second : FiniteAt nodes right.val) : FiniteAt nodes pc
  | both {pc : Nat} {left right : Usize} (read : nodes[pc]? = some (.Both left right))
      (leftPrior : left.val < pc) (rightPrior : right.val < pc)
      (first : FiniteAt nodes left.val) (second : FiniteAt nodes right.val) : FiniteAt nodes pc
  | hide {pc : Nat} {count body : Usize} (read : nodes[pc]? = some (.Hide count body))
      (bodyPrior : body.val < pc) (inside : FiniteAt nodes body.val) : FiniteAt nodes pc

theorem FiniteAt.in_bounds {nodes : List Instruction} {pc : Nat} (finite : FiniteAt nodes pc) :
    pc < nodes.length := by
  cases finite with
  | leaf read _ | choice read _ _ _ _ | both read _ _ _ _ | hide read _ _ =>
    exact (List.getElem?_eq_some_iff.mp read).1

theorem FiniteAt.extend {before after : List Instruction} {pc : Nat}
    (finite : FiniteAt before pc) (keeps : before <+: after) : FiniteAt after pc := by
  have retained {index : Nat} {code : Instruction} (read : before[index]? = some code) :
      after[index]? = some code := by
    obtain ⟨extra, rfl⟩ := keeps
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1, read]
  induction finite with
  | leaf read terminal => exact .leaf (retained read) terminal
  | choice read l r _ _ first second => exact .choice (retained read) l r first second
  | both read l r _ _ first second => exact .both (retained read) l r first second
  | hide read prior _ inside => exact .hide (retained read) prior inside

structure At (term : Usize → Pat) (M : Interp) (nodes : List Instruction) (pc : Usize)
    (meaning : Assignment → Prop) : Prop where
  finite : FiniteAt nodes pc.val
  exact_at : ∀ plan, DecodesTape plan term nodes → ∀ depth σ,
    plan.DerivesWithin M depth pc.val σ ↔ meaning σ

instance {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    {meaning : Assignment → Prop} : CoeFun (At term M nodes pc meaning) (fun _ =>
      ∀ plan, DecodesTape plan term nodes → ∀ depth σ, plan.DerivesWithin M depth pc.val σ ↔ meaning σ) where
  coe := At.exact_at

theorem At.extend {term : Usize → Pat} {M : Interp} {old next : List Instruction}
    {pc : Usize} {meaning : Assignment → Prop} (atAddress : At term M old pc meaning)
    (keepsTape : old <+: next) : At term M next pc meaning := by
  refine ⟨atAddress.finite.extend keepsTape, ?_⟩
  intro plan reads
  apply atAddress.exact_at plan
  intro i instruction stored
  obtain ⟨extra, rfl⟩ := keepsTape
  exact reads i instruction ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1).trans stored)

theorem At.congr {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    {first second : Assignment → Prop} (atAddress : At term M nodes pc first)
    (same : ∀ σ, first σ ↔ second σ) : At term M nodes pc second :=
  ⟨atAddress.finite, fun plan reads depth σ => (atAddress plan reads depth σ).trans (same σ)⟩

theorem empty_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    (stored : nodes[pc.val]? = some .Empty) : At term M nodes pc (fun _ => False) := by
  refine ⟨.leaf stored trivial, ?_⟩
  intro plan reads depth σ
  have empty := reads _ _ stored
  exact ⟨fun seen => by cases seen <;> simp_all [GraphLowering.decodeInstruction], False.elim⟩

theorem unit_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    (stored : nodes[pc.val]? = some .Unit) : At term M nodes pc (fun _ => True) :=
  ⟨.leaf stored trivial, fun _plan reads _ _ => ⟨fun _ => trivial, fun _ => .unit (reads _ _ stored)⟩⟩

private theorem choice_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc left right : Usize}
    {lhs rhs : Assignment → Prop} (stored : nodes[pc.val]? = some (.Choice left right))
    (leftPrior : left.val < pc.val) (rightPrior : right.val < pc.val)
    (first : At term M nodes left lhs) (second : At term M nodes right rhs) :
    At term M nodes pc (fun σ => lhs σ ∨ rhs σ) := by
  refine ⟨.choice stored leftPrior rightPrior first.finite second.finite, ?_⟩
  intro plan reads depth σ
  have instruction := reads _ _ stored
  constructor
  · intro actual
    cases actual with
    | choiceLeft read found =>
      cases Option.some.inj (instruction.symm.trans read)
      exact .inl ((first plan reads depth σ).mp found)
    | choiceRight read found =>
      cases Option.some.inj (instruction.symm.trans read)
      exact .inr ((second plan reads depth σ).mp found)
    | _ => simp_all [GraphLowering.decodeInstruction]
  · rintro (found | found)
    · exact .choiceLeft instruction ((first plan reads depth σ).mpr found)
    · exact .choiceRight instruction ((second plan reads depth σ).mpr found)

private theorem both_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc left right : Usize}
    {lhs rhs : Assignment → Prop} (stored : nodes[pc.val]? = some (.Both left right))
    (leftPrior : left.val < pc.val) (rightPrior : right.val < pc.val)
    (first : At term M nodes left lhs) (second : At term M nodes right rhs) :
    At term M nodes pc (fun σ => lhs σ ∧ rhs σ) := by
  refine ⟨.both stored leftPrior rightPrior first.finite second.finite, ?_⟩
  intro plan reads depth σ
  have instruction := reads _ _ stored
  constructor
  · intro actual
    cases actual with
    | both read leftFound rightFound =>
      cases Option.some.inj (instruction.symm.trans read)
      exact ⟨(first plan reads depth σ).mp leftFound, (second plan reads depth σ).mp rightFound⟩
    | _ => simp_all [GraphLowering.decodeInstruction]
  · rintro ⟨leftFound, rightFound⟩
    exact .both instruction ((first plan reads depth σ).mpr leftFound) ((second plan reads depth σ).mpr rightFound)

private theorem hide_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc count body : Usize}
    {child : Assignment → Prop} (stored : nodes[pc.val]? = some (.Hide count body))
    (bodyPrior : body.val < pc.val)
    (inside : At term M nodes body child) :
    At term M nodes pc (fun σ => ∃ localValues : Fin count.val → GTerm, child (σ.enter localValues)) := by
  refine ⟨.hide stored bodyPrior inside.finite, ?_⟩
  intro plan reads depth σ
  have instruction := reads _ _ stored
  constructor
  · intro actual
    cases actual with
    | hide read found =>
      cases Option.some.inj (instruction.symm.trans read)
      exact ⟨_, (inside plan reads depth _).mp found⟩
    | _ => simp_all [GraphLowering.decodeInstruction]
  · rintro ⟨localValues, found⟩
    exact .hide (χ := localValues) instruction ((inside plan reads depth _).mpr found)

structure Emitted (before : Builder) (instruction : Instruction) (address : Usize) (after : Builder) : Prop where
  base : after.base = before.base
  atEnd : address.val = before.base.val + before.cut.instructions.val.length
  instructions : after.cut.instructions.val = before.cut.instructions.val ++ [instruction]

theorem emit_spec (builder : Builder) (instruction : Instruction)
    (room : builder.base.val + builder.cut.instructions.val.length < Usize.max) :
    open_calls.Builder.emit builder instruction ⦃ (address, after) =>
      Emitted builder instruction address after ∧ after.cut.join_origins = builder.cut.join_origins ∧
        after.cut.probes = builder.cut.probes ⦄ := by
  unfold open_calls.Builder.emit
  step with Usize.add_spec (x := builder.base) (y := builder.cut.instructions.len) (by scalar_tac) as ⟨address, index⟩
  step with alloc.vec.Vec.push_spec builder.cut.instructions instruction (by omega) as ⟨instructions, appended⟩
  exact ⟨rfl, by simpa using index, appended⟩

private theorem Emitted.at_tape {original : List Instruction} {builder after : Builder}
    {instruction : Instruction} {address : Usize} (emits : Emitted builder instruction address after)
    (base : builder.base.val = original.length) :
    tape original builder <+: tape original after ∧ (tape original after)[address.val]? = some instruction := by
  have grown : tape original after = tape original builder ++ [instruction] := by
    simp [tape, emits.instructions, List.append_assoc]
  have atEnd : address.val = (tape original builder).length := by simp [tape, emits.atEnd, base]
  rw [grown, atEnd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact ⟨⟨[instruction], rfl⟩, rfl⟩

private theorem Emitted.earlier_of_finite {original : List Instruction} {before after : Builder}
    {code : Instruction} {address : Usize} {pc : Nat} (emits : Emitted before code address after)
    (base : before.base.val = original.length) (finite : FiniteAt (tape original before) pc) :
    pc < address.val := by
  rw [emits.atEnd, base, ← List.length_append]
  exact finite.in_bounds

/-- Generated suffixes have backward structural operands. A call
instruction in the resulting tape was already in the input tape. -/
structure ReferenceGrowth (before after : List Instruction) : Prop where
  ordered : GraphLowering.Postorder before → GraphLowering.Postorder after
  calls : GraphLowering.CallsBefore before after

theorem ReferenceGrowth.refl (nodes : List Instruction) : ReferenceGrowth nodes nodes :=
  ⟨id, GraphLowering.CallsBefore.refl nodes⟩

theorem ReferenceGrowth.trans {before middle after : List Instruction}
    (first : ReferenceGrowth before middle) (last : ReferenceGrowth middle after) :
    ReferenceGrowth before after := ⟨fun ordered => last.ordered (first.ordered ordered), first.calls.trans last.calls⟩

theorem ReferenceGrowth.snoc {before middle after : List Instruction} {code : Instruction}
    (initial : ReferenceGrowth before middle) (read : after = middle ++ [code])
    (operands : GraphLowering.OperandsBefore middle.length code)
    (ordinary : ∀ target left right, code ≠ .Call target left right) : ReferenceGrowth before after :=
  ⟨fun ordered => (initial.ordered ordered).snoc read operands, initial.calls.snoc read ordinary⟩

theorem ReferenceGrowth.targets {before after : List Instruction} (growth : ReferenceGrowth before after)
    (kept : before <+: after) (targets : GraphLowering.CallTargetsAt before) : GraphLowering.CallTargetsAt after :=
  fun pc target left right stored => (targets pc target left right (growth.calls pc target left right stored)).trans_le kept.length_le

private theorem Emitted.references {original : List Instruction} {before after : Builder} {code : Instruction}
    {address : Usize} (emitted : Emitted before code address after)
    (base : before.base.val = original.length) (operands : GraphLowering.OperandsBefore address.val code)
    (ordinary : ∀ target left right, code ≠ .Call target left right) :
    ReferenceGrowth (tape original before) (tape original after) := by
  have written : tape original after = tape original before ++ [code] := by
    simp [tape, emitted.instructions, List.append_assoc]
  have atEnd : address.val = (tape original before).length := by simp [tape, base, emitted.atEnd]
  exact (ReferenceGrowth.refl _).snoc written (atEnd ▸ operands) ordinary

structure Grows (before after : Builder) (bound : Nat) : Prop where
  base : after.base = before.base
  keepsTape : before.cut.instructions.val <+: after.cut.instructions.val
  instructions : after.cut.instructions.val.length ≤ before.cut.instructions.val.length + bound
  origins : after.cut.join_origins.val.length ≤ before.cut.join_origins.val.length + bound
  probes : after.cut.probes = before.cut.probes
  references : ∀ original, before.base.val = original.length →
    ReferenceGrowth (tape original before) (tape original after)

private theorem Grows.same (state : Builder) (bound : Nat) : Grows state state bound :=
  ⟨rfl, ⟨[], List.append_nil _⟩, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, fun _ _ => .refl _⟩

private theorem Grows.tape_prefix {original : List Instruction} {before after : Builder} {bound : Nat}
    (grown : Grows before after bound) : tape original before <+: tape original after := by
  obtain ⟨added, written⟩ := grown.keepsTape
  exact ⟨added, by simp only [tape, List.append_assoc, written]⟩

private theorem Grows.trans {first middle last : Builder} {a b : Nat}
    (firstStep : Grows first middle a) (secondStep : Grows middle last b) : Grows first last (a + b) := by
  refine ⟨secondStep.base.trans firstStep.base, firstStep.keepsTape.trans secondStep.keepsTape,
    ?_, ?_, secondStep.probes.trans firstStep.probes, ?_⟩
  · have before := firstStep.instructions
    have after := secondStep.instructions
    omega
  · have before := firstStep.origins
    have after := secondStep.origins
    omega
  · intro original base
    exact (firstStep.references original base).trans
      (secondStep.references original ((congrArg UScalar.val firstStep.base).trans base))

private theorem Grows.le {first last : Builder} {a b : Nat} (grown : Grows first last a) (enough : a ≤ b) :
    Grows first last b := ⟨grown.base, grown.keepsTape, grown.instructions.trans (Nat.add_le_add_left enough _),
      grown.origins.trans (Nat.add_le_add_left enough _), grown.probes, grown.references⟩

private theorem empty_here {original : List Instruction} {term : Usize → Pat} {M : Interp}
    (known : At term M original open_calls.EMPTY (fun _ => False)) (builder : Builder) :
    At term M (tape original builder) open_calls.EMPTY (fun _ => False) :=
  known.extend ⟨_, rfl⟩

theorem choice_spec {original : List Instruction} {term : Usize → Pat} {M : Interp}
    (builder : Builder) (left right : Usize) (lhs rhs : Assignment → Prop)
    (base : builder.base.val = original.length)
    (room : builder.base.val + builder.cut.instructions.val.length < Usize.max)
    (empty : At term M original open_calls.EMPTY (fun _ => False))
    (lvalue : At term M (tape original builder) left lhs) (rvalue : At term M (tape original builder) right rhs) :
    open_calls.Builder.choice builder left right ⦃ (address, after) =>
      Grows builder after 1 ∧ At term M (tape original after) address (fun σ => lhs σ ∨ rhs σ) ⦄ := by
  unfold open_calls.Builder.choice
  by_cases lzero : left = open_calls.EMPTY
  · rw [ite_eq_left lzero, WP.spec_ok]
    refine ⟨Grows.same _ _, rvalue.finite, fun plan reads depth σ => ?_⟩
    rw [← lvalue plan reads depth σ, lzero, empty_here empty builder plan reads depth σ, false_or]
    exact rvalue plan reads depth σ
  · rw [ite_eq_right lzero]
    by_cases same : left = right
    · rw [ite_eq_left same, WP.spec_ok]
      refine ⟨Grows.same _ _, rvalue.finite, fun plan reads depth σ => ?_⟩
      rw [← lvalue plan reads depth σ, same, ← rvalue plan reads depth σ, or_self]
    · rw [ite_eq_right same]
      by_cases rzero : right = open_calls.EMPTY
      · rw [ite_eq_left rzero, WP.spec_ok]
        refine ⟨Grows.same _ _, lvalue.finite, fun plan reads depth σ => ?_⟩
        rw [← rvalue plan reads depth σ, rzero, empty_here empty builder plan reads depth σ, or_false]
        exact lvalue plan reads depth σ
      · rw [ite_eq_right rzero]
        apply WP.spec_mono (emit_spec builder (.Choice left right) room)
        rintro ⟨address, after⟩ ⟨written, origins, probes⟩
        have ⟨previous, stored⟩ := written.at_tape base
        have l := written.earlier_of_finite base lvalue.finite
        have r := written.earlier_of_finite base rvalue.finite
        exact ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions], by simp [origins],
          probes, fun original prior => written.references prior ⟨l, r⟩ (by nofun)⟩,
          choice_at stored l r (lvalue.extend previous) (rvalue.extend previous)⟩

theorem both_spec {original : List Instruction} {term : Usize → Pat} {M : Interp}
    (builder : Builder) (origin left right : Usize) (lhs rhs : Assignment → Prop)
    (base : builder.base.val = original.length)
    (room : builder.base.val + builder.cut.instructions.val.length < Usize.max)
    (originRoom : builder.cut.join_origins.val.length < Usize.max)
    (empty : At term M original open_calls.EMPTY (fun _ => False))
    (lvalue : At term M (tape original builder) left lhs) (rvalue : At term M (tape original builder) right rhs) :
    open_calls.Builder.both builder origin left right ⦃ (address, after) =>
      Grows builder after 1 ∧ At term M (tape original after) address (fun σ => lhs σ ∧ rhs σ) ⦄ := by
  unfold open_calls.Builder.both
  by_cases lzero : left = open_calls.EMPTY
  · rw [ite_eq_left lzero, WP.spec_ok]
    refine ⟨Grows.same _ _, (empty_here empty builder).finite, fun plan reads depth σ => ?_⟩
    rw [← lvalue plan reads depth σ, lzero, empty_here empty builder plan reads depth σ, false_and]
  · rw [ite_eq_right lzero]
    by_cases rzero : right = open_calls.EMPTY
    · rw [ite_eq_left rzero, WP.spec_ok]
      refine ⟨Grows.same _ _, (empty_here empty builder).finite, fun plan reads depth σ => ?_⟩
      rw [← rvalue plan reads depth σ, rzero, empty_here empty builder plan reads depth σ, and_false]
    · rw [ite_eq_right rzero]
      step with emit_spec builder (.Both left right) room as ⟨address, after, written, origins, probes⟩
      step with alloc.vec.Vec.push_spec after.cut.join_origins (address, origin) (by rwa [origins])
        as ⟨indexed, appended⟩
      have ⟨previous, stored⟩ := written.at_tape base
      have l := written.earlier_of_finite base lvalue.finite
      have r := written.earlier_of_finite base rvalue.finite
      exact ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions],
        by simp [appended, origins], probes, fun original prior => written.references prior ⟨l, r⟩ (by nofun)⟩,
        both_at stored l r (lvalue.extend previous) (rvalue.extend previous)⟩

theorem hide_spec {original : List Instruction} {term : Usize → Pat} {M : Interp}
    (builder : Builder) (count body : Usize) (child : Assignment → Prop)
    (base : builder.base.val = original.length)
    (room : builder.base.val + builder.cut.instructions.val.length < Usize.max)
    (empty : At term M original open_calls.EMPTY (fun _ => False))
    (bvalue : At term M (tape original builder) body child) :
    open_calls.Builder.hide builder count body ⦃ (address, after) => Grows builder after 1 ∧
      At term M (tape original after) address (fun σ => ∃ values : Fin count.val → GTerm, child (σ.enter values)) ⦄ := by
  unfold open_calls.Builder.hide
  by_cases zero : body = open_calls.EMPTY
  · rw [ite_eq_left zero, WP.spec_ok]
    refine ⟨Grows.same _ _, (empty_here empty builder).finite, fun plan reads depth σ => ?_⟩
    have refuted (τ : Assignment) : ¬ child τ := by
      rw [← bvalue plan reads depth τ, zero, empty_here empty builder plan reads depth τ]
      simp
    rw [empty_here empty builder plan reads depth σ]
    exact ⟨False.elim, fun ⟨values, found⟩ => refuted (σ.enter values) found⟩
  · rw [ite_eq_right zero]
    apply WP.spec_mono (emit_spec builder (.Hide count body) room)
    rintro ⟨address, after⟩ ⟨written, origins, probes⟩
    have ⟨previous, stored⟩ := written.at_tape base
    have bodyPrior := written.earlier_of_finite base bvalue.finite
    exact ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions], by simp [origins], probes,
      fun original prior => written.references prior bodyPrior (by nofun)⟩,
      hide_at stored bodyPrior (bvalue.extend previous)⟩

structure SplitAt (term : Usize → Pat) (M : Interp) (nodes : List Instruction)
    (graph : Graph) (partition : open_calls.Split) : Prop where
  all : At term M nodes partition.all (graph.holds M ⊤)
  withoutCalls : At term M nodes partition.without_calls (graph.holds M ⊥)
  withCall : At term M nodes partition.with_call (OpenCalls.Possible M graph)

theorem SplitAt.extend {term : Usize → Pat} {M : Interp} {old next : List Instruction}
    {graph : Graph} {partition : open_calls.Split} (known : SplitAt term M old graph partition)
    (kept : old <+: next) : SplitAt term M next graph partition :=
  ⟨known.all.extend kept, known.withoutCalls.extend kept, known.withCall.extend kept⟩

inductive Terminal (term : Usize → Pat) : Instruction → Graph → Prop where
  | empty : Terminal term .Empty .empty
  | unit : Terminal term .Unit .unit
  | equation (left right : Usize) : Terminal term (.Equation left right) (.equation (term left) (term right))
  | domain (constraint : Usize) : Terminal term (.Domain constraint) (.domain (term constraint))

private theorem terminal_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    {code : Instruction} {graph : Graph} (shape : Terminal term code graph)
    (stored : nodes[pc.val]? = some code) : At term M nodes pc (graph.holds M ⊥) := by
  cases shape with
  | empty => exact empty_at stored
  | unit => exact unit_at stored
  | equation left right =>
    refine ⟨.leaf stored trivial, ?_⟩
    intro plan reads depth σ
    have instruction := reads _ _ stored
    constructor
    · intro actual
      cases actual with
      | equation read matched =>
        cases Option.some.inj (instruction.symm.trans read)
        exact matched
      | _ => simp_all [GraphLowering.decodeInstruction]
    · exact fun matched => .equation instruction matched
  | domain guard =>
    refine ⟨.leaf stored trivial, ?_⟩
    intro plan reads depth σ
    have instruction := reads _ _ stored
    constructor
    · intro actual
      cases actual with
      | domain read accepted =>
        cases Option.some.inj (instruction.symm.trans read)
        exact accepted
      | _ => simp_all [GraphLowering.decodeInstruction]
    · exact fun accepted => .domain instruction accepted

private theorem appended_instruction {nodes next : List Instruction} {instruction : Instruction} {address : Usize}
    (atEnd : address.val = nodes.length) (appended : next = nodes ++ [instruction]) :
    nodes <+: next ∧ next[address.val]? = some instruction := by
  rw [appended, atEnd]
  exact ⟨⟨[instruction], rfl⟩, List.getElem?_concat_length⟩

/-- Logical shape of a callee graft in the caller's scope. -/
def callScope (left right : Nat) (body : Graph) : Graph :=
  .hide 2 (.both (.both (.equation (.var 0) (.var (left + 2))) (.equation (.var 1) (.var (right + 2)))) body)

structure LinksPorts (before after : List Instruction) (root body innerLeft outerLeft innerRight outerRight : Usize) : Prop where
  keeps : before <+: after
  size : after.length = before.length + 5
  layout : ∃ first second ports joined : Usize,
    after[first.val]? = some (.Equation innerLeft outerLeft) ∧
    after[second.val]? = some (.Equation innerRight outerRight) ∧
    after[ports.val]? = some (.Both first second) ∧ after[joined.val]? = some (.Both ports body) ∧
    after[root.val]? = some (.Hide 2#usize joined) ∧
    first.val < ports.val ∧ second.val < ports.val ∧ ports.val < joined.val ∧
    before.length ≤ joined.val ∧ joined.val < root.val
  references : body.val < before.length → ReferenceGrowth before after

/-- The live scope linker keeps a callee's two endpoint variables local and
connects them to the original caller slots, including coincident endpoints. -/
theorem link_spec (nodes : alloc.vec.Vec Instruction) (innerLeft outerLeft innerRight outerRight body : Usize)
    (room : nodes.val.length + 5 ≤ Usize.max) :
    cut_scope.link nodes innerLeft outerLeft innerRight outerRight body ⦃ (root, linked) =>
      LinksPorts nodes.val linked.val root body innerLeft outerLeft innerRight outerRight ⦄ := by
  unfold cut_scope.link
  step with GraphLowering.emit_spec nodes (.Equation innerLeft outerLeft) (by omega)
    as ⟨first, one, atFirst, appendFirst⟩
  have firstRead := appended_instruction atFirst appendFirst
  have oneSize : one.val.length = nodes.val.length + 1 := by simp [appendFirst]
  step with GraphLowering.emit_spec one (.Equation innerRight outerRight) (by omega)
    as ⟨second, two, atSecond, appendSecond⟩
  have secondRead := appended_instruction atSecond appendSecond
  have twoSize : two.val.length = one.val.length + 1 := by simp [appendSecond]
  step with GraphLowering.emit_spec two (.Both first second) (by omega) as ⟨pair, three, atPair, appendPair⟩
  have pairRead := appended_instruction atPair appendPair
  have threeSize : three.val.length = two.val.length + 1 := by simp [appendPair]
  step with GraphLowering.emit_spec three (.Both pair body) (by omega) as ⟨inside, four, atInside, appendInside⟩
  have insideRead := appended_instruction atInside appendInside
  have fourSize : four.val.length = three.val.length + 1 := by simp [appendInside]
  step with GraphLowering.emit_spec four (.Hide 2#usize inside) (by omega) as ⟨root, linked, atRoot, appendRoot⟩
  have rootRead := appended_instruction atRoot appendRoot
  have keepsThree := insideRead.1.trans rootRead.1
  have keepsTwo := pairRead.1.trans keepsThree
  have keepsOne := secondRead.1.trans keepsTwo
  have retained {before : List Instruction} (kept : before <+: linked.val) {pc : Usize} {code : Instruction}
      (stored : before[pc.val]? = some code) : linked.val[pc.val]? = some code := by
    obtain ⟨tail, written⟩ := kept
    rw [← written, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
  have finalSize : linked.val.length = four.val.length + 1 := by simp [appendRoot]
  refine ⟨firstRead.1.trans keepsOne, by omega, ⟨first, second, pair, inside,
    retained keepsOne firstRead.2, retained keepsTwo secondRead.2, retained keepsThree pairRead.2,
    retained rootRead.1 insideRead.2, rootRead.2, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  intro bodyPrior
  have firstGrew := (ReferenceGrowth.refl _).snoc appendFirst trivial (by nofun)
  have secondGrew := firstGrew.snoc appendSecond trivial (by nofun)
  have portsGrew := secondGrew.snoc appendPair
    (show first.val < two.val.length ∧ second.val < two.val.length from ⟨by omega, by omega⟩) (by nofun)
  have bodyGrew := portsGrew.snoc appendInside
    (show pair.val < three.val.length ∧ body.val < three.val.length from ⟨by omega, by omega⟩) (by nofun)
  exact bodyGrew.snoc appendRoot (show inside.val < four.val.length from by omega) (by nofun)

def throughPorts (left right : Nat) (meaning : Assignment → Prop) (σ : Assignment) : Prop :=
  ∃ χ : Fin 2 → GTerm, (σ.enter χ) 0 = σ left ∧ (σ.enter χ) 1 = σ right ∧ meaning (σ.enter χ)

theorem LinksPorts.meaning {before after : List Instruction} {root body innerLeft outerLeft innerRight outerRight : Usize}
    (linked : LinksPorts before after root body innerLeft outerLeft innerRight outerRight)
    (term : Usize → Pat) (M : Interp) (left right : Nat) (meaning : Assignment → Prop)
    (ports : term innerLeft = .var 0 ∧ term outerLeft = .var (left + 2) ∧
      term innerRight = .var 1 ∧ term outerRight = .var (right + 2))
    (bodyAt : At term M before body meaning) : At term M after root (throughPorts left right meaning) := by
  obtain ⟨il, ol, ir, or⟩ := ports
  obtain ⟨first, second, pair, joined, lhs, rhs, bothPorts, bothBody, scope,
    firstPrior, secondPrior, portsPrior, bodyBound, joinedPrior⟩ := linked.layout
  have l := terminal_at (term := term) (M := M) (.equation innerLeft outerLeft) lhs
  have r := terminal_at (term := term) (M := M) (.equation innerRight outerRight) rhs
  have bodyPrior := bodyAt.finite.in_bounds.trans_le bodyBound
  have combined := both_at bothBody portsPrior bodyPrior
    (both_at bothPorts firstPrior secondPrior l r) (bodyAt.extend linked.keeps)
  apply (hide_at scope joinedPrior combined).congr
  intro σ
  simp only [Graph.holds, il, ol, ir, or, Term.bind, throughPorts]
  constructor
  · rintro ⟨χ, ⟨hl, hr⟩, inside⟩
    exact ⟨χ, hl, hr, inside⟩
  · rintro ⟨χ, hl, hr, inside⟩
    exact ⟨χ, ⟨hl, hr⟩, inside⟩

theorem LinksPorts.encoded {before after : List Instruction} {root body innerLeft outerLeft innerRight outerRight : Usize}
    (linked : LinksPorts before after root body innerLeft outerLeft innerRight outerRight)
    {term : Usize → Pat} {plan : DecodedPlan} {callee : Graph} {left right : Nat}
    (ports : term innerLeft = .var 0 ∧ term outerLeft = .var (left + 2) ∧
      term innerRight = .var 1 ∧ term outerRight = .var (right + 2))
    (reads : DecodesTape plan term after) (bodyAt : plan.Encoded body.val callee) :
    plan.Encoded root.val (callScope left right callee) := by
  obtain ⟨il, ol, ir, or⟩ := ports
  obtain ⟨first, second, pair, joined, lhs, rhs, bothPorts, bothBody, scope, _⟩ := linked.layout
  refine .hide (reads _ _ scope) (.both (reads _ _ bothBody)
    (.both (reads _ _ bothPorts) (.equation ?_) (.equation ?_)) bodyAt)
  · simpa only [GraphLowering.decodeInstruction, il, ol] using reads _ _ lhs
  · simpa only [GraphLowering.decodeInstruction, ir, or] using reads _ _ rhs

/-- The emitted equations transport a binary callee without restricting any other caller slot. -/
theorem linked_ports_exact (relation : PRel) (left right : Nat) (σ : Assignment) :
    (∃ χ : Fin 2 → GTerm, (σ.enter χ) 0 = σ left ∧ (σ.enter χ) 1 = σ right ∧
      ((σ.enter χ) 0, (σ.enter χ) 1) ∈ relation) ↔ (σ left, σ right) ∈ relation := by
  constructor
  · rintro ⟨χ, lhs, rhs, related⟩
    simpa only [lhs, rhs] using related
  · intro related
    let χ : Fin 2 → GTerm := fun i => if i.val = 0 then σ left else σ right
    exact ⟨χ, by simp [χ, Assignment.enter], by simp [χ, Assignment.enter], by simpa [χ, Assignment.enter] using related⟩

private theorem terminal_split {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    {code : Instruction} {graph : Graph} (shape : Terminal term code graph)
    (stored : nodes[pc.val]? = some code) (empty : At term M nodes open_calls.EMPTY (fun _ => False)) :
    SplitAt term M nodes graph ⟨pc, pc, open_calls.EMPTY⟩ := by
  have exactAt := terminal_at (M := M) shape stored
  refine ⟨exactAt.congr ?_, exactAt, empty.congr ?_⟩
  · intro σ
    cases shape <;> rfl
  · intro σ
    refine ⟨False.elim, ?_⟩
    intro possible
    cases shape <;> cases possible

inductive OperandsAt (term : Usize → Pat) (M : Interp) (nodes : List Instruction)
    (known : List open_calls.Split) (original : Usize) : Instruction → Graph → Prop where
  | terminal {code graph} : Terminal term code graph → nodes[original.val]? = some code →
      OperandsAt term M nodes known original code graph
  | call (target left right : Usize) (source : Name) :
      OperandsAt term M nodes known original (.Call target left right) (.call source left.val right.val)
  | choice {left right : Usize} {a b : Graph} {l r : open_calls.Split} :
      known[left.val]? = some l → known[right.val]? = some r → SplitAt term M nodes a l → SplitAt term M nodes b r →
      OperandsAt term M nodes known original (.Choice left right) (.choice a b)
  | both {left right : Usize} {a b : Graph} {l r : open_calls.Split} :
      known[left.val]? = some l → known[right.val]? = some r → SplitAt term M nodes a l → SplitAt term M nodes b r →
      OperandsAt term M nodes known original (.Both left right) (.both a b)
  | hide {count body : Usize} {g : Graph} {child : open_calls.Split} :
      known[body.val]? = some child → SplitAt term M nodes g child →
      OperandsAt term M nodes known original (.Hide count body) (.hide count.val g)

private theorem read_cell {T : Type} (known : Slice T) (index : Usize) (value : T)
    (stored : known.val[index.val]? = some value) : Slice.index_usize known index ⦃ out => out = value ⦄ := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp stored
  exact WP.spec_mono (Slice.index_usize_spec known index inside) (fun _ read => read.trans same)

/-- The native cut emits a graph for the call-free relation and a separate
graph for the upper relation of derivations that use a call. -/
theorem split_spec {original : List Instruction} {term : Usize → Pat} {M : Interp}
    (builder : Builder) (address : Usize) (code : Instruction) (known : Slice open_calls.Split) (hole : Usize)
    (source : Graph) (operands : OperandsAt term M (tape original builder) known.val address code source)
    (base : builder.base.val = original.length)
    (room : builder.base.val + builder.cut.instructions.val.length + 5 ≤ Usize.max)
    (originRoom : builder.cut.join_origins.val.length + 5 ≤ Usize.max)
    (empty : At term M original open_calls.EMPTY (fun _ => False))
    (unrestricted : At term M (tape original builder) hole (fun _ => True)) :
    open_calls.Builder.split builder address code known hole ⦃ (partition, after) =>
      Grows builder after 5 ∧ SplitAt term M (tape original after) source partition ⦄ := by
  have baseFor {after bound} (grown : Grows builder after bound) : after.base.val = original.length :=
    (congrArg UScalar.val grown.base).trans base
  have fits {after bound} (grown : Grows builder after bound) (small : bound < 5) :
      after.base.val + after.cut.instructions.val.length < Usize.max := by
    have remaining := grown.instructions
    rw [grown.base]
    omega
  have originsFit {after bound} (grown : Grows builder after bound) (small : bound < 5) :
      after.cut.join_origins.val.length < Usize.max := by
    have remaining := grown.origins
    omega
  unfold open_calls.Builder.split
  cases operands with
  | terminal shape stored =>
    have exactSplit := terminal_split shape stored (empty_here empty builder)
    cases shape <;> exact (WP.spec_ok _).mpr ⟨Grows.same _ _, exactSplit⟩
  | call target left right callee =>
    exact (WP.spec_ok _).mpr ⟨Grows.same _ _, unrestricted, empty_here empty builder,
      unrestricted.congr fun _ => ⟨fun _ => .call, fun _ => trivial⟩⟩
  | @choice left right a b l r storedL storedR lhs rhs =>
    step with read_cell known left l storedL as ⟨readL, exactL⟩
    step with read_cell known right r storedR as ⟨readR, exactR⟩
    subst readL
    subst readR
    step with choice_spec builder l.all r.all _ _ base (by omega) empty lhs.all rhs.all
      as ⟨upper, first, firstGrows, upperAt⟩
    have lhsFirst := lhs.extend firstGrows.tape_prefix
    have rhsFirst := rhs.extend firstGrows.tape_prefix
    step with choice_spec first l.without_calls r.without_calls _ _ (baseFor firstGrows)
      (fits firstGrows (by decide)) empty lhsFirst.withoutCalls rhsFirst.withoutCalls
      as ⟨clean, second, secondGrows, cleanAt⟩
    have firstTwo := firstGrows.trans secondGrows
    have lhsSecond := lhs.extend firstTwo.tape_prefix
    have rhsSecond := rhs.extend firstTwo.tape_prefix
    step with choice_spec second l.with_call r.with_call _ _ (baseFor firstTwo)
      (fits firstTwo (by decide)) empty lhsSecond.withCall rhsSecond.withCall
      as ⟨openAddress, last, lastGrows, openAt⟩
    exact ⟨(firstTwo.trans lastGrows).le (by decide),
      upperAt.extend (secondGrows.trans lastGrows).tape_prefix,
      cleanAt.extend lastGrows.tape_prefix, openAt.congr fun _ => possible_choice.symm⟩
  | @both left right a b l r storedL storedR lhs rhs =>
    step with read_cell known left l storedL as ⟨readL, exactL⟩
    step with read_cell known right r storedR as ⟨readR, exactR⟩
    subst readL
    subst readR
    step with both_spec builder address l.with_call r.all _ _ base (by omega) (by omega) empty lhs.withCall rhs.all
      as ⟨leftOpen, first, firstGrows, leftOpenAt⟩
    have lhsFirst := lhs.extend firstGrows.tape_prefix
    have rhsFirst := rhs.extend firstGrows.tape_prefix
    step with both_spec first address l.all r.with_call _ _ (baseFor firstGrows)
      (fits firstGrows (by decide)) (originsFit firstGrows (by decide)) empty lhsFirst.all rhsFirst.withCall
      as ⟨rightOpen, second, secondGrows, rightOpenAt⟩
    have firstTwo := firstGrows.trans secondGrows
    have lhsSecond := lhs.extend firstTwo.tape_prefix
    have rhsSecond := rhs.extend firstTwo.tape_prefix
    step with both_spec second address l.all r.all _ _ (baseFor firstTwo)
      (fits firstTwo (by decide)) (originsFit firstTwo (by decide)) empty lhsSecond.all rhsSecond.all
      as ⟨upper, third, thirdGrows, upperAt⟩
    have firstThree := firstTwo.trans thirdGrows
    have lhsThird := lhs.extend firstThree.tape_prefix
    have rhsThird := rhs.extend firstThree.tape_prefix
    step with both_spec third address l.without_calls r.without_calls _ _ (baseFor firstThree)
      (fits firstThree (by decide)) (originsFit firstThree (by decide)) empty lhsThird.withoutCalls rhsThird.withoutCalls
      as ⟨clean, fourth, fourthGrows, cleanAt⟩
    have firstFour := firstThree.trans fourthGrows
    have leftReady := leftOpenAt.extend (secondGrows.trans (thirdGrows.trans fourthGrows)).tape_prefix
    have rightReady := rightOpenAt.extend (thirdGrows.trans fourthGrows).tape_prefix
    step with choice_spec fourth leftOpen rightOpen _ _ (baseFor firstFour) (fits firstFour (by decide))
      empty leftReady rightReady as ⟨openAddress, last, lastGrows, openAt⟩
    exact ⟨firstFour.trans lastGrows, upperAt.extend (fourthGrows.trans lastGrows).tape_prefix,
      cleanAt.extend lastGrows.tape_prefix, openAt.congr fun _ => possible_both.symm⟩
  | @hide count body graph child stored readout =>
    step with read_cell known body child stored as ⟨read, exactRead⟩
    subst read
    step with hide_spec builder count child.all _ base (by omega) empty readout.all
      as ⟨upper, first, firstGrows, upperAt⟩
    have childFirst := readout.extend firstGrows.tape_prefix
    step with hide_spec first count child.without_calls _ (baseFor firstGrows) (fits firstGrows (by decide))
      empty childFirst.withoutCalls as ⟨clean, second, secondGrows, cleanAt⟩
    have firstTwo := firstGrows.trans secondGrows
    have childSecond := readout.extend firstTwo.tape_prefix
    step with hide_spec second count child.with_call _ (baseFor firstTwo) (fits firstTwo (by decide))
      empty childSecond.withCall as ⟨openAddress, last, lastGrows, openAt⟩
    exact ⟨(firstTwo.trans lastGrows).le (by decide), upperAt.extend (secondGrows.trans lastGrows).tape_prefix,
      cleanAt.extend lastGrows.tape_prefix, openAt.congr fun _ => possible_hide.symm⟩

def CallFree : Graph → Prop
  | .call .. => False
  | .choice left right | .both left right => CallFree left ∧ CallFree right
  | .hide _ body => CallFree body
  | _ => True

private theorem callFree_no_open {M : Interp} {source : Graph} {σ : Assignment}
    (used : OpenCalls.Possible M source σ) : ¬ CallFree source := by
  induction used <;> simp_all [CallFree]

private theorem callFree_independent {source : Graph} (free : CallFree source) (M : Interp)
    (before after : Name → PRel) (σ : Assignment) : source.holds M before σ ↔ source.holds M after σ := by
  constructor
  · intro found
    rcases OpenCalls.split before source σ found with clean | openCall
    · exact source.holds_mono M bot_le σ clean
    · exact False.elim (callFree_no_open openCall free)
  · intro found
    rcases OpenCalls.split after source σ found with clean | openCall
    · exact source.holds_mono M bot_le σ clean
    · exact False.elim (callFree_no_open openCall free)

/-- Structural dependencies precede their uses on the source tape.
Resolved call targets are excluded from this ordering requirement. -/
inductive SourceCell (term : Usize → Pat) (graphs : Nat → Graph) (pc : Nat) : Instruction → Prop where
  | terminal {code} : Terminal term code (graphs pc) → SourceCell term graphs pc code
  | call {callee target left right} : graphs pc = .call callee left.val right.val →
      SourceCell term graphs pc (.Call target left right)
  | choice {left right} : left.val < pc → right.val < pc →
      graphs pc = .choice (graphs left.val) (graphs right.val) → SourceCell term graphs pc (.Choice left right)
  | both {left right} : left.val < pc → right.val < pc →
      graphs pc = .both (graphs left.val) (graphs right.val) → SourceCell term graphs pc (.Both left right)
  | hide {count body} : body.val < pc →
      graphs pc = .hide count.val (graphs body.val) → SourceCell term graphs pc (.Hide count body)

def SourceTape (term : Usize → Pat) (graphs : Nat → Graph) (nodes : List Instruction) : Prop :=
  ∀ (pc : Nat) code, nodes[pc]? = some code → SourceCell term graphs pc code

private theorem SourceCell.relabel {term : Usize → Pat} {before after : Nat → Graph}
    {pc : Nat} {code : Instruction} (old : SourceCell term before pc code)
    (same : ∀ i ≤ pc, after i = before i) : SourceCell term after pc code := by
  cases old with
  | terminal leaf => exact .terminal (by simpa only [same pc le_rfl] using leaf)
  | call read => exact .call ((same pc le_rfl).trans read)
  | choice left right read => exact .choice left right (by simp only [same _ le_rfl, same _ left.le, same _ right.le, read])
  | both left right read => exact .both left right (by simp only [same _ le_rfl, same _ left.le, same _ right.le, read])
  | hide child read => exact .hide child (by simp only [same _ le_rfl, same _ child.le, read])

/-- A checked postorder tape supplies the graph labels required by the cut builder. -/
theorem sourceTape_of_postorder (nodes : List Instruction) (ordered : GraphLowering.Postorder nodes)
    (term : Usize → Pat) (declAt : Nat → Name) : ∃ graphs, SourceTape term graphs nodes := by
  induction nodes using List.reverseRecOn with
  | nil => exact ⟨fun _ => .empty, by simp [SourceTape]⟩
  | append_singleton before code ih =>
    have prior : GraphLowering.Postorder before := fun pc instruction read =>
      ordered pc instruction ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1).trans read)
    obtain ⟨graphs, known⟩ := ih prior
    have operands := ordered before.length code List.getElem?_concat_length
    let newest := match code with
      | .Empty => Graph.empty
      | .Unit => .unit
      | .Equation l r => .equation (term l) (term r)
      | .Domain c => .domain (term c)
      | .Call _ l r => .call (declAt before.length) l.val r.val
      | .Choice l r => .choice (graphs l.val) (graphs r.val)
      | .Both l r => .both (graphs l.val) (graphs r.val)
      | .Hide n body => .hide n.val (graphs body.val)
    let updated (pc : Nat) := if pc = before.length then newest else graphs pc
    have priorLabel (pc : Nat) (earlier : pc < before.length) : updated pc = graphs pc := by
      simp [updated, Nat.ne_of_lt earlier]
    refine ⟨updated, ?_⟩
    intro pc instruction read
    by_cases earlier : pc < before.length
    · have source := known pc instruction ((List.getElem?_append_left earlier).symm.trans read)
      exact source.relabel fun i below => priorLabel i (below.trans_lt earlier)
    · have inBounds := (List.getElem?_eq_some_iff.mp read).1
      simp at inBounds
      have last : pc = before.length := by omega
      subst pc
      rw [List.getElem?_concat_length] at read
      obtain rfl := Option.some.inj read
      cases code with
      | Empty => exact .terminal (by simpa [updated, newest] using (Terminal.empty (term := term)))
      | Unit => exact .terminal (by simpa [updated, newest] using (Terminal.unit (term := term)))
      | Equation l r => exact .terminal (by simpa [updated, newest] using (Terminal.equation (term := term) l r))
      | Domain c => exact .terminal (by simpa [updated, newest] using (Terminal.domain (term := term) c))
      | Call target l r => exact .call (callee := declAt before.length) (by simp [updated, newest])
      | Choice l r =>
        exact .choice operands.1 operands.2 (by simp [updated, newest, Nat.ne_of_lt operands.1, Nat.ne_of_lt operands.2])
      | Both l r =>
        exact .both operands.1 operands.2 (by simp [updated, newest, Nat.ne_of_lt operands.1, Nat.ne_of_lt operands.2])
      | Hide n body => exact .hide operands (by simp [updated, newest, Nat.ne_of_lt operands])

private theorem pure_source_at {term : Usize → Pat} {M : Interp} {graphs : Nat → Graph}
    {nodes : List Instruction} (source : SourceTape term graphs nodes) (address : Usize)
    (inside : address.val < nodes.length) (free : CallFree (graphs address.val)) :
    At term M nodes address ((graphs address.val).holds M ⊥) := by
  have known (pc : Nat) : ∀ index : Usize, index.val = pc → pc < nodes.length → CallFree (graphs pc) →
      At term M nodes index ((graphs pc).holds M ⊥) := by
    induction pc using Nat.strong_induction_on with
    | h pc previous =>
      intro index exactIndex inTape noCalls
      obtain ⟨code, instruction⟩ : ∃ code, nodes[pc]? = some code := ⟨nodes[pc], List.getElem?_eq_getElem inTape⟩
      have localRead : nodes[index.val]? = some code := by rwa [exactIndex]
      cases source pc code instruction with
      | terminal terminal => exact terminal_at terminal localRead
      | call read => simp [read, CallFree] at noCalls
      | choice leftPrior rightPrior read =>
        rw [read] at noCalls ⊢
        exact choice_at localRead (exactIndex.symm ▸ leftPrior) (exactIndex.symm ▸ rightPrior)
          (previous _ leftPrior _ rfl (leftPrior.trans inTape) noCalls.1)
          (previous _ rightPrior _ rfl (rightPrior.trans inTape) noCalls.2)
      | both leftPrior rightPrior read =>
        rw [read] at noCalls ⊢
        exact both_at localRead (exactIndex.symm ▸ leftPrior) (exactIndex.symm ▸ rightPrior)
          (previous _ leftPrior _ rfl (leftPrior.trans inTape) noCalls.1)
          (previous _ rightPrior _ rfl (rightPrior.trans inTape) noCalls.2)
      | hide bodyPrior read =>
        rw [read] at noCalls ⊢
        exact hide_at localRead (exactIndex.symm ▸ bodyPrior) (previous _ bodyPrior _ rfl (bodyPrior.trans inTape) noCalls)
  exact known address.val address rfl inside free

private theorem Terminal.call_free {term : Usize → Pat} {code : Instruction} {graph : Graph}
    (terminal : Terminal term code graph) : CallFree graph := by
  cases terminal <;> trivial

/-- A finite producer reuses an original source address only where the
original source graph is call-free. Each reused dependency also lies in
the original prefix, since dependency addresses strictly decrease. -/
theorem FiniteAt.source_call_free {nodes original : List Instruction} {pc : Nat} {term : Usize → Pat}
    {graphs : Nat → Graph} (finite : FiniteAt nodes pc) (kept : original <+: nodes)
    (source : SourceTape term graphs original) (inside : pc < original.length) : CallFree (graphs pc) := by
  have originalRead {i : Nat} {code : Instruction} (inSource : i < original.length)
      (read : nodes[i]? = some code) : original[i]? = some code := by
    obtain ⟨extra, rfl⟩ := kept
    exact (List.getElem?_append_left inSource).symm.trans read
  induction finite with
  | leaf read leaf =>
    cases source _ _ (originalRead inside read) with
    | terminal terminal => exact terminal.call_free
    | call _ | choice _ _ _ | both _ _ _ | hide _ _ => simp [LeafInstruction] at leaf
  | choice read leftPrior rightPrior _ _ first second =>
    cases source _ _ (originalRead inside read) with
    | terminal terminal => cases terminal
    | choice _ _ graph =>
      rw [graph]
      exact ⟨first (leftPrior.trans inside), second (rightPrior.trans inside)⟩
  | both read leftPrior rightPrior _ _ first second =>
    cases source _ _ (originalRead inside read) with
    | terminal terminal => cases terminal
    | both _ _ graph =>
      rw [graph]
      exact ⟨first (leftPrior.trans inside), second (rightPrior.trans inside)⟩
  | hide read bodyPrior _ body =>
    cases source _ _ (originalRead inside read) with
    | terminal terminal => cases terminal
    | hide _ graph =>
      rw [graph]
      exact body (bodyPrior.trans inside)

theorem reuse_source {term : Usize → Pat} {M : Interp} {graphs : Nat → Graph} {original nodes : List Instruction}
    (source : SourceTape term graphs original) (kept : original <+: nodes)
    (empty : At term M nodes open_calls.EMPTY (fun _ => False))
    (address : Usize) (inside : address.val < original.length) (free : CallFree (graphs address.val)) :
    SplitAt term M nodes (graphs address.val) ⟨address, address, open_calls.EMPTY⟩ := by
  have originalAt : At term M original address ((graphs address.val).holds M ⊥) :=
    pure_source_at source address inside free
  have exactAt := originalAt.extend kept
  exact ⟨exactAt.congr (callFree_independent free M ⊥ ⊤), exactAt,
    empty.congr fun _ => ⟨False.elim, fun used => callFree_no_open used free⟩⟩

structure ShapeAt (graph : Graph) (shape : open_calls.Shape) : Prop where
  calls : shape.calls = false ↔ CallFree graph
  choice : CallFree graph → shape.choice_with_calls = false

def ShapesAt (graphs : Nat → Graph) (shapes : List open_calls.Shape) : Prop :=
  ∀ (pc : Nat) shape, shapes[pc]? = some shape → ShapeAt (graphs pc) shape

private theorem ShapesAt.append {graphs : Nat → Graph} {shapes : List open_calls.Shape} {shape : open_calls.Shape}
    (prior : ShapesAt graphs shapes) (last : ShapeAt (graphs shapes.length) shape) :
    ShapesAt graphs (shapes ++ [shape]) := by
  intro pc value stored
  by_cases earlier : pc < shapes.length
  · exact prior pc value ((List.getElem?_append_left earlier).symm ▸ stored)
  · have inside := (List.getElem?_eq_some_iff.mp stored).1
    have final : pc = shapes.length := by simp at inside; omega
    subst pc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at stored
    exact Option.some.inj stored ▸ last

private theorem Terminal.candidate_spec {term : Usize → Pat} {code : Instruction} {graph : Graph}
    (terminal : Terminal term code graph) (shapes : Slice open_calls.Shape) :
    open_calls.candidate code shapes ⦃ eligible => eligible = true → ¬ CallFree graph ⦄ := by
  cases terminal <;> simp [open_calls.candidate, WP.spec_ok]

private theorem Terminal.shape_spec {term : Usize → Pat} {code : Instruction} {graph : Graph}
    (terminal : Terminal term code graph) (seen : Slice open_calls.Shape) :
    open_calls.shape code seen ⦃ info => ShapeAt graph info ⦄ := by
  cases terminal <;> exact (WP.spec_ok _).mpr ⟨by simp [CallFree], fun _ => rfl⟩

private theorem candidate_spec {term : Usize → Pat} {graphs : Nat → Graph} {pc : Nat}
    {code : Instruction} (shapes : Slice open_calls.Shape) (source : SourceCell term graphs pc code)
    (available : pc ≤ shapes.val.length) (prior : ShapesAt graphs shapes.val) :
    open_calls.candidate code shapes ⦃ eligible => eligible = true → ¬ CallFree (graphs pc) ⦄ := by
  cases source with
  | terminal leaf => exact leaf.candidate_spec shapes
  | call => simp [open_calls.candidate, WP.spec_ok]
  | choice => simp [open_calls.candidate, WP.spec_ok]
  | @both l r leftBefore rightBefore read =>
    have li := leftBefore.trans_le available
    have ri := rightBefore.trans_le available
    rw [read]
    unfold open_calls.candidate
    step with Slice.index_usize_spec shapes l li as ⟨left, atLeft⟩
    step with Slice.index_usize_spec shapes r ri as ⟨right, atRight⟩
    have lChoice := (prior l.val left (List.getElem?_eq_some_iff.mpr ⟨li, atLeft.symm⟩)).choice
    have rChoice := (prior r.val right (List.getElem?_eq_some_iff.mpr ⟨ri, atRight.symm⟩)).choice
    by_cases free : CallFree (.both (graphs l.val) (graphs r.val))
    · simp [lChoice free.1, rChoice free.2, WP.spec_ok]
    · cases left.choice_with_calls <;> cases right.calls <;> cases right.choice_with_calls <;>
        cases left.calls <;> cases left.constrains <;> cases right.constrains <;> simp [free, WP.spec_ok]
  | hide => simp [open_calls.candidate, WP.spec_ok]

private theorem shape_spec {term : Usize → Pat} {graphs : Nat → Graph} {pc : Nat}
    {code : Instruction} (seen : Slice open_calls.Shape) (source : SourceCell term graphs pc code)
    (available : pc ≤ seen.val.length) (prior : ShapesAt graphs seen.val) :
    open_calls.shape code seen ⦃ info => ShapeAt (graphs pc) info ⦄ := by
  have indexAt (address : Usize) (inside : address.val < seen.val.length) :
      Slice.index_usize seen address = ok seen.val[address.val] := by
    simp [Slice.index_usize, List.getElem?_eq_getElem inside]
  cases source with
  | terminal leaf => exact leaf.shape_spec seen
  | call read =>
    simp only [open_calls.shape, read, WP.spec_ok]
    exact ⟨by simp [CallFree], fun _ => rfl⟩
  | @choice left right leftBefore rightBefore read =>
    have l := leftBefore.trans_le available
    have r := rightBefore.trans_le available
    obtain ⟨lhs, _⟩ := prior left.val seen.val[left.val] (List.getElem?_eq_getElem l)
    obtain ⟨rhs, _⟩ := prior right.val seen.val[right.val] (List.getElem?_eq_getElem r)
    rw [open_calls.shape, indexAt left l, indexAt right r, read]
    cases lc : seen.val[left.val].calls <;> cases rc : seen.val[right.val].calls <;>
      cases bound : seen.val[left.val].constrains <;> simp_all [Std.bind_ok, WP.spec_ok] <;>
      constructor <;> simp_all [CallFree]
  | @both left right leftBefore rightBefore read =>
    have l := leftBefore.trans_le available
    have r := rightBefore.trans_le available
    obtain ⟨lhs, leftChoice⟩ := prior left.val seen.val[left.val] (List.getElem?_eq_getElem l)
    obtain ⟨rhs, rightChoice⟩ := prior right.val seen.val[right.val] (List.getElem?_eq_getElem r)
    rw [open_calls.shape, indexAt left l, indexAt right r, read]
    cases lc : seen.val[left.val].calls <;> cases rc : seen.val[right.val].calls <;>
      cases lg : seen.val[left.val].choice_with_calls <;> cases bound : seen.val[left.val].constrains <;>
      simp_all [Std.bind_ok, WP.spec_ok] <;> constructor <;> simp_all [CallFree]
  | @hide count body before read =>
    have inside := before.trans_le available
    rw [open_calls.shape, indexAt body inside, read, WP.spec_ok]
    have known := prior body.val seen.val[body.val] (List.getElem?_eq_getElem inside)
    exact ⟨known.calls, known.choice⟩

private theorem shape_pass_spec (nodes : Slice Instruction) (term : Usize → Pat) (graphs : Nat → Graph)
    (source : SourceTape term graphs nodes.val) :
    open_calls.build_loop0 nodes (alloc.vec.Vec.with_capacity open_calls.Shape nodes.len) false 0#usize ⦃ out =>
      out.1.val.length = nodes.val.length ∧ ShapesAt graphs out.1.val ⦄ := by
  unfold open_calls.build_loop0
  apply loop.spec_decr_nat (fun state : alloc.vec.Vec open_calls.Shape × Bool × Usize => nodes.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ nodes.val.length ∧ state.1.val.length = state.2.2.val ∧ ShapesAt graphs state.1.val)
  · rintro ⟨shapes, wanted, index⟩ ⟨within, length, shapesAt⟩
    unfold open_calls.build_loop0.body
    dsimp only
    split
    · have inTape : index.val < nodes.val.length := by scalar_tac
      step with Slice.index_usize_spec nodes index inTape as ⟨code, found⟩
      have stored : nodes.val[index.val]? = some code := List.getElem?_eq_some_iff.mpr ⟨inTape, found.symm⟩
      have layout := source index.val code stored
      step with candidate_spec (alloc.vec.Vec.deref shapes) layout (by simpa [alloc.vec.Vec.deref] using length.ge)
        (by simpa [alloc.vec.Vec.deref] using shapesAt)
        as ⟨accepted⟩
      step with shape_spec (alloc.vec.Vec.deref shapes) layout (by simpa [alloc.vec.Vec.deref] using length.ge)
        (by simpa [alloc.vec.Vec.deref] using shapesAt) as ⟨entry, free⟩
      step with alloc.vec.Vec.push_spec shapes entry (by scalar_tac) as ⟨extended, appended⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨after, moved⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [appended, List.length_append, List.length_singleton, length]
        scalar_tac
      · rw [appended]
        exact shapesAt.append (length.symm ▸ free)
    · exact (WP.spec_ok _).mpr ⟨by scalar_tac, shapesAt⟩
  · exact ⟨by simp, rfl, by simp [ShapesAt, alloc.vec.Vec.with_capacity]⟩

def KnownSplits (term : Usize → Pat) (M : Interp) (nodes : List Instruction) (graphs : Nat → Graph)
    (known : List open_calls.Split) : Prop :=
  ∀ (pc : Nat) partition, known[pc]? = some partition → SplitAt term M nodes (graphs pc) partition

def ProbesAt (term : Usize → Pat) (M : Interp) (original : List Instruction) (graphs : Nat → Graph)
    (builder : Builder) : Prop :=
  ∀ (pc : Nat) (proof : open_calls.CompletionProbe), builder.cut.probes.val[pc]? = some (some proof) →
    At term M (tape original builder) proof.without_calls ((graphs pc).holds M ⊥) ∧
    At term M (tape original builder) proof.with_call (OpenCalls.Possible M (graphs pc)) ∧
    ¬ CallFree (graphs pc)

/-- The live direct probe lookup returns none for a finite producer, both
at reused source addresses and at appended layer instructions. -/
theorem ProbesAt.no_finite_probe {term : Usize → Pat} {M : Interp} {original nodes : List Instruction}
    {graphs : Nat → Graph} {builder : Builder} {pc : Nat} (probes : ProbesAt term M original graphs builder)
    (count : builder.cut.probes.val.length = original.length) (kept : original <+: nodes)
    (source : SourceTape term graphs original) (finite : FiniteAt nodes pc) :
    builder.cut.probes.val[pc]?.join = none := by
  by_cases inside : pc < original.length
  · cases read : builder.cut.probes.val[pc]? with
    | none => rfl
    | some probe =>
      cases probe with
      | none => rfl
      | some installed =>
        exact ((probes pc installed read).2.2 (finite.source_call_free kept source inside)).elim
  · rw [List.getElem?_eq_none (by rw [count]; omega)]
    rfl

theorem known_operands {term : Usize → Pat} {M : Interp} {original nodes : List Instruction}
    {graphs : Nat → Graph} {known : List open_calls.Split} {address : Usize} {code : Instruction}
    (stored : original[address.val]? = some code) (source : SourceCell term graphs address.val code)
    (kept : original <+: nodes) (processed : address.val = known.length) (table : KnownSplits term M nodes graphs known) :
    OperandsAt term M nodes known address code (graphs address.val) := by
  have child (index : Usize) (before : index.val < address.val) :
      ∃ partition, known[index.val]? = some partition ∧ SplitAt term M nodes (graphs index.val) partition := by
    rw [processed] at before
    have found := List.getElem?_eq_getElem before
    exact ⟨_, found, table index.val _ found⟩
  cases source with
  | terminal leaf =>
    have inside := (List.getElem?_eq_some_iff.mp stored).1
    obtain ⟨extra, rfl⟩ := kept
    exact .terminal leaf ((List.getElem?_append_left inside).trans stored)
  | call read => rw [read]; exact .call _ _ _ _
  | @choice left right lBefore rBefore read =>
    rw [read]
    obtain ⟨_, lhs, lvalue⟩ := child left lBefore
    obtain ⟨_, rhs, rvalue⟩ := child right rBefore
    exact .choice lhs rhs lvalue rvalue
  | @both left right lBefore rBefore read =>
    rw [read]
    obtain ⟨_, lhs, lvalue⟩ := child left lBefore
    obtain ⟨_, rhs, rvalue⟩ := child right rBefore
    exact .both lhs rhs lvalue rvalue
  | @hide count body before read =>
    rw [read]
    obtain ⟨_, childRead, meaning⟩ := child body before
    exact .hide childRead meaning

private theorem lookup_appended {T : Type} (before : List T) (new found : T) (pc : Nat)
    (read : (before ++ [new])[pc]? = some found) : before[pc]? = some found ∨
      (pc = before.length ∧ found = new) := by
  by_cases earlier : pc < before.length
  · exact Or.inl ((List.getElem?_append_left earlier).symm ▸ read)
  · have inside := (List.getElem?_eq_some_iff.mp read).1
    have atEnd : pc = before.length := by simp at inside; omega
    subst pc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at read
    exact .inr ⟨rfl, (Option.some.inj read).symm⟩

private theorem split_pass_spec (nodes : Slice Instruction) (shapes : alloc.vec.Vec open_calls.Shape)
    (term : Usize → Pat) (M : Interp) (graphs : Nat → Graph) (initial : Builder) (hole : Usize)
    (source : SourceTape term graphs nodes.val) (shaped : ShapesAt graphs shapes.val)
    (shapeCount : shapes.val.length = nodes.val.length)
    (base : initial.base.val = nodes.val.length)
    (initialGraph : initial.cut.instructions.val.length ≤ 1)
    (initialOrigins : initial.cut.join_origins.val = []) (initialProbes : initial.cut.probes.val = [])
    (room : nodes.val.length + (1 + 5 * nodes.val.length) ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (unrestricted : At term M (tape nodes.val initial) hole (fun _ => True))
    (initialRefs : ReferenceGrowth nodes.val (tape nodes.val initial)) :
    open_calls.build_loop1 nodes shapes 0#usize initial hole (alloc.vec.Vec.with_capacity open_calls.Split nodes.len) ⦃ out =>
      out.base = initial.base ∧ out.cut.probes.val.length = nodes.val.length ∧ ProbesAt term M nodes.val graphs out ∧
        ReferenceGrowth nodes.val (tape nodes.val out) ⦄ := by
  let Invariant (state : Usize × Builder × alloc.vec.Vec open_calls.Split) : Prop :=
    let (index, builder, known) := state
    index.val ≤ nodes.val.length ∧ known.val.length = index.val ∧ builder.base = initial.base ∧
      builder.cut.instructions.val.length ≤ 1 + 5 * index.val ∧ builder.cut.join_origins.val.length ≤ 5 * index.val ∧
      builder.cut.probes.val.length = index.val ∧ KnownSplits term M (tape nodes.val builder) graphs known.val ∧
      ProbesAt term M nodes.val graphs builder ∧ At term M (tape nodes.val builder) hole (fun _ => True) ∧
      ReferenceGrowth nodes.val (tape nodes.val builder)
  unfold open_calls.build_loop1
  apply loop.spec_decr_nat (fun state : Usize × Builder × alloc.vec.Vec open_calls.Split => nodes.val.length - state.1.val) Invariant
  · rintro ⟨index, builder, known⟩ ⟨within, knownCount, sameBase, size, originCount, probeCount, knownAt, probesAt, holeAt, references⟩
    unfold open_calls.build_loop1.body
    dsimp only
    split
    · have inTape : index.val < nodes.val.length := by scalar_tac
      have inShapes : index.val < shapes.val.length := by omega
      step with Slice.index_usize_spec nodes index inTape as ⟨code, found⟩
      have stored : nodes.val[index.val]? = some code := List.getElem?_eq_some_iff.mpr ⟨inTape, found.symm⟩
      have layout := source index.val code stored
      step with alloc.vec.Vec.index_usize_spec shapes index inShapes as ⟨shape, shapeRead⟩
      have shapeStored : shapes.val[index.val]? = some shape := List.getElem?_eq_some_iff.mpr ⟨inShapes, shapeRead.symm⟩
      have currentBase : builder.base.val = nodes.val.length := (congrArg UScalar.val sameBase).trans base
      have cut : (if shape.calls then do
          let (split, next) ← open_calls.Builder.split builder index code known.deref hole
          ok (next, split)
        else ok (builder, (⟨index, index, open_calls.EMPTY⟩ : open_calls.Split))) ⦃ (after, split) =>
          Grows builder after 5 ∧ SplitAt term M (tape nodes.val after) (graphs index.val) split ⦄ := by
        cases hasCall : shape.calls
        · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨Grows.same _ _, reuse_source source ⟨_, rfl⟩ (empty_here empty builder) index inTape
            ((shaped _ _ shapeStored).calls.mp hasCall)⟩
        · simp only [ite_true]
          have arguments := known_operands stored layout (nodes := tape nodes.val builder) ⟨_, rfl⟩ knownCount.symm knownAt
          have space : builder.base.val + builder.cut.instructions.val.length + 5 ≤ Usize.max := by omega
          have origins : builder.cut.join_origins.val.length + 5 ≤ Usize.max := by omega
          step with split_spec builder index code known.deref hole _ (by simpa [alloc.vec.Vec.deref] using arguments)
            currentBase space origins empty holeAt as ⟨split, after, grown, meaning⟩
          exact ⟨grown, meaning⟩
      step with cut as ⟨after, split, grown, meaning⟩
      step with candidate_spec shapes.deref layout (by simpa [alloc.vec.Vec.deref, shapeCount] using inTape.le)
        (by simpa [alloc.vec.Vec.deref] using shaped) as ⟨eligible, mentionsCalls⟩
      let expected : open_calls.CompletionProbe := ⟨split.without_calls, split.with_call⟩
      have output : (if eligible then ok (split, some expected) else ok (split, none)) ⦃ (record, probe) =>
          record = split ∧ ∀ entry, probe = some entry → entry = expected ∧ eligible = true ⦄ := by
        cases eligible <;> simp [WP.spec_ok]
      step with output as ⟨record, probe, sameRecord, readyProbe⟩
      subst record
      have probeRoom : after.cut.probes.val.length < Usize.max := by rw [grown.probes, probeCount]; scalar_tac
      step with alloc.vec.Vec.push_spec after.cut.probes probe probeRoom as ⟨probes, addedProbe⟩
      step with alloc.vec.Vec.push_spec known split (by rw [knownCount]; scalar_tac) as ⟨updated, addedSplit⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      have currentSizes := grown.instructions
      have currentOrigins := grown.origins
      constructor
      · refine ⟨by scalar_tac, ?_, grown.base.trans sameBase, by scalar_tac, by scalar_tac, ?_, ?_, ?_,
          holeAt.extend grown.tape_prefix, references.trans (grown.references nodes.val currentBase)⟩
        · rw [addedSplit, List.length_append, List.length_singleton, knownCount]
          scalar_tac
        · change probes.val.length = next.val
          rw [addedProbe, grown.probes, List.length_append, List.length_singleton, probeCount]
          scalar_tac
        · intro pc partition read
          change updated.val[pc]? = some partition at read
          rw [addedSplit] at read
          rcases lookup_appended _ _ _ _ read with prior | ⟨whereAt, rfl⟩
          · exact (knownAt pc partition prior).extend grown.tape_prefix
          · simpa [whereAt, knownCount, tape] using meaning
        · intro pc check read
          change probes.val[pc]? = some (some check) at read
          rw [addedProbe, grown.probes] at read
          rcases lookup_appended _ _ _ _ read with prior | ⟨whereAt, new⟩
          · obtain ⟨without, withCall, hasCall⟩ := probesAt pc check prior
            exact ⟨without.extend grown.tape_prefix, withCall.extend grown.tape_prefix, hasCall⟩
          · obtain ⟨rfl, accepted⟩ := readyProbe check new.symm
            simpa [whereAt, probeCount, expected, tape] using
              And.intro meaning.withoutCalls (And.intro meaning.withCall (mentionsCalls accepted))
      · scalar_tac
    · exact (WP.spec_ok _).mpr ⟨sameBase, by scalar_tac, probesAt, references⟩
  · exact ⟨by simp, rfl, rfl, initialGraph, by simp [initialOrigins], by simp [initialProbes],
      by simp [KnownSplits, alloc.vec.Vec.with_capacity], by simp [ProbesAt, initialProbes], unrestricted, initialRefs⟩

theorem build_with_references_spec (nodes : Slice Instruction) (term : Usize → Pat) (M : Interp) (graphs : Nat → Graph)
    (source : SourceTape term graphs nodes.val) (empty : nodes.val[open_calls.EMPTY.val]? = some .Empty)
    (room : nodes.val.length + (1 + 5 * nodes.val.length) ≤ Usize.max) :
    open_calls.build nodes ⦃ result => ∀ cut, result = some cut →
      cut.probes.val.length = nodes.val.length ∧ ProbesAt term M nodes.val graphs ⟨nodes.len, cut⟩ ∧
        ReferenceGrowth nodes.val (nodes.val ++ cut.instructions.val) ⦄ := by
  unfold open_calls.build
  step with shape_pass_spec nodes term graphs source as ⟨shapes, wanted, shapeCount, shaped⟩
  cases wanted
  · simp [WP.spec_ok]
  · simp only [ite_true]
    let initial : Builder := ⟨nodes.len, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.with_capacity _ nodes.len⟩⟩
    have initialBase : initial.base.val = nodes.val.length := by simp [initial]
    have space : initial.base.val + initial.cut.instructions.val.length < Usize.max := by
      simp [initial, alloc.vec.Vec.new]
      omega
    step with emit_spec initial .Unit space as ⟨hole, builder, emitted, origins, probes⟩
    have holeStored := (emitted.at_tape initialBase).2
    have size : builder.cut.instructions.val.length ≤ 1 := by simp [emitted.instructions, alloc.vec.Vec.new]
    have originsEmpty : builder.cut.join_origins.val = [] := by simp [origins, alloc.vec.Vec.new]
    have probesEmpty : builder.cut.probes.val = [] := by simp [probes, alloc.vec.Vec.with_capacity]
    have initialTape : tape nodes.val initial = nodes.val := by simp [tape, initial, alloc.vec.Vec.new]
    have references : ReferenceGrowth nodes.val (tape nodes.val builder) := by
      have preserves : ReferenceGrowth (tape nodes.val initial) (tape nodes.val builder) :=
        emitted.references initialBase trivial (by nofun)
      rw [initialTape] at preserves
      exact preserves
    step with split_pass_spec nodes shapes term M graphs builder hole source shaped shapeCount
      ((congrArg UScalar.val emitted.base).trans initialBase) size originsEmpty probesEmpty room
      (empty_at empty) (unit_at holeStored) references as ⟨result, base, length, meaning, refs⟩
    rintro _ ⟨rfl⟩
    refine ⟨length, ?_⟩
    have atBase : result.base = nodes.len := base.trans emitted.base
    obtain ⟨address, cut⟩ := result
    change address = nodes.len at atBase
    subst address
    exact ⟨meaning, refs⟩

theorem build_spec (nodes : Slice Instruction) (term : Usize → Pat) (M : Interp) (graphs : Nat → Graph)
    (source : SourceTape term graphs nodes.val) (empty : nodes.val[open_calls.EMPTY.val]? = some .Empty)
    (room : nodes.val.length + (1 + 5 * nodes.val.length) ≤ Usize.max) :
    open_calls.build nodes ⦃ result => ∀ cut, result = some cut →
      cut.probes.val.length = nodes.val.length ∧ ProbesAt term M nodes.val graphs ⟨nodes.len, cut⟩ ⦄ :=
  WP.spec_mono (build_with_references_spec nodes term M graphs source empty room)
    (fun _ checked cut found => ⟨(checked cut found).1, (checked cut found).2.1⟩)

theorem build_postorder_spec (nodes : Slice Instruction) (term : Usize → Pat) (M : Interp)
    (ordered : GraphLowering.Postorder nodes.val) (declAt : Nat → Name)
    (empty : nodes.val[open_calls.EMPTY.val]? = some .Empty)
    (room : nodes.val.length + (1 + 5 * nodes.val.length) ≤ Usize.max) :
    open_calls.build nodes ⦃ result => ∃ graphs, SourceTape term graphs nodes.val ∧
      ∀ cut, result = some cut → cut.probes.val.length = nodes.val.length ∧
        ProbesAt term M nodes.val graphs ⟨nodes.len, cut⟩ ⦄ := by
  obtain ⟨graphs, typed⟩ := sourceTape_of_postorder nodes.val ordered term declAt
  exact WP.spec_mono (build_spec nodes term M graphs typed empty room) fun _ cut => ⟨graphs, typed, cut⟩

end RwLogVerified.GraphOpenCalls
