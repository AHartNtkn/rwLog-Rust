import RwLogVerified.GraphLowering
import RwLog.Runtime.OpenCalls

/-! The native completion cut appends ordinary graph instructions. Their
semantics are independent of the stage of external calls. -/

namespace RwLogVerified.GraphOpenCalls

open Aeneas Aeneas.Std Result rwlog_graph RwLog RwLog.Optimized RwLog.Runtime
open GraphLowering (DecodesTape)

abbrev Instruction := plan.Instruction
abbrev Builder := open_calls.Builder

def tape (original : List Instruction) (state : Builder) : List Instruction :=
  original ++ state.cut.instructions.val

def At (term : Usize → Pat) (M : Interp) (nodes : List Instruction) (pc : Usize)
    (meaning : Assignment → Prop) : Prop :=
  ∀ plan, DecodesTape plan term nodes → ∀ depth σ,
    plan.DerivesWithin M depth pc.val σ ↔ meaning σ

theorem At.extend {term : Usize → Pat} {M : Interp} {old next : List Instruction}
    {pc : Usize} {meaning : Assignment → Prop} (atAddress : At term M old pc meaning)
    (keepsTape : old <+: next) : At term M next pc meaning := by
  intro plan reads
  apply atAddress plan
  intro i instruction stored
  obtain ⟨extra, rfl⟩ := keepsTape
  exact reads i instruction ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1).trans stored)

private theorem At.congr {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    {first second : Assignment → Prop} (atAddress : At term M nodes pc first)
    (same : ∀ σ, first σ ↔ second σ) : At term M nodes pc second :=
  fun plan reads depth σ => (atAddress plan reads depth σ).trans (same σ)

theorem empty_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    (stored : nodes[pc.val]? = some .Empty) : At term M nodes pc (fun _ => False) := by
  intro plan reads depth σ
  have empty := reads _ _ stored
  exact ⟨fun seen => by cases seen <;> simp_all [GraphLowering.decodeInstruction], False.elim⟩

theorem unit_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc : Usize}
    (stored : nodes[pc.val]? = some .Unit) : At term M nodes pc (fun _ => True) :=
  fun _plan reads _ _ => ⟨fun _ => trivial, fun _ => .unit (reads _ _ stored)⟩

private theorem choice_at {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {pc left right : Usize}
    {lhs rhs : Assignment → Prop} (stored : nodes[pc.val]? = some (.Choice left right))
    (first : At term M nodes left lhs) (second : At term M nodes right rhs) :
    At term M nodes pc (fun σ => lhs σ ∨ rhs σ) := by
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
    (first : At term M nodes left lhs) (second : At term M nodes right rhs) :
    At term M nodes pc (fun σ => lhs σ ∧ rhs σ) := by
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
    (inside : At term M nodes body child) :
    At term M nodes pc (fun σ => ∃ localValues : Fin count.val → GTerm, child (σ.enter localValues)) := by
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

structure Grows (before after : Builder) (bound : Nat) : Prop where
  base : after.base = before.base
  keepsTape : before.cut.instructions.val <+: after.cut.instructions.val
  instructions : after.cut.instructions.val.length ≤ before.cut.instructions.val.length + bound
  origins : after.cut.join_origins.val.length ≤ before.cut.join_origins.val.length + bound
  probes : after.cut.probes = before.cut.probes

private theorem Grows.same (state : Builder) (bound : Nat) : Grows state state bound :=
  ⟨rfl, ⟨[], List.append_nil _⟩, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl⟩

private theorem Grows.tape_prefix {original : List Instruction} {before after : Builder} {bound : Nat}
    (grown : Grows before after bound) : tape original before <+: tape original after := by
  obtain ⟨added, written⟩ := grown.keepsTape
  exact ⟨added, by simp only [tape, List.append_assoc, written]⟩

private theorem Grows.trans {first middle last : Builder} {a b : Nat}
    (firstStep : Grows first middle a) (secondStep : Grows middle last b) : Grows first last (a + b) := by
  refine ⟨secondStep.base.trans firstStep.base, firstStep.keepsTape.trans secondStep.keepsTape,
    ?_, ?_, secondStep.probes.trans firstStep.probes⟩
  · have before := firstStep.instructions
    have after := secondStep.instructions
    omega
  · have before := firstStep.origins
    have after := secondStep.origins
    omega

private theorem Grows.le {first last : Builder} {a b : Nat} (grown : Grows first last a) (enough : a ≤ b) :
    Grows first last b := ⟨grown.base, grown.keepsTape, grown.instructions.trans (Nat.add_le_add_left enough _),
      grown.origins.trans (Nat.add_le_add_left enough _), grown.probes⟩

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
    refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
    dsimp only
    rw [← lvalue plan reads depth σ, lzero, empty_here empty builder plan reads depth σ, false_or]
    exact rvalue plan reads depth σ
  · rw [ite_eq_right lzero]
    by_cases same : left = right
    · rw [ite_eq_left same, WP.spec_ok]
      refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
      dsimp only
      rw [← lvalue plan reads depth σ, same, ← rvalue plan reads depth σ, or_self]
    · rw [ite_eq_right same]
      by_cases rzero : right = open_calls.EMPTY
      · rw [ite_eq_left rzero, WP.spec_ok]
        refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
        dsimp only
        rw [← rvalue plan reads depth σ, rzero, empty_here empty builder plan reads depth σ, or_false]
        exact lvalue plan reads depth σ
      · rw [ite_eq_right rzero]
        apply WP.spec_mono (emit_spec builder (.Choice left right) room)
        rintro ⟨address, after⟩ ⟨written, origins, probes⟩
        have ⟨previous, stored⟩ := written.at_tape base
        exact ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions], by simp [origins], probes⟩,
          choice_at stored (lvalue.extend previous) (rvalue.extend previous)⟩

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
    refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
    dsimp only
    rw [← lvalue plan reads depth σ, lzero, empty_here empty builder plan reads depth σ, false_and]
  · rw [ite_eq_right lzero]
    by_cases rzero : right = open_calls.EMPTY
    · rw [ite_eq_left rzero, WP.spec_ok]
      refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
      dsimp only
      rw [← rvalue plan reads depth σ, rzero, empty_here empty builder plan reads depth σ, and_false]
    · rw [ite_eq_right rzero]
      step with emit_spec builder (.Both left right) room as ⟨address, after, written, origins, probes⟩
      step with alloc.vec.Vec.push_spec after.cut.join_origins (address, origin) (by rwa [origins])
        as ⟨indexed, appended⟩
      have ⟨previous, stored⟩ := written.at_tape base
      refine ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions],
        by simp [appended, origins], probes⟩, ?_⟩
      exact both_at stored (lvalue.extend previous) (rvalue.extend previous)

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
    refine ⟨Grows.same _ _, fun plan reads depth σ => ?_⟩
    have refuted (τ : Assignment) : ¬ child τ := by
      rw [← bvalue plan reads depth τ, zero, empty_here empty builder plan reads depth τ]
      simp
    rw [empty_here empty builder plan reads depth σ]
    exact ⟨False.elim, fun ⟨values, found⟩ => refuted (σ.enter values) found⟩
  · rw [ite_eq_right zero]
    apply WP.spec_mono (emit_spec builder (.Hide count body) room)
    rintro ⟨address, after⟩ ⟨written, origins, probes⟩
    have ⟨previous, stored⟩ := written.at_tape base
    exact ⟨⟨written.base, ⟨_, written.instructions.symm⟩, by simp [written.instructions], by simp [origins], probes⟩,
      hide_at stored (bvalue.extend previous)⟩

structure SplitAt (term : Usize → Pat) (M : Interp) (nodes : List Instruction)
    (graph : Graph) (partition : open_calls.Split) : Prop where
  all : At term M nodes partition.all (graph.holds M ⊤)
  withoutCalls : At term M nodes partition.without_calls (graph.holds M ⊥)
  withCall : At term M nodes partition.with_call (OpenCalls.Possible M graph)

private theorem SplitAt.extend {term : Usize → Pat} {M : Interp} {old next : List Instruction}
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

private theorem possible_choice {M : Interp} {left right : Graph} {σ : Assignment} :
    OpenCalls.Possible M (.choice left right) σ ↔
      OpenCalls.Possible M left σ ∨ OpenCalls.Possible M right σ := by
  constructor
  · intro used
    cases used with
    | choiceLeft left => exact Or.inl left
    | choiceRight right => exact Or.inr right
  · exact fun proof => proof.elim OpenCalls.Possible.choiceLeft OpenCalls.Possible.choiceRight

private theorem possible_both {M : Interp} {left right : Graph} {σ : Assignment} :
    OpenCalls.Possible M (.both left right) σ ↔
      (OpenCalls.Possible M left σ ∧ right.holds M ⊤ σ) ∨
        (left.holds M ⊤ σ ∧ OpenCalls.Possible M right σ) := by
  constructor
  · intro used
    cases used with
    | bothLeft left right => exact Or.inl ⟨left, right⟩
    | bothRight left right => exact Or.inr ⟨left, right⟩
  · rintro (⟨left, right⟩ | ⟨left, right⟩)
    · exact .bothLeft left right
    · exact .bothRight left right

private theorem possible_hide {M : Interp} {body : Graph} {count : Nat} {σ : Assignment} :
    OpenCalls.Possible M (.hide count body) σ ↔ ∃ localValues : Fin count → GTerm,
      OpenCalls.Possible M body (σ.enter localValues) := by
  constructor
  · intro used
    cases used with
    | hide found => exact ⟨_, found⟩
  · rintro ⟨_, found⟩
    exact .hide found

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

private theorem read_split (known : Slice open_calls.Split) (index : Usize) (value : open_calls.Split)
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
    step with read_split known left l storedL as ⟨readL, exactL⟩
    step with read_split known right r storedR as ⟨readR, exactR⟩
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
    step with read_split known left l storedL as ⟨readL, exactL⟩
    step with read_split known right r storedR as ⟨readR, exactR⟩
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
    step with read_split known body child stored as ⟨read, exactRead⟩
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

end RwLogVerified.GraphOpenCalls
