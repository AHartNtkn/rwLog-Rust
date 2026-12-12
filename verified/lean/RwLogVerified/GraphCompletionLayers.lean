import RwlogGraph.Funs
import RwLogVerified.GraphOpenCalls
import RwLogVerified.GraphProgramDriver
import RwLog.Runtime.ScopedPublication

/-! Scoped finite unfold layers retain both their ordinary relation and the
branches that can use a call left open at the edge of the layer. -/

namespace RwLogVerified.GraphCompletionLayers

open RwLog RwLog.Optimized RwLog.Runtime GraphOpenCalls EpochNormalize
open ScopedEngineCorrect (BackingAt)
open OpenCalls (Possible possible_choice possible_both possible_hide)
open GraphLowering (CallTargetsAt)
open Aeneas Aeneas.Std Result rwlog_native_graph

structure SameCut (M : Interp) (first second : Graph) : Prop where
  ordinary : ∀ (calls : PRel) σ, first.holds M (fun _ => calls) σ ↔ second.holds M (fun _ => calls) σ
  marked : ∀ σ, Possible M first σ ↔ Possible M second σ

namespace SameCut

theorem refl (M : Interp) (g : Graph) : SameCut M g g := ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem trans {M : Interp} {a b c : Graph} (first : SameCut M a b) (second : SameCut M b c) : SameCut M a c :=
  ⟨fun env σ => (first.ordinary env σ).trans (second.ordinary env σ),
    fun σ => (first.marked σ).trans (second.marked σ)⟩

theorem choice {M : Interp} {a b c d : Graph} (L : SameCut M a c) (R : SameCut M b d) :
    SameCut M (.choice a b) (.choice c d) :=
  ⟨fun env σ => by simp only [Graph.holds, L.ordinary env σ, R.ordinary env σ],
    fun σ => by simp only [possible_choice, L.marked σ, R.marked σ]⟩

theorem both {M : Interp} {a b c d : Graph} (L : SameCut M a c) (R : SameCut M b d) :
    SameCut M (.both a b) (.both c d) :=
  ⟨fun env σ => by simp only [Graph.holds, L.ordinary env σ, R.ordinary env σ],
    fun σ => by
      have left : a.holds M ⊤ σ ↔ c.holds M ⊤ σ := L.ordinary ⊤ σ
      have right : b.holds M ⊤ σ ↔ d.holds M ⊤ σ := R.ordinary ⊤ σ
      simp only [possible_both, L.marked σ, R.marked σ, left, right]⟩

theorem hide {M : Interp} {a b : Graph} (count : Nat) (body : SameCut M a b) :
    SameCut M (.hide count a) (.hide count b) :=
  ⟨fun env σ => exists_congr fun χ => body.ordinary env (σ.enter χ),
    fun σ => by simp only [possible_hide, body.marked]⟩

theorem call_scope {M : Interp} {a b : Graph} (left right : Nat) (body : SameCut M a b) :
    SameCut M (callScope left right a) (callScope left right b) :=
  .hide 2 (.both (.refl _ _) body)

theorem open_call (M : Interp) (left right : Nat) (first second : Name) :
    SameCut M (.call first left right) (.call second left right) :=
  ⟨fun _ _ => Iff.rfl, fun _ => ⟨fun _ => .call, fun _ => .call⟩⟩

end SameCut

private theorem equation_cannot_call (M : Interp) (l r : Pat) (σ : Assignment) :
    ¬ Possible M (.equation l r) σ := by
  intro proof
  cases proof

private theorem scoped_call_compile (M : Interp) (q : Rel) (left right : Nat) :
    SameCut M (callScope left right (compileGraph q)) (compileWith left right q) := by
  constructor
  · intro env σ
    simp only [callScope, Graph.holds, Term.bind, Assignment.enter_outer, compileGraph, compileWith_holds]
    exact (exists_congr fun _ => and_assoc).trans (GraphOpenCalls.linked_ports_exact _ left right σ)
  · intro σ
    simp only [callScope, possible_hide, possible_both, equation_cannot_call, false_and, and_false, false_or,
      Graph.holds, Term.bind, Assignment.enter_outer, compileGraph, OpenCalls.possible_compile_pairs]
    exact (exists_congr fun _ => and_assoc).trans (GraphOpenCalls.linked_ports_exact _ left right σ)

/-- Rotate a finished layer without changing its retained split addresses. -/
theorem finish_layer_spec (current previous : alloc.vec.Vec open_calls.Split) (root : Usize)
    (inside : root.val < current.val.length) :
    open_calls.finish_layer current previous root ⦃ (probe, next, retained) =>
      next.val = [] ∧ retained = current ∧
        ∃ split, current.val[root.val]? = some split ∧
          probe.without_calls = split.without_calls ∧ probe.with_call = split.with_call ⦄ := by
  unfold open_calls.finish_layer
  step with alloc.vec.Vec.index_usize_spec current root inside as ⟨split, loaded⟩
  exact ⟨rfl, split, List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩, rfl, rfl⟩

def PortTerms (term : Usize → Pat) (ports : cut_scope.Ports) (left right : Nat) : Prop :=
  term ports.inner_left = .var 0 ∧ term ports.outer_left = .var (left + 2) ∧
    term ports.inner_right = .var 1 ∧ term ports.outer_right = .var (right + 2)

private def Lifted (term : Usize → Pat) (M : Interp) (left right : Nat) (before after : List Instruction)
    (body linked : Usize) : Prop :=
  ∀ meaning, At term M before body meaning → At term M after linked (throughPorts left right meaning)

private theorem lift_variant_spec (nodes : alloc.vec.Vec Instruction) (term : Usize → Pat)
    (M : Interp) (ports : cut_scope.Ports) (left right : Nat) (body : Usize)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 5 ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False)) (inside : body.val < nodes.val.length) :
    open_calls.lift_variant nodes ports body ⦃ (linked, after) =>
      nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 5 ∧
        Lifted term M left right nodes.val after.val body linked ∧ ReferenceGrowth nodes.val after.val ⦄ := by
  unfold open_calls.lift_variant
  split
  · rename_i absent
    subst body
    rw [WP.spec_ok]
    refine ⟨List.prefix_refl _, by omega, ?_, .refl _⟩
    intro meaning known
    refine ⟨empty.finite, ?_⟩
    intro plan reads depth σ
    refine ⟨fun found => ((empty plan reads depth σ).mp found).elim, ?_⟩
    rintro ⟨χ, _, _, witness⟩
    exact ((empty plan reads depth _).mp ((known plan reads depth _).mpr witness)).elim
  · unfold cut_scope.Ports.link
    step with link_spec nodes ports.inner_left ports.outer_left ports.inner_right ports.outer_right body room
      as ⟨linked, after, receipt⟩
    exact ⟨receipt.keeps, receipt.size.le,
      fun meaning bodyAt => receipt.meaning term M left right meaning decoded bodyAt, receipt.references inside⟩

private theorem lift_or_share_spec {before : List Instruction} (nodes : alloc.vec.Vec Instruction)
    (term : Usize → Pat) (M : Interp) (ports : cut_scope.Ports) (left right : Nat) (same other reused : Usize)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 5 ≤ Usize.max)
    (kept : before <+: nodes.val) (empty : At term M before open_calls.EMPTY (fun _ => False))
    (inside : other.val < before.length)
    (previous : Lifted term M left right before nodes.val same reused) :
    (if other = same then ok (nodes, reused) else do
      let (linked, after) ← open_calls.lift_variant nodes ports other
      ok (after, linked)) ⦃ (after, linked) =>
        nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 5 ∧
          Lifted term M left right before after.val other linked ∧ ReferenceGrowth nodes.val after.val ⦄ := by
  split
  · rename_i equal
    subst other
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, by omega, previous, .refl _⟩
  · step with lift_variant_spec nodes term M ports left right other decoded room (empty.extend kept)
      (inside.trans_le kept.length_le) as ⟨linked, after, grew, size, lifted, references⟩
    exact ⟨grew, size, fun meaning input => lifted meaning (input.extend kept), references⟩

private theorem through_ports_holds (M : Interp) (env : Name → PRel) (left right : Nat) (g : Graph) (σ : Assignment) :
    throughPorts left right (g.holds M env) σ ↔ (callScope left right g).holds M env σ := by
  simp only [throughPorts, callScope, Graph.holds, Term.bind, Assignment.enter_outer]
  exact exists_congr fun _ => and_assoc.symm

private theorem through_ports_possible (M : Interp) (left right : Nat) (g : Graph) (σ : Assignment) :
    throughPorts left right (Possible M g) σ ↔ Possible M (callScope left right g) σ := by
  simp only [throughPorts, callScope, possible_hide, possible_both, equation_cannot_call, false_and, and_false, false_or,
    Graph.holds, Term.bind, Assignment.enter_outer]
  exact exists_congr fun _ => and_assoc.symm

/-- Cross one native call edge using the previous layer's three exact variants. -/
theorem lift_split_spec (nodes : alloc.vec.Vec Instruction) (term : Usize → Pat) (M : Interp)
    (ports : cut_scope.Ports) (left right : Nat) (previous : open_calls.Split) (g : Graph)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 15 ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (known : SplitAt term M nodes.val g previous) :
    open_calls.lift_split nodes ports previous ⦃ (split, after) =>
      nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 15 ∧
        SplitAt term M after.val (callScope left right g) split ∧ ReferenceGrowth nodes.val after.val ⦄ := by
  unfold open_calls.lift_split
  step with lift_variant_spec nodes term M ports left right previous.all decoded (by omega) empty known.all.finite.in_bounds
    as ⟨all, first, prefixOne, sizeOne, allLifted, firstRefs⟩
  step with lift_or_share_spec first term M ports left right previous.all previous.without_calls all decoded
    (by omega) prefixOne empty known.withoutCalls.finite.in_bounds allLifted
    as ⟨second, clean, prefixTwo, sizeTwo, cleanLifted, secondRefs⟩
  have preserved := prefixOne.trans prefixTwo
  have close {after : List Instruction} {openPart : Usize} (keep : second.val <+: after)
      (marked : At term M after openPart (throughPorts left right (Possible M g))) :
      SplitAt term M after (callScope left right g) ⟨all, clean, openPart⟩ := by
    have upper := (allLifted _ known.all).extend (prefixTwo.trans keep)
    have finite := (cleanLifted _ known.withoutCalls).extend keep
    exact ⟨upper.congr (through_ports_holds M ⊤ left right g),
      finite.congr (through_ports_holds M ⊥ left right g),
      marked.congr (through_ports_possible M left right g)⟩
  split
  · rename_i equal
    have marked := allLifted (Possible M g) (by simpa only [equal] using known.withCall)
    exact (WP.spec_ok _).mpr ⟨preserved, by omega, close (List.prefix_refl _) (marked.extend prefixTwo), firstRefs.trans secondRefs⟩
  · step with lift_variant_spec second term M ports left right previous.with_call decoded (by omega)
      (empty.extend preserved) (known.withCall.finite.in_bounds.trans_le preserved.length_le)
      as ⟨openPart, after, prefixThree, sizeThree, marked, lastRefs⟩
    exact ⟨preserved.trans prefixThree, by omega, close prefixThree (marked _ (known.withCall.extend preserved)),
      firstRefs.trans (secondRefs.trans lastRefs)⟩

private theorem cut_structural_spec (nodes : alloc.vec.Vec Instruction) (current : Slice open_calls.Split)
    (term : Usize → Pat) (M : Interp) (index hole : Usize) (code : Instruction) (g : Graph)
    (operands : OperandsAt term M nodes.val current.val index code g)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (unrestricted : At term M nodes.val hole (fun _ => True)) (room : nodes.val.length + 5 ≤ Usize.max) :
    open_calls.cut_structural nodes current index code hole ⦃ ((split, _joins), after) =>
      nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 5 ∧ SplitAt term M after.val g split ∧
        ReferenceGrowth nodes.val after.val ⦄ := by
  let builder : Builder := ⟨nodes.len, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
  have beforeTape : tape nodes.val builder = nodes.val := by simp [tape, builder, alloc.vec.Vec.new]
  have base : builder.base.val = nodes.val.length := by simp [builder]
  have graphRoom : builder.base.val + builder.cut.instructions.val.length + 5 ≤ Usize.max := by
    simpa [builder, alloc.vec.Vec.new] using room
  unfold open_calls.cut_structural
  step with split_spec builder index code current hole g (beforeTape.symm ▸ operands)
      base graphRoom (by simp [builder, alloc.vec.Vec.new]; omega) empty (beforeTape.symm ▸ unrestricted)
    as ⟨split, result, grown, meanings⟩
  have added : result.cut.instructions.val.length ≤ 5 := by
    simpa [builder, alloc.vec.Vec.new] using grown.instructions
  have fits : nodes.val.length + result.cut.instructions.val.length ≤ Usize.max := by omega
  have appendRoom : nodes.length + result.cut.instructions.deref.length ≤ Usize.max := by
    simpa [alloc.vec.Vec.deref] using fits
  have append : alloc.vec.Vec.extend_from_slice plan.Instruction.Insts.CoreCloneClone nodes result.cut.instructions.deref
      ⦃ after => after.val = tape nodes.val result ⦄ := by
    simp only [alloc.vec.Vec.extend_from_slice, dite_eq_left appendRoom]
    step with List.clone_spec (clone := plan.Instruction.Insts.CoreCloneClone.clone)
      (l := result.cut.instructions.deref.val) (fun _ _ => rfl) as ⟨copied, exactCopy, _⟩
    simp [tape, exactCopy, alloc.vec.Vec.deref]
  step with append as ⟨after, written⟩
  refine ⟨⟨result.cut.instructions.val, written.symm⟩, ?_, written.symm ▸ meanings, ?_⟩
  · rw [written, tape, List.length_append]
    omega
  · have preserved : ReferenceGrowth (tape nodes.val builder) (tape nodes.val result) := grown.references nodes.val base
    rw [beforeTape] at preserved
    simpa only [written] using preserved

private def targetAt (code : Instruction) (initial : Bool) : Option Usize :=
  if initial then none else match code with
  | .Call target _ _ => some target
  | _ => none

private theorem unfold_target_spec (code : Instruction) (initial : Bool) :
    open_calls.unfold_target code initial ⦃ target => target = targetAt code initial ⦄ := by
  cases initial <;> cases code <;> simp [open_calls.unfold_target, targetAt, WP.spec_ok]

def CutAt (state : open_calls.CompletionLayers) (nodes : List Instruction) (sourcePorts : List (Option cut_scope.Ports))
    (term : Usize → Pat) (M : Interp) (index : Usize) (code : Instruction) (g : Graph) : Prop :=
  (state.source_has_call.val[index.val]? = some false → SplitAt term M nodes g ⟨index, index, open_calls.EMPTY⟩) ∧
  (targetAt code (decide (state.previous.val.length = 0)) = none →
    OperandsAt term M nodes state.current.val index code g) ∧
  ∀ target, targetAt code (decide (state.previous.val.length = 0)) = some target →
    ∃ ports callee previous left right,
      sourcePorts[index.val]? = some (some ports) ∧ state.previous.val[target.val]? = some previous ∧
      PortTerms term ports left right ∧ g = callScope left right callee ∧ SplitAt term M nodes callee previous

/-- The live instruction step has one shared path for structural operators,
uses the preceding layer at a call, and can keep a call-free source cell. -/
theorem cut_instruction_spec (state : open_calls.CompletionLayers) (nodes : alloc.vec.Vec Instruction)
    (ports : Slice (Option cut_scope.Ports)) (term : Usize → Pat) (M : Interp) (index hole : Usize)
    (code : Instruction) (g : Graph) (planned : CutAt state nodes.val ports.val term M index code g)
    (flags : index.val < state.source_has_call.val.length) (room : nodes.val.length + 15 ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (unrestricted : At term M nodes.val hole (fun _ => True)) :
    open_calls.CompletionLayers.cut_instruction state nodes ports index code hole ⦃ (result, after) =>
      ∃ split joins, result = some (split, joins) ∧ nodes.val <+: after.val ∧
        after.val.length ≤ nodes.val.length + 15 ∧ SplitAt term M after.val g split ∧ ReferenceGrowth nodes.val after.val ⦄ := by
  obtain ⟨reused, structural, call⟩ := planned
  unfold open_calls.CompletionLayers.cut_instruction
  step with alloc.vec.Vec.index_usize_spec state.source_has_call index flags as ⟨flag, flagRead⟩
  split
  · step with alloc.vec.Vec.is_empty.spec state.previous as ⟨initial, previousEmpty⟩
    have mode : initial = decide (state.previous.val.length = 0) := by cases initial <;> simp_all [alloc.vec.Vec.length]
    step with unfold_target_spec code initial as ⟨target, targetRead⟩
    rw [mode] at targetRead
    cases target with
    | none =>
      have operands := structural targetRead.symm
      step with cut_structural_spec nodes state.current.deref term M index hole code g
        (by simpa [alloc.vec.Vec.deref] using operands) empty unrestricted (by omega)
        as ⟨part, after, kept, size, meaning, references⟩
      obtain ⟨split, joins⟩ := part
      exact ⟨split, joins, rfl, kept, by omega, meaning, references⟩
    | some target =>
      obtain ⟨boundary, callee, previous, left, right, portRead, oldRead, names, rfl, meaning⟩ := call target targetRead.symm
      have ⟨portInside, readPort⟩ := List.getElem?_eq_some_iff.mp portRead
      have ⟨oldInside, readOld⟩ := List.getElem?_eq_some_iff.mp oldRead
      unfold open_calls.read_ports
      step with Slice.index_usize_spec ports index portInside as ⟨chosen, loaded⟩
      rw [loaded.trans readPort]
      step with alloc.vec.Vec.index_usize_spec state.previous target oldInside as ⟨loadedSplit, atTarget⟩
      rw [atTarget.trans readOld]
      step with lift_split_spec nodes term M boundary left right previous callee names room empty meaning
        as ⟨split, after, kept, size, related, references⟩
      exact ⟨split, _, rfl, kept, size, related, references⟩
  · rename_i callFree
    have isFalse : flag = false := by cases flag <;> simp_all
    have stored : state.source_has_call.val[index.val]? = some false :=
      List.getElem?_eq_some_iff.mpr ⟨flags, flagRead.symm.trans isFalse⟩
    exact (WP.spec_ok _).mpr ⟨_, _, rfl, List.prefix_refl _, by omega, reused stored, .refl _⟩

def FlagsAt (graphs : Nat → Graph) (flags : List Bool) : Prop :=
  ∀ pc, flags[pc]? = some false → CallFree (graphs pc)

private theorem false_read {flags : Slice Bool} {graphs : Nat → Graph} (known : FlagsAt graphs flags.val)
    (address : Usize) (inside : address.val < flags.val.length) :
    Slice.index_usize flags address ⦃ flag => flag = false → CallFree (graphs address.val) ⦄ :=
  WP.spec_mono (Slice.index_usize_spec flags address inside) fun _ found absent =>
    known address.val (List.getElem?_eq_some_iff.mpr ⟨inside, found.symm.trans absent⟩)

private theorem terminal_flag {term : Usize → Pat} {code : Instruction} {g : Graph}
    (terminal : Terminal term code g) (flags : Slice Bool) :
    open_calls.source_has_call code flags ⦃ flag => flag = false → CallFree g ⦄ := by
  cases terminal <;> simp [open_calls.source_has_call, CallFree, WP.spec_ok]

private theorem source_has_call_spec {term : Usize → Pat} {graphs : Nat → Graph} {pc : Nat} {code : Instruction}
    (flags : Slice Bool) (known : FlagsAt graphs flags.val) (source : SourceCell term graphs pc code)
    (enough : pc ≤ flags.val.length) :
    open_calls.source_has_call code flags ⦃ flag => flag = false → CallFree (graphs pc) ⦄ := by
  have binary (left right : Usize) (l : left.val < pc) (r : right.val < pc) :
      (do
        let first ← Slice.index_usize flags left
        if first then ok true else Slice.index_usize flags right) ⦃ flag =>
        flag = false → CallFree (graphs left.val) ∧ CallFree (graphs right.val) ⦄ := by
    step with false_read known left (l.trans_le enough) as ⟨flag, free⟩
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact WP.spec_mono (false_read known right (r.trans_le enough)) fun _ next absent => ⟨free rfl, next absent⟩
    · simp [WP.spec_ok]
  cases source with
  | terminal leaf => exact terminal_flag leaf flags
  | call => simp [open_calls.source_has_call, WP.spec_ok]
  | choice l r read => rw [read]; exact binary _ _ l r
  | both l r read => rw [read]; exact binary _ _ l r
  | hide before read => rw [read]; exact false_read known _ (before.trans_le enough)

private theorem FlagsAt.append {graphs : Nat → Graph} {flags : List Bool} {flag : Bool}
    (known : FlagsAt graphs flags) (free : flag = false → CallFree (graphs flags.length)) :
    FlagsAt graphs (flags ++ [flag]) := by
  intro pc read
  by_cases earlier : pc < flags.length
  · exact known pc ((List.getElem?_append_left earlier).symm.trans read)
  · have inside := (List.getElem?_eq_some_iff.mp read).1
    simp at inside
    have last : pc = flags.length := by omega
    subst pc
    rw [List.getElem?_concat_length] at read
    exact free (Option.some.inj read)

private theorem flags_step_spec (flags : alloc.vec.Vec Bool) (term : Usize → Pat) (graphs : Nat → Graph)
    (index : Usize) (code : Instruction) (count : Nat) (countRoom : count ≤ Usize.max)
    (source : SourceCell term graphs index.val code) (known : FlagsAt graphs flags.val)
    (processed : index.val ≤ flags.val.length) (inside : index.val < count) (within : flags.val.length ≤ count) :
    (if index = flags.len then do
      let flag ← open_calls.source_has_call code flags.deref
      alloc.vec.Vec.push flags flag
     else ok flags) ⦃ next =>
        index.val < next.val.length ∧ next.val.length ≤ count ∧ FlagsAt graphs next.val ⦄ := by
  split
  · rename_i atEnd
    have length : index.val = flags.val.length := by rw [atEnd]; simp
    step with source_has_call_spec flags.deref (by simpa [alloc.vec.Vec.deref] using known) source
      (by simpa [alloc.vec.Vec.deref] using processed) as ⟨flag, free⟩
    step with alloc.vec.Vec.push_spec flags flag (by omega) as ⟨next, appended⟩
    rw [appended]
    refine ⟨by simp; omega, by simp; omega, known.append ?_⟩
    simpa only [length] using free
  · rename_i notAtEnd
    have earlier : index.val < flags.val.length := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨earlier, within, known⟩

structure LayerLayout (term : Usize → Pat) (original : List Instruction)
    (older current : Nat → Graph) (initial : Bool) : Prop where
  structural : ∀ pc code, original[pc]? = some code → targetAt code initial = none → SourceCell term current pc code
  call : ∀ pc target left right, original[pc]? = some (.Call target left right) → initial = false →
    current pc = callScope left.val right.val (older target.val)

/-- Mathematical labels for a finite layer of a postorder source tape. -/
noncomputable def describeLayer (original : List Instruction) (ordered : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw older : Nat → Graph) (initial : Bool) (pc : Nat) : Graph :=
  match read : original[pc]? with
  | none | some .Empty => .empty
  | some .Unit => .unit
  | some (.Equation left right) => .equation (term left) (term right)
  | some (.Domain guard) => .domain (term guard)
  | some (.Call target left right) => if initial then raw pc else callScope left.val right.val (older target.val)
  | some (.Choice left right) =>
    have _bounds := ordered pc _ read
    .choice (describeLayer original ordered term raw older initial left.val)
      (describeLayer original ordered term raw older initial right.val)
  | some (.Both left right) =>
    have _bounds := ordered pc _ read
    .both (describeLayer original ordered term raw older initial left.val)
      (describeLayer original ordered term raw older initial right.val)
  | some (.Hide count body) =>
    have _bound := ordered pc _ read
    .hide count.val (describeLayer original ordered term raw older initial body.val)
termination_by pc
decreasing_by
  · exact _bounds.1
  · exact _bounds.2
  · exact _bounds.1
  · exact _bounds.2
  · exact _bound

private theorem describeLayer_at (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw older : Nat → Graph) (initial : Bool) (pc : Nat) (code : Instruction)
    (read : original[pc]? = some code) :
    describeLayer original order term raw older initial pc =
      match code with
      | .Empty => .empty
      | .Unit => .unit
      | .Equation left right => .equation (term left) (term right)
      | .Domain guard => .domain (term guard)
      | .Call target left right => if initial then raw pc else callScope left.val right.val (older target.val)
      | .Choice left right => .choice (describeLayer original order term raw older initial left.val)
          (describeLayer original order term raw older initial right.val)
      | .Both left right => .both (describeLayer original order term raw older initial left.val)
          (describeLayer original order term raw older initial right.val)
      | .Hide count body => .hide count.val (describeLayer original order term raw older initial body.val) := by
  conv_lhs => rw [describeLayer]
  split <;> simp_all
  all_goals first
  | subst code; rfl
  | rename_i hit
    cases Option.some.inj (read.symm.trans hit)
    rfl

theorem describe_layer_layout (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw older : Nat → Graph) (initial : Bool) (source : SourceTape term raw original) :
    LayerLayout term original older (describeLayer original order term raw older initial) initial := by
  constructor
  · intro pc code read unchanged
    have shape := source pc code read
    have label := describeLayer_at original order term raw older initial pc code read
    cases code with
    | Empty =>
      apply SourceCell.terminal
      rw [label]
      exact .empty
    | Unit =>
      apply SourceCell.terminal
      rw [label]
      exact .unit
    | Equation left right =>
      apply SourceCell.terminal
      rw [label]
      exact .equation _ _
    | Domain guard =>
      apply SourceCell.terminal
      rw [label]
      exact .domain _
    | Call target left right =>
      have opaqueCall : initial = true := by cases initial <;> simp_all [targetAt]
      cases shape with
      | terminal impossible => cases impossible
      | call rawCall =>
        rename_i declaration
        refine .call (callee := declaration) ?_
        rw [label, opaqueCall]
        exact rawCall
    | Choice left right =>
      have bounds : left.val < pc ∧ right.val < pc := order pc _ read
      exact .choice bounds.1 bounds.2 label
    | Both left right =>
      have bounds : left.val < pc ∧ right.val < pc := order pc _ read
      exact .both bounds.1 bounds.2 label
    | Hide count body =>
      have bound : body.val < pc := order pc _ read
      exact .hide bound label
  · intro pc target left right read opened
    simpa [opened] using describeLayer_at original order term raw older initial pc (.Call target left right) read

noncomputable def describedLayers (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) : Nat → Nat → Graph
  | 0 => describeLayer original order term raw raw true
  | depth + 1 => describeLayer original order term raw (describedLayers original order term raw depth) false

theorem described_layers_layout (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) (source : SourceTape term raw original) (depth : Nat) :
    LayerLayout term original (if depth = 0 then raw else describedLayers original order term raw (depth - 1))
      (describedLayers original order term raw depth) (decide (depth = 0)) := by
  cases depth with
  | zero => exact describe_layer_layout original order term raw raw true source
  | succ depth => exact describe_layer_layout original order term raw (describedLayers original order term raw depth) false source

def CallPortsAt (term : Usize → Pat) (original : List Instruction) (ports : List (Option cut_scope.Ports)) : Prop :=
  ∀ (pc : Nat) (target left right : Usize), original[pc]? = some (plan.Instruction.Call target left right) →
    ∃ prepared, ports[pc]? = some (some prepared) ∧ PortTerms term prepared left.val right.val

private theorem terminal_same {term : Usize → Pat} {code : Instruction} {a b : Graph}
    (first : Terminal term code a) (second : Terminal term code b) : a = b := by
  cases first <;> cases second <;> rfl

private theorem terminal_no_target {term : Usize → Pat} {code : Instruction} {g : Graph}
    (terminal : Terminal term code g) (initial : Bool) : targetAt code initial = none := by
  cases terminal <;> cases initial <;> rfl

private theorem terminal_of {term : Usize → Pat} {graphs : Nat → Graph} {pc : Nat} {code : Instruction} {g : Graph}
    (leaf : Terminal term code g) (source : SourceCell term graphs pc code) : Terminal term code (graphs pc) := by
  cases leaf <;> cases source <;> assumption

theorem LayerLayout.keeps_call_free {term : Usize → Pat} {original : List Instruction} {raw older graphs : Nat → Graph}
    {initial : Bool} (layout : LayerLayout term original older graphs initial) (source : SourceTape term raw original)
    (pc : Nat) (inside : pc < original.length) (free : CallFree (raw pc)) : graphs pc = raw pc := by
  induction pc using Nat.strong_induction_on with
  | h pc earlier =>
    have existsCode : ∃ code, original[pc]? = some code := ⟨original[pc], List.getElem?_eq_getElem inside⟩
    obtain ⟨instruction, read⟩ := existsCode
    have rawShape := source pc instruction read
    have structural : targetAt instruction initial = none := by
      cases rawShape with
      | terminal leaf => exact terminal_no_target leaf initial
      | call shape => rw [shape] at free; exact False.elim free
      | choice => cases initial <;> rfl
      | both => cases initial <;> rfl
      | hide => cases initial <;> rfl
    have stageShape := layout.structural pc instruction read structural
    cases rawShape with
    | terminal leaf => exact terminal_same (terminal_of leaf stageShape) leaf
    | call shape => rw [shape] at free; exact False.elim free
    | choice left right shape =>
      cases stageShape with
      | terminal impossible => cases impossible
      | choice _ _ actual =>
        rw [shape] at free
        rw [actual, shape]
        exact congrArg₂ Graph.choice (earlier _ left (left.trans inside) free.1) (earlier _ right (right.trans inside) free.2)
    | both left right shape =>
      cases stageShape with
      | terminal impossible => cases impossible
      | both _ _ actual =>
        rw [shape] at free
        rw [actual, shape]
        exact congrArg₂ Graph.both (earlier _ left (left.trans inside) free.1) (earlier _ right (right.trans inside) free.2)
    | hide bound shape =>
      cases stageShape with
      | terminal impossible => cases impossible
      | hide _ actual =>
        rw [shape] at free
        rw [actual, shape, earlier _ bound (bound.trans inside) free]

theorem CutAt.of_layout (state : open_calls.CompletionLayers) (original nodes : List Instruction)
    (portTable : List (Option cut_scope.Ports)) (term : Usize → Pat) (M : Interp) (raw older graphs : Nat → Graph)
    (index : Usize) (code : Instruction) (read : original[index.val]? = some code)
    (source : SourceTape term raw original) (layout : LayerLayout term original older graphs (decide (state.previous.val.length = 0)))
    (ports : CallPortsAt term original portTable) (targets : CallTargetsAt original) (kept : original <+: nodes)
    (flags : FlagsAt raw state.source_has_call.val) (position : index.val = state.current.val.length)
    (olderSize : state.previous.val.length = 0 ∨ state.previous.val.length = original.length)
    (previous : KnownSplits term M nodes older state.previous.val) (current : KnownSplits term M nodes graphs state.current.val)
    (empty : At term M nodes open_calls.EMPTY (fun _ => False)) :
    CutAt state nodes portTable term M index code (graphs index.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro stored
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have free := flags index.val stored
    rw [layout.keeps_call_free source index.val inside free]
    exact reuse_source source kept empty index inside free
  · intro regular
    exact known_operands read (layout.structural index.val code read regular) kept position current
  · intro target opens
    have earlier : state.previous.val.length ≠ 0 := by
      intro initial
      simp [targetAt, initial] at opens
    cases code <;> simp [targetAt, earlier] at opens
    case Call targetAddr left right =>
      subst targetAddr
      obtain ⟨boundary, portRead, decodes⟩ := ports index.val target left right read
      have bound : target.val < state.previous.val.length := by
        rw [olderSize.resolve_left earlier]
        exact targets index.val target left right read
      let partition := state.previous.val[target.val]'bound
      have recorded : state.previous.val[target.val]? = some partition := List.getElem?_eq_getElem bound
      refine ⟨boundary, older target.val, partition, left.val, right.val, portRead, recorded, decodes, ?_,
        previous target.val partition recorded⟩
      exact layout.call index.val target left right read (by simp [earlier])

private def ReadsTape (plan : DecodedPlan) (term : Usize → Pat) (nodes : List Instruction) : Prop :=
  ∀ (pc : Nat), plan.nodes[pc]? = (nodes[pc]?).map (GraphLowering.decodeInstruction term)

private theorem native_cell {plan : DecodedPlan} {term : Usize → Pat} {nodes : List Instruction}
    (reads : ReadsTape plan term nodes) {pc : Nat} {code : DecodedInstruction}
    (read : plan.nodes[pc]? = some code) : ∃ raw, nodes[pc]? = some raw ∧ GraphLowering.decodeInstruction term raw = code := by
  rw [reads pc] at read
  exact Option.map_eq_some_iff.mp read

private theorem call_free_label {plan : DecodedPlan} {term : Usize → Pat} {nodes : List Instruction} {raw : Nat → Graph}
    (reads : ReadsTape plan term nodes) (source : SourceTape term raw nodes) {pc : Nat} {g : Graph}
    (compiled : plan.Encoded pc g) (free : CallFree g) : pc < nodes.length ∧ raw pc = g := by
  induction compiled with
  | empty read =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    exact terminal_same (terminal_of .empty (source _ _ stored)) .empty
  | unit read =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    exact terminal_same (terminal_of .unit (source _ _ stored)) .unit
  | equation read =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    exact terminal_same (terminal_of (.equation _ _) (source _ _ stored)) (.equation _ _)
  | domain read =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    exact terminal_same (terminal_of (.domain _) (source _ _ stored)) (.domain _)
  | call => exact False.elim free
  | choice read _ _ left right =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    have shape := source _ _ stored
    cases shape with
    | terminal leaf => cases leaf
    | choice _ _ label => exact label.trans (congrArg₂ Graph.choice (left free.1).2 (right free.2).2)
  | both read _ _ left right =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    have shape := source _ _ stored
    cases shape with
    | terminal leaf => cases leaf
    | both _ _ label => exact label.trans (congrArg₂ Graph.both (left free.1).2 (right free.2).2)
  | hide read _ body =>
    obtain ⟨code, stored, same⟩ := native_cell reads read
    refine ⟨(List.getElem?_eq_some_iff.mp stored).1, ?_⟩
    cases code <;> cases same
    have shape := source _ _ stored
    cases shape with
    | terminal leaf => cases leaf
    | hide _ label => exact label.trans (congrArg (Graph.hide _) (body free).2)

private theorem span_call_free (left right : Nat) (span : Span) : CallFree (compileWith left right (.span span)) := by
  rw [compileWith_span_eq]
  simp only [CallFree, true_and]
  generalize slots : (span.l.vars ++ span.r.vars ++ span.c.flatMap Term.vars).eraseDups = locals
  induction span.c with
  | nil => trivial
  | cons c cs ih => exact ⟨trivial, ih⟩

private theorem call_free_layer {plan : DecodedPlan} {term : Usize → Pat} {nodes : List Instruction}
    {raw older layer : Nat → Graph} {initial : Bool} {pc : Nat} {g : Graph}
    (reads : ReadsTape plan term nodes) (source : SourceTape term raw nodes)
    (layout : LayerLayout term nodes older layer initial) (encoded : plan.Encoded pc g) (free : CallFree g)
    (M : Interp) : SameCut M (layer pc) g := by
  obtain ⟨inside, label⟩ := call_free_label reads source encoded free
  have sourceFree : CallFree (raw pc) := label.symm ▸ free
  rw [layout.keeps_call_free source pc inside sourceFree, label]
  exact .refl _ _

/-- The labels of the indexed source compiler's tape give the pinned uniform
unfolding for both finite variants and for its remaining call-dependent branches. -/
private theorem source_layer_at (plan : DecodedPlan) (term : Usize → Pat) (nodes : List Instruction)
    (order : GraphLowering.Postorder nodes) (raw : Nat → Graph) (reads : ReadsTape plan term nodes)
    (source : SourceTape term raw nodes) (P : Program)
    (bodies : ∀ decl, plan.Encoded (plan.body decl) (compileGraph (P.body decl)))
    (M : Interp) (depth : Nat)
    (preceding : ∀ earlier, depth = earlier + 1 → ∀ q left right pc, plan.Encoded pc (compileWith left right q) →
      SameCut M (describedLayers nodes order term raw earlier pc) (compileWith left right (unfoldN P earlier q)))
    (q : Rel) (left right pc : Nat) (encoded : plan.Encoded pc (compileWith left right q)) :
    SameCut M (describedLayers nodes order term raw depth pc) (compileWith left right (unfoldN P depth q)) := by
  have layout := described_layers_layout nodes order term raw source depth
  induction q generalizing left right pc with
  | zero =>
    rw [unfoldN_zero]
    exact call_free_layer reads source layout encoded trivial M
  | span s =>
    rw [unfoldN_span]
    exact call_free_layer reads source layout encoded (span_call_free left right s) M
  | conv q ih =>
    rw [unfoldN_conv]
    exact ih right left pc encoded
  | or lhs rhs lhsInd rhsInd =>
    cases encoded with
    | choice atChoice lhsAt rhsAt =>
      obtain ⟨code, stored, same⟩ := native_cell reads atChoice
      cases code <;> cases same
      have atLayer := layout.structural pc _ stored (by cases depth <;> rfl)
      cases atLayer with
      | terminal impossible => cases impossible
      | choice _ _ label =>
        rw [label, unfoldN_or]
        exact (lhsInd left right _ lhsAt).choice (rhsInd left right _ rhsAt)
  | and lhs rhs lhsInd rhsInd =>
    cases encoded with
    | both atBoth lhsAt rhsAt =>
      obtain ⟨code, stored, same⟩ := native_cell reads atBoth
      cases code <;> cases same
      have atLayer := layout.structural pc _ stored (by cases depth <;> rfl)
      cases atLayer with
      | terminal impossible => cases impossible
      | both _ _ label =>
        rw [label, unfoldN_and]
        exact (lhsInd left right _ lhsAt).both (rhsInd left right _ rhsAt)
  | seq lhs rhs lhsInd rhsInd =>
    cases encoded with
    | hide atHide inside =>
      obtain ⟨code, hid, same⟩ := native_cell reads atHide
      cases code
      case' Hide count node =>
        obtain ⟨countEq, nodeEq⟩ := DecodedInstruction.hide.inj same
        have atLayer := layout.structural pc _ hid (by cases depth <;> rfl)
        cases atLayer with
        | terminal impossible => cases impossible
        | hide _ header =>
          rw [header, countEq, nodeEq, unfoldN_seq]
          apply SameCut.hide
          cases inside with
          | both atBoth lhsAt rhsAt =>
            obtain ⟨code, stored, same⟩ := native_cell reads atBoth
            cases code <;> cases same
            have atLayer := layout.structural _ _ stored (by cases depth <;> rfl)
            cases atLayer with
            | terminal impossible => cases impossible
            | both _ _ label =>
              rw [label]
              exact (lhsInd (left + 1) 0 _ lhsAt).both (rhsInd 0 (right + 1) _ rhsAt)
      all_goals cases same
  | call decl =>
    cases encoded with
    | call atCall =>
      obtain ⟨code, stored, same⟩ := native_cell reads atCall
      cases code
      case' Call target lhs rhs =>
        obtain ⟨atTarget, atLeft, atRight⟩ := DecodedInstruction.call.inj same
        cases depth with
        | zero =>
          have atLayer := layout.structural pc _ stored rfl
          cases atLayer with
          | terminal impossible => cases impossible
          | call label =>
            rw [label, atLeft, atRight]
            exact SameCut.open_call M _ _ _ _
        | succ depth =>
          have atLayer := layout.call pc target lhs rhs stored (by simp)
          rw [atLayer, atTarget, atLeft, atRight, unfoldN_call]
          have previous := preceding depth rfl (P.body decl) 0 1 (plan.body decl) (bodies decl)
          exact (previous.call_scope left right).trans (scoped_call_compile M _ left right)
      all_goals cases same

private theorem source_layer_matches (plan : DecodedPlan) (term : Usize → Pat) (nodes : List Instruction)
    (order : GraphLowering.Postorder nodes) (raw : Nat → Graph) (reads : ReadsTape plan term nodes)
    (source : SourceTape term raw nodes) (P : Program)
    (bodies : ∀ decl, plan.Encoded (plan.body decl) (compileGraph (P.body decl))) (M : Interp) (depth : Nat) :
    ∀ q left right pc, plan.Encoded pc (compileWith left right q) →
      SameCut M (describedLayers nodes order term raw depth pc) (compileWith left right (unfoldN P depth q)) := by
  induction depth with
  | zero =>
    exact source_layer_at plan term nodes order raw reads source P bodies M 0 (fun _ impossible => by omega)
  | succ depth ih =>
    exact source_layer_at plan term nodes order raw reads source P bodies M (depth + 1)
      (fun earlier last => by
        have same : earlier = depth := by omega
        subst earlier
        exact ih)

/-- Read the mathematical label of the compiler's actual query address. -/
theorem compiled_layer_matches (nodes : alloc.vec.Vec Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan nodes root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder nodes.val) (source : SourceTape term raw nodes.val) (M : Interp) (depth : Nat) :
    SameCut M (describedLayers nodes.val order term raw depth root.val) (compileGraph (unfoldN P depth q)) :=
  source_layer_matches _ term nodes.val order raw (GraphProgramDriver.decodePlan_read nodes root roots term P.sorts)
    source P compiled.bodies M depth q 0 1 root.val compiled.root

/-- A retained layer derives only source assignments. Soundness uses the
call-free partition, regardless of why the controller accepted the layer. -/
theorem layer_backing_at
    (original : alloc.vec.Vec Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (source : (GraphProgramDriver.decodePlan original root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder original.val) (sourceTape : SourceTape term raw original.val)
    (M : Interp) (depth : Nat) {live : DecodedPlan} (liveSource : live.SourceAt P q)
    {nodes : List Instruction} (reads : GraphLowering.DecodesTape live term nodes)
    {retained : Usize} (producer : GraphOpenCalls.At term M nodes retained
      ((describedLayers original.val order term raw depth root.val).holds M ⊥))
    {target : ScopedEngineCorrect.Demand} (atRoot : target.pc = live.root) {σ : Assignment} :
    BackingAt live M target retained.val σ := by
  intro stage supported
  have held := (producer live reads stage σ).mp supported.2
  have aligned := compiled_layer_matches original root roots term raw P q source order sourceTape M depth
  have clean := (aligned.ordinary ⊥ σ).mp held
  let expanded := EpochNormalize.unfoldN P depth q
  have witnessed : (σ 0, σ 1) ∈ P.semAt M expanded :=
    (compileWith_holds M (P.meaningAt M) expanded 0 1 σ).mp
      ((compileGraph expanded).holds_mono M bot_le σ clean)
  have same : P.semAt M expanded = P.semAt M q := by
    rw [P.semAt_eq, P.semAt_eq, EpochNormalize.sem_unfoldN]
  rw [same] at witnessed
  rw [atRoot]
  exact live.derives_of_source_holds liveSource.bodies liveSource.root M
    ((compileWith_holds M (P.meaningAt M) q 0 1 σ).mpr witnessed)

/-- The retained instruction of an installed root completion layer, read
from the same tape as the live source plan. -/
structure RetainedLayerAt (live : DecodedPlan) (M : Interp) (retained root : Usize) where
  program : Program
  query : Rel
  original : alloc.vec.Vec Instruction
  roots : GraphSpanDriver.Roots
  term : Usize → Pat
  raw : Nat → Graph
  compiled : (GraphProgramDriver.decodePlan original root roots term program.sorts).SourceAt program query
  order : GraphLowering.Postorder original.val
  sourceTape : SourceTape term raw original.val
  depth : Nat
  liveSource : live.SourceAt program query
  atRoot : root.val = live.root
  nodes : List Instruction
  reads : GraphLowering.DecodesTape live term nodes
  producer : GraphOpenCalls.At term M nodes retained
    ((describedLayers original.val order term raw depth root.val).holds M ⊥)

theorem RetainedLayerAt.backing {live : DecodedPlan} {M : Interp} {retained root : Usize}
    (layer : RetainedLayerAt live M retained root) (key : DemandSemantics.Bindings) (σ : Assignment) :
    BackingAt live M ⟨root.val, key⟩ retained.val σ :=
  layer_backing_at layer.original root layer.roots layer.term layer.raw layer.program layer.query
    layer.compiled layer.order layer.sourceTape M layer.depth layer.liveSource layer.reads layer.producer layer.atRoot

theorem compiled_layer_final (nodes : alloc.vec.Vec Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan nodes root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder nodes.val) (source : SourceTape term raw nodes.val) (M : Interp) (depth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true) (σ : Assignment) :
    (¬ Possible M (describedLayers nodes.val order term raw depth root.val) σ) ∧
      ((describedLayers nodes.val order term raw depth root.val).holds M ⊥ σ ↔
        (compileGraph q).holds M (P.meaningAt M) σ) := by
  have aligned := compiled_layer_matches nodes root roots term raw P q compiled order source M depth
  exact ⟨fun marked => OpenCalls.reference_final_refutes P q depth M 0 1 σ final ((aligned.marked σ).mp marked),
    (aligned.ordinary ⊥ σ).trans (OpenCalls.reference_final_exact P q depth M 0 1 σ final)⟩

/-- Any empty upper certificate selects an exact retained layer for the compiled root. -/
theorem compiled_layer_refutation (nodes : alloc.vec.Vec Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan nodes root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder nodes.val) (source : SourceTape term raw nodes.val) (M : Interp) (depth : Nat)
    (key : DemandSemantics.Bindings) (empty : ∀ σ, DemandSemantics.Holds key σ →
      ¬ Possible M (describedLayers nodes.val order term raw depth root.val) σ)
    (σ : Assignment) (requested : DemandSemantics.Holds key σ) :
    (describedLayers nodes.val order term raw depth root.val).holds M ⊥ σ ↔
      (compileGraph q).holds M (P.meaningAt M) σ := by
  have aligned := compiled_layer_matches nodes root roots term raw P q compiled order source M depth
  exact (aligned.ordinary ⊥ σ).trans (OpenCalls.unfolded_exact_of_empty P q depth M 0 1 key
    (fun values holds used => empty values holds ((aligned.marked values).mpr used)) σ requested)

def RecordedLayer (term : Usize → Pat) (M : Interp) (graphs : Nat → Graph) (nodes : List Instruction)
    (index root : Usize) (count : Nat) (before after : open_calls.CompletionLayers)
    (progress : open_calls.LayerProgress) : Prop :=
  match progress with
  | .Working => after.previous = before.previous ∧ after.current.val.length = index.val + 1 ∧
      after.current.val.length < count ∧ KnownSplits term M nodes graphs after.current.val
  | .Ready probe => after.current.val = [] ∧ after.previous.val.length = count ∧
      KnownSplits term M nodes graphs after.previous.val ∧
      ∃ partition, after.previous.val[root.val]? = some partition ∧
        probe.without_calls = partition.without_calls ∧ probe.with_call = partition.with_call ∧
        SplitAt term M nodes (graphs root.val) partition

/-- Both addresses passed to the scheduler by a finished layer have finite
producer dependencies in the real tape, including every reused source cell. -/
theorem RecordedLayer.ready_producers {term : Usize → Pat} {M : Interp} {graphs : Nat → Graph}
    {nodes : List Instruction} {index root : Usize} {count : Nat}
    {before after : open_calls.CompletionLayers} {probe : open_calls.CompletionProbe}
    (ready : RecordedLayer term M graphs nodes index root count before after (.Ready probe)) :
    FiniteAt nodes probe.with_call.val ∧ FiniteAt nodes probe.without_calls.val := by
  obtain ⟨_, _, _, partition, _, retained, upper, exactAt⟩ := ready
  exact ⟨upper.symm ▸ exactAt.withCall.finite, retained.symm ▸ exactAt.withoutCalls.finite⟩

private theorem append_known {term : Usize → Pat} {M : Interp} {nodes : List Instruction} {graphs : Nat → Graph}
    {known : List open_calls.Split} {split : open_calls.Split} (before : KnownSplits term M nodes graphs known)
    (now : SplitAt term M nodes (graphs known.length) split) : KnownSplits term M nodes graphs (known ++ [split]) := by
  intro pc partition read
  by_cases prior : pc < known.length
  · exact before pc partition ((List.getElem?_append_left prior).symm.trans read)
  · have inside := (List.getElem?_eq_some_iff.mp read).1
    simp at inside
    have last : pc = known.length := by omega
    subst pc
    rw [List.getElem?_concat_length] at read
    cases Option.some.inj read
    exact now

/-- A scheduler credit records one source instruction and rotates only after the final source slot. -/
theorem step_spec (state : open_calls.CompletionLayers) (nodes : alloc.vec.Vec Instruction)
    (original : List Instruction) (ports : Slice (Option cut_scope.Ports)) (root : Usize)
    (term : Usize → Pat) (M : Interp) (raw older graphs : Nat → Graph)
    (source : SourceTape term raw original) (kept : original <+: nodes.val)
    (layout : LayerLayout term original older graphs (decide (state.previous.val.length = 0)))
    (callPorts : CallPortsAt term original ports.val) (targets : CallTargetsAt original)
    (count : ports.val.length = original.length) (rootInside : root.val < ports.val.length)
    (cursor : state.current.val.length < ports.val.length)
    (flagCursor : state.current.val.length ≤ state.source_has_call.val.length)
    (flagWithin : state.source_has_call.val.length ≤ ports.val.length)
    (flags : FlagsAt raw state.source_has_call.val)
    (olderSize : state.previous.val.length = 0 ∨ state.previous.val.length = original.length)
    (previous : KnownSplits term M nodes.val older state.previous.val)
    (known : KnownSplits term M nodes.val graphs state.current.val)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (holeAt : ∀ hole, state.hole = some hole → At term M nodes.val hole (fun _ => True))
    (room : nodes.val.length + 16 ≤ Usize.max) :
    open_calls.CompletionLayers.step state nodes ports root ⦃ (result, next, after) =>
      ∃ done, result = some done ∧ nodes.val <+: after.val ∧ FlagsAt raw next.source_has_call.val ∧
        next.source_has_call.val.length ≤ ports.val.length ∧
        next.current.val.length ≤ next.source_has_call.val.length ∧
        ∃ hole, next.hole = some hole ∧ At term M after.val hole (fun _ => True) ∧
          RecordedLayer term M graphs after.val state.current.len root ports.val.length state next done.progress ∧
            ReferenceGrowth nodes.val after.val ⦄ := by
  have openHole : (match state.hole with
    | none => do
      let (hole, next) ← lowering.emit nodes .Unit
      ok (hole, next, hole)
    | some hole => ok (hole, nodes, hole)) ⦃ (saved, next, hole) =>
      saved = hole ∧ nodes.val <+: next.val ∧ next.val.length ≤ nodes.val.length + 1 ∧
      At term M next.val hole (fun _ => True) ∧ ReferenceGrowth nodes.val next.val ⦄ := by
    cases existing : state.hole with
    | some hole => exact (WP.spec_ok _).mpr ⟨rfl, List.prefix_refl _, by omega, holeAt hole existing, .refl _⟩
    | none =>
      step with GraphLowering.emit_spec nodes .Unit (by omega) as ⟨hole, next, address, appended⟩
      have stored : next.val[hole.val]? = some .Unit := by
        rw [appended, address, List.getElem?_concat_length]
      exact ⟨⟨[.Unit], appended.symm⟩, by simp [appended], unit_at stored,
        (ReferenceGrowth.refl _).snoc appended trivial (by nofun)⟩
  unfold open_calls.CompletionLayers.step
  step with openHole as ⟨saved, based, hole, same, extended, growing, unrestricted, holeRefs⟩
  subst saved
  let index := state.current.len
  have indexAt : index.val = state.current.val.length := by simp [index]
  have inside : index.val < original.length := by omega
  have originalKept := kept.trans extended
  have inTape : index.val < based.val.length := inside.trans_le originalKept.length_le
  step with alloc.vec.Vec.index_usize_spec based index inTape as ⟨code, read⟩
  have stored : original[index.val]? = some code := by
    obtain ⟨extra, tapeRead⟩ := originalKept
    have found := List.getElem?_eq_some_iff.mpr ⟨inTape, read.symm⟩
    rw [← tapeRead, List.getElem?_append_left inside] at found
    exact found
  have rawCell := source _ _ stored
  step with flags_step_spec state.source_has_call term raw index code ports.val.length ports.property rawCell flags
    (by omega) (by omega) flagWithin as ⟨nextFlags, flagInside, flagsBound, flagsExact⟩
  have chosen := CutAt.of_layout {state with hole := some hole, source_has_call := nextFlags} original based.val
    ports.val term M raw older graphs index code stored source layout callPorts targets originalKept flagsExact indexAt olderSize
    (fun pc partition read => (previous pc partition read).extend extended)
    (fun pc partition read => (known pc partition read).extend extended) (empty.extend extended)
  step with cut_instruction_spec {state with source_has_call := nextFlags, hole := some hole}
    based ports term M index hole code (graphs index.val) chosen flagInside (by omega)
    (empty.extend extended) unrestricted as ⟨result, after, split, joins, ready, more, _, meaning, cutRefs⟩
  subst result
  simp only [open_calls.CompletionLayers.append_cut]
  step with alloc.vec.Vec.push_spec state.current split (by omega) as ⟨current, appended⟩
  have nowLen : current.val.length = index.val + 1 := by simp [appended, indexAt]
  have allKnown : KnownSplits term M after.val graphs current.val := by
    rw [appended]
    exact append_known (fun pc partition seen => (known pc partition seen).extend (extended.trans more))
      (by simpa only [alloc.vec.Vec.len_val] using meaning)
  split
  · simp only [Std.bind_ok]
    have still : current.val.length < ports.val.length := by scalar_tac
    have position : current.val.length ≤ nextFlags.val.length := by
      rw [nowLen]
      exact flagInside
    exact (WP.spec_ok _).mpr ⟨_, rfl, extended.trans more, flagsExact, flagsBound, position, hole, rfl,
      unrestricted.extend more, ⟨rfl, nowLen, still, allKnown⟩, holeRefs.trans cutRefs⟩
  · simp only [Std.bind_assoc]
    have endOfLayer : current.val.length = ports.val.length := by scalar_tac
    apply WP.spec_bind (finish_layer_spec current state.previous root (by omega))
    rintro ⟨probe, next, retained⟩ ⟨newEmpty, rfl, partition, found, exactFinite, exactMarked⟩
    change Std.bind (.ok ((_ : open_calls.LayerStep), (_ : open_calls.CompletionLayers))) _ ⦃ _ ⦄
    simp only [Std.bind_ok]
    have position : next.val.length ≤ nextFlags.val.length := by simp [newEmpty]
    exact (WP.spec_ok _).mpr ⟨_, rfl, extended.trans more, flagsExact, flagsBound, position, hole, rfl,
      unrestricted.extend more, ⟨newEmpty, endOfLayer, allKnown, partition, found, exactFinite, exactMarked,
        allKnown _ _ found⟩, holeRefs.trans cutRefs⟩

/-- The resumable builder retains the preceding layer and the processed
prefix of the current one. The depth labels proofs of the native state. -/
structure DescribedStateAt (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) (M : Interp) (depth : Nat)
    (nodes : List Instruction) (state : open_calls.CompletionLayers) : Prop where
  tape : original <+: nodes
  position : state.current.val.length < original.length
  flagCursor : state.current.val.length ≤ state.source_has_call.val.length
  flagBound : state.source_has_call.val.length ≤ original.length
  flags : FlagsAt raw state.source_has_call.val
  olderSize : state.previous.val.length = if depth = 0 then 0 else original.length
  previous : KnownSplits term M nodes
    (if depth = 0 then raw else describedLayers original order term raw (depth - 1)) state.previous.val
  current : KnownSplits term M nodes (describedLayers original order term raw depth) state.current.val
  empty : At term M nodes open_calls.EMPTY (fun _ => False)
  hole : ∀ handle, state.hole = some handle → At term M nodes handle (fun _ => True)

theorem DescribedStateAt.extend {original before after : List Instruction}
    {order : GraphLowering.Postorder original} {term : Usize → Pat} {raw : Nat → Graph}
    {M : Interp} {depth : Nat} {cursor : open_calls.CompletionLayers}
    (described : DescribedStateAt original order term raw M depth before cursor)
    (kept : before <+: after) :
    DescribedStateAt original order term raw M depth after cursor :=
  { described with
    tape := described.tape.trans kept
    previous := fun pc split found => (described.previous pc split found).extend kept
    current := fun pc split found => (described.current pc split found).extend kept
    empty := described.empty.extend kept
    hole := fun handle found => (described.hole handle found).extend kept }

/-- The native cursor remembers the most recent complete layer in
`previous`. That exact root slot supplies the retained certificate. -/
def RetainedLayerAt.of_previous
    (original : alloc.vec.Vec Instruction) (root retained : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (compiled : (GraphProgramDriver.decodePlan original root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder original.val) (source : SourceTape term raw original.val)
    (M : Interp) {live : DecodedPlan} (liveSource : live.SourceAt P q)
    (rootAt : root.val = live.root) {nodes : List Instruction} (reads : GraphLowering.DecodesTape live term nodes)
    {cursor : open_calls.CompletionLayers} {depth : Nat} {split : open_calls.Split}
    (described : DescribedStateAt original.val order term raw M depth nodes cursor)
    (previous : cursor.previous.val[root.val]? = some split)
    (address : split.without_calls = retained) :
    RetainedLayerAt live M retained root := by
  refine ⟨P, q, original, roots, term, raw, compiled, order, source, depth - 1,
    liveSource, rootAt, nodes, reads, ?_⟩
  have positive : depth ≠ 0 := by
    rintro rfl
    have empty : cursor.previous.val = [] := List.length_eq_zero_iff.mp (by simpa using described.olderSize)
    simp [empty] at previous
  have actual := described.previous root.val split previous
  rw [ite_eq_right positive] at actual
  exact address ▸ actual.withoutCalls
theorem retained_instruction_spec (cursor : open_calls.CompletionLayers) (instruction : Usize) :
    rwlog_graph.open_calls.CompletionLayers.retained_instruction cursor instruction ⦃ retained =>
      retained = (cursor.previous.val[instruction.val]?).map open_calls.Split.without_calls ⦄ := by
  unfold rwlog_graph.open_calls.CompletionLayers.retained_instruction
  dsimp only
  split
  · have inside : instruction.val < cursor.previous.val.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec cursor.previous instruction inside as ⟨found, stored⟩
    have selected : cursor.previous.val[instruction.val]? = some found :=
      List.getElem?_eq_some_iff.mpr ⟨inside, stored.symm⟩
    rw [selected]
    rfl
  · have outside : cursor.previous.val.length ≤ instruction.val := by scalar_tac
    simp [List.getElem?_eq_none_iff.mpr outside, WP.spec_ok]


private theorem same_binding_spec (left right : Option (Usize × Usize)) :
    rwlog_graph.demand.same_binding left right ⦃ same => same = true ↔ left = right ⦄ := by
  cases left <;> cases right <;> try simp [rwlog_graph.demand.same_binding, WP.spec_ok]
  case some.some left right =>
    obtain ⟨leftSlot, leftTerm⟩ := left
    obtain ⟨rightSlot, rightTerm⟩ := right
    by_cases slots : leftSlot = rightSlot <;> simp [slots, WP.spec_ok]

private theorem key_equality_spec (left right : demand.GroundKey) :
    rwlog_graph.demand.GroundKey.Insts.CoreCmpPartialEqGroundKey.eq left right ⦃ same => same = true ↔ left = right ⦄ := by
  obtain ⟨leftFirst, leftSecond⟩ := left
  obtain ⟨rightFirst, rightSecond⟩ := right
  unfold rwlog_graph.demand.GroundKey.Insts.CoreCmpPartialEqGroundKey.eq
  refine WP.spec_bind (same_binding_spec leftFirst rightFirst) ?_
  intro same first
  cases same with
  | false =>
    have distinct : leftFirst ≠ rightFirst := fun equal => Bool.noConfusion (first.mpr equal)
    simp [distinct, WP.spec_ok]
  | true =>
    have equal : leftFirst = rightFirst := first.mp rfl
    exact WP.spec_mono (same_binding_spec leftSecond rightSecond) (fun _ known => by simpa [equal] using known)

/-- The executable gate accepts precisely the saved retained instruction
under the root's ground key. -/
theorem accepts_copy_spec (cursor : open_calls.CompletionLayers) (root source : activation.Demand) :
    rwlog_graph.open_calls.CompletionLayers.accepts_copy cursor root source ⦃ accepted =>
      accepted = true ↔ source.key = root.key ∧
        (cursor.previous.val[root.instruction.val]?).map open_calls.Split.without_calls = some source.instruction ⦄ := by
  unfold rwlog_graph.open_calls.CompletionLayers.accepts_copy
  refine WP.spec_bind (retained_instruction_spec cursor root.instruction) ?_
  intro retained lookup
  cases retained with
  | none => simp [← lookup, WP.spec_ok]
  | some instruction =>
    by_cases same : instruction = source.instruction
    · simp only [same]
      exact WP.spec_mono (key_equality_spec source.key root.key) (fun _ checked => by simpa [← lookup, same] using checked)
    · simp [same, ← lookup, WP.spec_ok]

/-- The live compiler cursor is described at the original program root
and on the same tape used by the evaluator. -/
structure LiveLayerAt (live : DecodedPlan) (M : Interp) (root : Usize)
    (nodes : List Instruction) (cursor : open_calls.CompletionLayers) where
  program : Program
  query : Rel
  original : alloc.vec.Vec Instruction
  roots : GraphSpanDriver.Roots
  term : Usize → Pat
  raw : Nat → Graph
  compiled : (GraphProgramDriver.decodePlan original root roots term program.sorts).SourceAt program query
  order : GraphLowering.Postorder original.val
  source : SourceTape term raw original.val
  depth : Nat
  liveSource : live.SourceAt program query
  rootAt : root.val = live.root
  reads : GraphLowering.DecodesTape live term nodes
  described : DescribedStateAt original.val order term raw M depth nodes cursor

/-- The checked native retained address supplies the layer certificate
at the physical source demand. -/
theorem LiveLayerAt.retained {live : DecodedPlan} {M : Interp} {root retained : Usize}
    {nodes : List Instruction} {cursor : open_calls.CompletionLayers}
    (layer : LiveLayerAt live M root nodes cursor)
    (found : (cursor.previous.val[root.val]?).map open_calls.Split.without_calls = some retained) :
    Nonempty (RetainedLayerAt live M retained root) := by
  obtain ⟨split, stored, address⟩ := Option.map_eq_some_iff.mp found
  exact ⟨RetainedLayerAt.of_previous layer.original root retained layer.roots layer.term layer.raw
    layer.program layer.query layer.compiled layer.order layer.source M layer.liveSource layer.rootAt
    layer.reads layer.described stored address⟩


/-- The actual step preserves the described layer invariant and, on a
completed probe, leaves the builder ready for the next depth. -/
theorem step_described_with_references_spec (state : open_calls.CompletionLayers) (nodes : alloc.vec.Vec Instruction)
    (original : List Instruction) (order : GraphLowering.Postorder original)
    (ports : Slice (Option cut_scope.Ports)) (root : Usize) (term : Usize → Pat) (raw : Nat → Graph)
    (M : Interp) (depth : Nat) (source : SourceTape term raw original)
    (callPorts : CallPortsAt term original ports.val) (targets : CallTargetsAt original)
    (count : ports.val.length = original.length) (rootInside : root.val < ports.val.length)
    (known : DescribedStateAt original order term raw M depth nodes.val state)
    (room : nodes.val.length + 16 ≤ Usize.max) :
    open_calls.CompletionLayers.step state nodes ports root ⦃ (result, next, after) =>
      ∃ done, result = some done ∧ nodes.val <+: after.val ∧
        RecordedLayer term M (describedLayers original order term raw depth)
          after.val state.current.len root ports.val.length state next done.progress ∧
        DescribedStateAt original order term raw M
          (match done.progress with | .Working => depth | .Ready _ => depth + 1) after.val next ∧ ReferenceGrowth nodes.val after.val ⦄ := by
  have nonempty : original.length ≠ 0 := by omega
  have initial : (state.previous.val.length = 0) = (depth = 0) := by
    by_cases first : depth = 0 <;> simp [known.olderSize, first, nonempty]
  have previousSize : state.previous.val.length = 0 ∨ state.previous.val.length = original.length := by
    by_cases first : depth = 0 <;> simp [known.olderSize, first]
  have sameFlag : decide (state.previous.val.length = 0) = decide (depth = 0) := by simp [initial]
  have layout : LayerLayout term original
      (if depth = 0 then raw else describedLayers original order term raw (depth - 1))
      (describedLayers original order term raw depth) (decide (state.previous.val.length = 0)) := by
    rw [sameFlag]
    exact described_layers_layout original order term raw source depth
  refine WP.spec_mono (step_spec state nodes original ports root term M raw _ _ source known.tape layout
    callPorts targets count rootInside (by simpa only [count] using known.position)
    known.flagCursor (by simpa only [count] using known.flagBound)
    known.flags previousSize known.previous known.current known.empty known.hole room) ?_
  rintro ⟨result, next, after⟩
    ⟨done, exactResult, extension, flags, flagBound, flagCursor, hole, saved, unit, recorded, references⟩
  have holeAt : ∀ handle, next.hole = some handle → At term M after.val handle (fun _ => True) := by
    intro handle same
    obtain rfl := Option.some.inj (saved.symm.trans same)
    exact unit
  have kept := known.tape.trans extension
  refine ⟨done, exactResult, extension, recorded, ?_, references⟩
  cases progress : done.progress with
  | Working =>
    simp only [RecordedLayer, progress] at recorded
    obtain ⟨samePrior, _, position, allCurrent⟩ := recorded
    refine ⟨kept, count ▸ position, flagCursor, count ▸ flagBound, flags,
      by rw [samePrior]; exact known.olderSize, ?_, allCurrent, known.empty.extend extension, holeAt⟩
    rw [samePrior]
    exact fun pc partition read => (known.previous pc partition read).extend extension
  | Ready probe =>
    simp only [RecordedLayer, progress] at recorded
    obtain ⟨vacant, priorLength, allPrevious, _⟩ := recorded
    refine ⟨kept, by rw [vacant]; simp; omega, flagCursor, count ▸ flagBound, flags, ?_, ?_, ?_,
      known.empty.extend extension, holeAt⟩
    · simpa using priorLength.trans count
    · simpa using allPrevious
    · simp [vacant, KnownSplits]

theorem step_described_spec (state : open_calls.CompletionLayers) (nodes : alloc.vec.Vec Instruction)
    (original : List Instruction) (order : GraphLowering.Postorder original)
    (ports : Slice (Option cut_scope.Ports)) (root : Usize) (term : Usize → Pat) (raw : Nat → Graph)
    (M : Interp) (depth : Nat) (source : SourceTape term raw original)
    (callPorts : CallPortsAt term original ports.val) (targets : CallTargetsAt original)
    (count : ports.val.length = original.length) (rootInside : root.val < ports.val.length)
    (known : DescribedStateAt original order term raw M depth nodes.val state)
    (room : nodes.val.length + 16 ≤ Usize.max) :
    open_calls.CompletionLayers.step state nodes ports root ⦃ (result, next, after) =>
      ∃ done, result = some done ∧ nodes.val <+: after.val ∧
        RecordedLayer term M (describedLayers original order term raw depth)
          after.val state.current.len root ports.val.length state next done.progress ∧
        DescribedStateAt original order term raw M
          (match done.progress with | .Working => depth | .Ready _ => depth + 1) after.val next ⦄ :=
  WP.spec_mono
    (step_described_with_references_spec state nodes original order ports root term raw M depth
      source callPorts targets count rootInside known room)
    (fun _ ⟨done, ready, tape, recorded, cursor, _⟩ => ⟨done, ready, tape, recorded, cursor⟩)

open Aeneas.Std.alloc.vec (Vec)

private theorem bind_returned {A B : Type} {call : Result A} {next : A → Result B} {out : B}
    (returned : Std.bind call next = .ok out) : ∃ value, call = .ok value ∧ next value = .ok out := by
  cases ran : call using Result.cases with
  | ret value =>
    exact ⟨value, rfl, by simpa only [ran, Std.bind_ok] using returned⟩
  | vis effect resume => simp only [ran, Std.bind_vis, vis_not_ok] at returned
  | div => simp only [ran, Std.bind_div, div_not_ok] at returned

private theorem emitted_prefix {nodes after : Vec Instruction} {instruction : Instruction} {address : Usize}
    (ran : lowering.emit nodes instruction = .ok (address, after)) : nodes.val <+: after.val := by
  unfold lowering.emit at ran
  obtain ⟨next, pushed, found⟩ := bind_returned ran
  have same : next = after := congrArg Prod.snd (Result.ok_injective found)
  subst next
  unfold Vec.push at pushed
  dsimp only at pushed
  split at pushed
  · exact ⟨[instruction], by simpa using congrArg (fun v : Vec Instruction => v.val) (Result.ok_injective pushed)⟩
  · simp only [fail_not_ok] at pushed

private theorem linked_prefix {nodes after : Vec Instruction} {il ol ir or body linked : Usize}
    (ran : cut_scope.link nodes il ol ir or body = .ok (linked, after)) : nodes.val <+: after.val := by
  unfold cut_scope.link at ran
  obtain ⟨⟨left, next⟩, lhs, rest⟩ := bind_returned ran
  obtain ⟨⟨right, paired⟩, rhs, rest⟩ := bind_returned rest
  obtain ⟨⟨ports, bound⟩, pair, rest⟩ := bind_returned rest
  obtain ⟨⟨inner, joined⟩, joinedWrite, hidden⟩ := bind_returned rest
  exact (emitted_prefix lhs).trans ((emitted_prefix rhs).trans
    ((emitted_prefix pair).trans ((emitted_prefix joinedWrite).trans (emitted_prefix hidden))))

private theorem lifted_variant_prefix {nodes after : Vec Instruction} {ports : cut_scope.Ports} {body linked : Usize}
    (ran : open_calls.lift_variant nodes ports body = .ok (linked, after)) : nodes.val <+: after.val := by
  unfold open_calls.lift_variant at ran
  split at ran
  · have same : nodes = after := congrArg Prod.snd (Result.ok_injective ran)
    subst after
    exact List.prefix_rfl
  · exact linked_prefix ran

private theorem lifted_split_prefix {nodes after : Vec Instruction} {ports : cut_scope.Ports} {previous out : open_calls.Split}
    (ran : open_calls.lift_split nodes ports previous = .ok (out, after)) : nodes.val <+: after.val := by
  unfold open_calls.lift_split at ran
  obtain ⟨⟨all, next⟩, lifted, rest⟩ := bind_returned ran
  obtain ⟨⟨ready, retained⟩, retainedRun, rest⟩ := bind_returned rest
  have keepsRetained : next.val <+: ready.val := by
    split at retainedRun
    · have same : next = ready := congrArg Prod.fst (Result.ok_injective retainedRun)
      subst ready
      exact List.prefix_rfl
    · obtain ⟨⟨cut, cutNodes⟩, selected, reported⟩ := bind_returned retainedRun
      have same : cutNodes = ready := congrArg Prod.fst (Result.ok_injective reported)
      subst cutNodes
      exact lifted_variant_prefix selected
  have keepsUpper : ready.val <+: after.val := by
    split at rest
    · have same : ready = after := congrArg Prod.snd (Result.ok_injective rest)
      subst after
      exact List.prefix_rfl
    · obtain ⟨⟨cut, cutNodes⟩, selected, reported⟩ := bind_returned rest
      have same : cutNodes = after := congrArg Prod.snd (Result.ok_injective reported)
      subst cutNodes
      exact lifted_variant_prefix selected
  exact (lifted_variant_prefix lifted).trans (keepsRetained.trans keepsUpper)

private theorem cut_structural_prefix {nodes after : Vec Instruction}
    {current : Slice open_calls.Split} {index hole : Usize} {instruction : Instruction}
    {output : open_calls.Split × Vec (Usize × Usize)}
    (ran : open_calls.cut_structural nodes current index instruction hole = .ok (output, after)) :
    nodes.val <+: after.val := by
  unfold open_calls.cut_structural at ran
  obtain ⟨⟨split, builder⟩, _, rest⟩ := bind_returned ran
  obtain ⟨next, append, reported⟩ := bind_returned rest
  have same : next = after := congrArg Prod.snd (Result.ok_injective reported)
  subst next
  unfold Vec.extend_from_slice at append
  split at append
  · obtain ⟨extra, _, reported⟩ := bind_returned append
    exact ⟨extra.val, by simpa using congrArg (fun v : Vec Instruction => v.val) (Result.ok_injective reported)⟩
  · simp only [fail_not_ok] at append

private theorem cut_instruction_prefix {state : open_calls.CompletionLayers} {nodes after : Vec Instruction}
    {ports : Slice (Option cut_scope.Ports)} {index hole : Usize} {instruction : Instruction}
    {out : Option (open_calls.Split × Vec (Usize × Usize))}
    (ran : open_calls.CompletionLayers.cut_instruction state nodes ports index instruction hole = .ok (out, after)) :
    nodes.val <+: after.val := by
  unfold open_calls.CompletionLayers.cut_instruction at ran
  obtain ⟨flag, _, rest⟩ := bind_returned ran
  cases flag with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at rest
    have same : nodes = after := congrArg Prod.snd (Result.ok_injective rest)
    subst after
    exact List.prefix_rfl
  | true =>
    simp only [ite_true] at rest
    obtain ⟨initial, _, rest⟩ := bind_returned rest
    obtain ⟨target, _, rest⟩ := bind_returned rest
    cases target with
    | none =>
      obtain ⟨⟨split, next⟩, cut, reported⟩ := bind_returned rest
      have same : next = after := congrArg Prod.snd (Result.ok_injective reported)
      subst next
      exact cut_structural_prefix cut
    | some target =>
      obtain ⟨boundary, _, rest⟩ := bind_returned rest
      cases boundary with
      | none =>
        have same : nodes = after := congrArg Prod.snd (Result.ok_injective rest)
        subst after
        exact List.prefix_rfl
      | some boundary =>
        obtain ⟨old, _, rest⟩ := bind_returned rest
        obtain ⟨⟨split, next⟩, lifted, reported⟩ := bind_returned rest
        have same : next = after := congrArg Prod.snd (Result.ok_injective reported)
        subst next
        exact lifted_split_prefix lifted

/-- The production layer step only appends instructions. Even a native
refusal can leave the newly installed unit hole in the tape. A returned
step never rewrites a previously issued address. -/
theorem step_tape_prefix {state next : open_calls.CompletionLayers} {nodes after : Vec Instruction}
    {ports : Slice (Option cut_scope.Ports)} {root : Usize} {result : Option open_calls.LayerStep}
    (ran : open_calls.CompletionLayers.step state nodes ports root = .ok (result, next, after)) :
    nodes.val <+: after.val := by
  unfold open_calls.CompletionLayers.step at ran
  obtain ⟨⟨saved, based, hole⟩, opened, rest⟩ := bind_returned ran
  have kept : nodes.val <+: based.val := by
    split at opened
    · obtain ⟨⟨created, written⟩, emitted, reported⟩ := bind_returned opened
      have same : written = based := congrArg (fun x => x.2.1) (Result.ok_injective reported)
      subst written
      exact emitted_prefix emitted
    · have same : nodes = based := congrArg (fun x => x.2.1) (Result.ok_injective opened)
      subst based
      exact List.prefix_rfl
  obtain ⟨code, _, rest⟩ := bind_returned rest
  obtain ⟨flags, _, rest⟩ := bind_returned rest
  obtain ⟨⟨selected, extended⟩, cut, reported⟩ := bind_returned rest
  have newTape := kept.trans (cut_instruction_prefix cut)
  have same : extended = after := by
    cases selected with
    | none => exact congrArg (fun x => x.2.2) (Result.ok_injective reported)
    | some layer =>
      obtain ⟨⟨progress, retained⟩, _, stored⟩ := bind_returned reported
      exact congrArg (fun x => x.2.2) (Result.ok_injective stored)
  exact same ▸ newTape

end RwLogVerified.GraphCompletionLayers
