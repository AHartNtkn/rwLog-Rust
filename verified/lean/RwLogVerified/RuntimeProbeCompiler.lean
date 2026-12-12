import RwLogVerified.RuntimeOpenCalls
import RwLogVerified.RuntimeResumeTrace

/-! The original source tape and the initial native cut supply the
meaning of a local probe retained in a later activation ticket. -/

namespace RwLogVerified.RuntimeProbeCompiler

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime
open rwlog_graph
open GraphOpenCalls (Instruction SourceTape)
open GraphLowering (DecodesTape)
open RuntimeOpenCalls (ProbeContext ResumeAt)

/-- An original instruction can replay every call-free proof of its
source graph. No name-to-target relation is needed at call depth zero. -/
theorem source_without_calls {plan : DecodedPlan} {M : Interp} {term : Usize → Pat}
    {graphs : Nat → Graph} {source : List Instruction}
    (sourceAt : SourceTape term graphs source) (reads : DecodesTape plan term source)
    {pc : Nat} (inside : pc < source.length) (σ : Assignment) :
    (graphs pc).holds M ⊥ σ → plan.DerivesWithin M 0 pc σ := by
  induction pc using Nat.strong_induction_on generalizing σ with
  | h pc previous =>
    obtain ⟨code, raw⟩ : ∃ code, source[pc]? = some code := ⟨source[pc], List.getElem?_eq_getElem inside⟩
    have instruction := reads _ _ raw
    intro held
    cases sourceAt _ _ raw with
    | terminal leaf =>
      generalize graphs pc = graph at leaf held
      cases leaf with
      | empty => exact False.elim held
      | unit => exact .unit instruction
      | equation left right => exact .equation instruction held
      | domain guard => exact .domain instruction held
    | call read => simp [read, Graph.holds] at held
    | choice leftPrior rightPrior read =>
      rw [read] at held
      rcases held with left | right
      · exact .choiceLeft instruction (previous _ leftPrior (leftPrior.trans inside) σ left)
      · exact .choiceRight instruction (previous _ rightPrior (rightPrior.trans inside) σ right)
    | both leftPrior rightPrior read =>
      rw [read] at held
      exact .both instruction (previous _ leftPrior (leftPrior.trans inside) σ held.1)
        (previous _ rightPrior (rightPrior.trans inside) σ held.2)
    | hide bodyPrior read =>
      rw [read] at held
      obtain ⟨values, found⟩ := held
      exact .hide (χ := values) instruction (previous _ bodyPrior (bodyPrior.trans inside) _ found)

/-- The native compiler retains the probe array and appends the cut
instructions to the original ordered source tape. -/
structure Built where
  original : Slice Instruction
  term : Usize → Pat
  result : Option open_calls.Cut
  ordered : GraphLowering.Postorder original.val
  empty : original.val[rwlog_native_graph.open_calls.EMPTY.val]? = some .Empty
  room : original.val.length + (1 + 5 * original.val.length) ≤ Usize.max
  called : rwlog_native_graph.open_calls.build original = .ok result

def Built.probes (compiled : Built) : List (Option open_calls.CompletionProbe) :=
  (compiled.result.map (fun cut => cut.probes.val)).getD []

def Built.tape (compiled : Built) : List Instruction :=
  compiled.original.val ++ (compiled.result.map (fun cut => cut.instructions.val)).getD []

theorem Built.reads_extend (compiled : Built) {before after : DecodedPlan}
    (reads : DecodesTape before compiled.term compiled.tape)
    (kept : before.nodes.toList <+: after.nodes.toList) :
    DecodesTape after compiled.term compiled.tape := by
  obtain ⟨suffix, appended⟩ := kept
  intro pc instruction found
  have stored : before.nodes.toList[pc]? = some (GraphLowering.decodeInstruction compiled.term instruction) := by
    simpa using reads _ _ found
  have observed : after.nodes.toList[pc]? = some (GraphLowering.decodeInstruction compiled.term instruction) := by
    rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
  simpa using observed

/-- Look up a concrete native probe in the frozen compiler output. Its
split and original call-free meaning are derived from the actual build. -/
theorem Built.context (compiled : Built) {plan : DecodedPlan} {M : Interp}
    (reads : DecodesTape plan compiled.term compiled.tape)
    {original : Usize} {probe : open_calls.CompletionProbe}
    (named : compiled.probes[original.val]? = some (some probe)) :
    ∃ context : ProbeContext plan M original, context.probe = probe := by
  have build := GraphOpenCalls.build_postorder_spec compiled.original compiled.term M
    compiled.ordered (fun _ => "") compiled.empty compiled.room
  rw [compiled.called, WP.spec_ok] at build
  obtain ⟨graphs, sourceAt, checked⟩ := build
  cases result : compiled.result with
  | none => simp [Built.probes, result] at named
  | some cut =>
    obtain ⟨count, probes⟩ := checked cut result
    have stored : cut.probes.val[original.val]? = some (some probe) := by
      simpa [Built.probes, result] using named
    have inside : original.val < compiled.original.val.length :=
      count ▸ (List.getElem?_eq_some_iff.mp stored).1
    have rawReads : DecodesTape plan compiled.term compiled.original.val := by
      intro pc instruction found
      exact reads pc instruction (by
        simp only [Built.tape, result, Option.map_some, Option.getD_some]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1, found])
    let context : ProbeContext plan M original :=
      { term := compiled.term
        source := compiled.original.val
        graphs := graphs
        builder := ⟨compiled.original.len, cut⟩
        nodes := compiled.tape
        env := ⊥
        probe := probe
        named := stored
        probes := probes
        keeps := by simp [GraphOpenCalls.tape, Built.tape, result]
        reads := reads
        originalAt := fun σ held => ⟨0, source_without_calls sourceAt rawReads inside σ held⟩ }
    exact ⟨context, rfl⟩

open rwlog_agenda RuntimeAdvance RuntimeProducer

variable {S Job ReductionState Key Effect Error : Type}

/-- The local completion read obtains its original and retained
addresses from the table demand and the installed probe input. -/
structure InstalledProbe (compiled : Built) (localProbe : completion.LocalProbe) (original : Usize) : Prop where
  demand : localProbe.original = original
  retained : ∃ probe, compiled.probes[original.val]? = some (some probe) ∧
    localProbe.retained = probe.without_calls

variable {pump : queue.Pump S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List rwlog_answers.Answer}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}

/-- The ticket's selected resolution comes from the closure step.
Recover its split meaning from the compiled probe table and tape. -/
theorem resume_of_compiler {ticket : U64} {target instruction original : Usize}
    (origin : RuntimeResumeTrace.Origin readout ticket target instruction)
    (compiled : Built) {plan : DecodedPlan} {M : Interp}
    (reads : DecodesTape plan compiled.term compiled.tape)
    (installed : InstalledProbe compiled origin.probe original) :
    Nonempty (ResumeAt plan M original instruction) := by
  obtain ⟨probe, named, retained⟩ := installed.retained
  obtain ⟨context, exactProbe⟩ := compiled.context reads (M := M) named
  exact ⟨{ toProbeContext := context
           gate := origin.probe
           fromDemand := installed.demand
           fromSplit := retained.trans (congrArg open_calls.CompletionProbe.without_calls exactProbe).symm
           selected := origin.resolution }⟩

end RwLogVerified.RuntimeProbeCompiler
