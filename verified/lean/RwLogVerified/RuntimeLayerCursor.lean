import RwLogVerified.RuntimeAdvance
import RwLogVerified.GraphCompletionStart

/-! The completion cursor describes the live Rust tape. Native layer
steps update the description. Other callbacks keep the cursor and can
be composed with the tape's append-only frame. -/

namespace RwLogVerified.RuntimeLayerCursor

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime
open rwlog_agenda rwlog_graph GraphCompletionLayers
open GraphOpenCalls (ReferenceGrowth)
open RuntimeConsume (StorageAt Work)
open RuntimeProducer (ServiceView)

structure SourceContext (P : Program) (query : Rel) (instruction : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) where
  original : alloc.vec.Vec plan.Instruction
  graphs : Nat → Graph
  order : GraphLowering.Postorder original.val
  source : GraphOpenCalls.SourceTape term graphs original.val
  compiled : (GraphProgramDriver.decodePlan original instruction roots term P.sorts).SourceAt P query
  ports : Slice (Option cut_scope.Ports)
  callPorts : CallPortsAt term original.val ports.val
  targets : GraphLowering.CallTargetsAt original.val
  count : ports.val.length = original.val.length
  rootInside : instruction.val < ports.val.length

section Cursor

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (RuntimeConsume.Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {storage : StorageAt service pending}
variable (root : RuntimeRootDispatch.Readout storage first allocated rows)

/-- Every structural edge points backwards and every resolved call
target belongs to the live physical tape. -/
structure TapeAt (state : S) : Prop where
  ordered : GraphLowering.Postorder (root.tape state).val
  calls : GraphLowering.CallTargetsAt (root.tape state).val

/-- Initial tape coverage follows from the ordinary compiler's bounds
and the observed cut that the native plan constructor appends. -/
theorem TapeAt.of_static_cut {state : S} (source : alloc.vec.Vec plan.Instruction) (term : Usize → Pat)
    (M : Interp) (graphs : Nat → Graph) (sourceAt : GraphOpenCalls.SourceTape term graphs source.val)
    (ordered : GraphLowering.Postorder source.val) (targets : GraphLowering.CallTargetsAt source.val)
    (empty : source.val[rwlog_native_graph.open_calls.EMPTY.val]? = some .Empty)
    (room : source.val.length + (1 + 5 * source.val.length) ≤ Usize.max)
    {cut : Option open_calls.Cut} (built : rwlog_native_graph.open_calls.build source.deref = .ok cut)
    (assembled : (root.tape state).val = source.val ++ (cut.map fun output => output.instructions.val).getD []) :
    TapeAt root state := by
  cases cut with
  | none =>
    have same : (root.tape state).val = source.val := by simpa using assembled
    exact ⟨by rw [same]; exact ordered, by rw [same]; exact targets⟩
  | some output =>
    have sourceRead : source.deref.val = source.val := by simp [alloc.vec.Vec.deref]
    have checked := GraphOpenCalls.build_with_references_spec source.deref term M graphs
      (sourceRead.symm ▸ sourceAt) (sourceRead.symm ▸ empty) (sourceRead.symm ▸ room)
    rw [built, WP.spec_ok] at checked
    have grown : ReferenceGrowth source.val (source.val ++ output.instructions.val) := by
      simpa only [sourceRead] using (checked output rfl).2.2
    have same : (root.tape state).val = source.val ++ output.instructions.val := by simpa using assembled
    refine ⟨?_, ?_⟩
    · rw [same]
      exact grown.ordered ordered
    · rw [same]
      exact grown.targets ⟨output.instructions.val, rfl⟩ targets

def Described (P : Program) (query : Rel) (instruction : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (state : S) : Prop :=
  ∀ input, root.layerInput state = some input →
    ∃ (context : SourceContext P query instruction roots term) (depth : Nat),
      input.instruction = instruction ∧ input.ports = context.ports ∧
      DescribedStateAt context.original.val context.order term context.graphs P.sorts.interp
        depth (root.tape state).val input.cursor

/-- A freshly started completion cursor is the derived Rust default on
the original tape, which can already contain an appended static cut. -/
def Fresh (P : Program) (query : Rel) (instruction : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (state : S) : Prop :=
  ∀ input, root.layerInput state = some input →
    ∃ context : SourceContext P query instruction roots term,
      input.instruction = instruction ∧ input.ports = context.ports ∧
      context.original.val <+: (root.tape state).val ∧
      context.original.val[rwlog_native_graph.open_calls.EMPTY.val]? = some .Empty ∧
      open_calls.CompletionLayers.Insts.CoreDefaultDefault.default = .ok input.cursor

theorem Fresh.described {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {state : S}
    (fresh : Fresh root P query instruction roots term state) :
    Described root P query instruction roots term state := by
  intro input selected
  obtain ⟨context, named, ports, prefixTape, empty, native⟩ := fresh input selected
  have known := GraphCompletionStart.default_described_spec context.original.val context.order term
    context.graphs (root.tape state).val prefixTape empty
  rw [native, WP.spec_ok] at known
  exact ⟨context, 0, named, ports, known P.sorts.interp⟩

/-- The two physical transitions used by the proof. The advancing case
reads the precise state and tape returned by the extracted Rust step. -/
inductive Step : S → S → Prop where
  | stable {before after} : root.layerInput after = root.layerInput before →
      root.tape after = root.tape before → Step before after
  | advanced {before after} (input : RuntimeRootDispatch.LayerInput)
      (next : open_calls.CompletionLayers) (result : Option open_calls.LayerStep) :
      root.layerInput before = some input →
      rwlog_native_graph.open_calls.CompletionLayers.step input.cursor (root.tape before) input.ports input.instruction =
        .ok (result, next, root.tape after) →
      root.layerInput after = some {input with cursor := next} →
      (root.tape before).val.length + 16 ≤ Usize.max →
      Step before after

private theorem Step.checked {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (changed : Step root before after) (known : Described root P query instruction roots term before) :
    Described root P query instruction roots term after ∧
      (root.tape before).val <+: (root.tape after).val ∧
      ReferenceGrowth (root.tape before).val (root.tape after).val := by
  cases changed with
  | stable same tape =>
    refine ⟨?_, ?_, ?_⟩
    · intro input selected
      obtain ⟨context, depth, named, ports, described⟩ := known input (same ▸ selected)
      exact ⟨context, depth, named, ports, tape.symm ▸ described⟩
    · rw [tape]
    · rw [tape]
      exact .refl _
  | advanced prior next result old called saved room =>
    obtain ⟨context, depth, named, ports, described⟩ := known prior old
    have made := step_described_with_references_spec prior.cursor (root.tape before) context.original.val context.order
      context.ports instruction term context.graphs P.sorts.interp depth context.source
      context.callPorts context.targets context.count context.rootInside described room
    rw [named, ports] at called
    rw [called, WP.spec_ok] at made
    obtain ⟨done, _, retained, _, nextAt, references⟩ := made
    refine ⟨?_, retained, references⟩
    intro input selected
    obtain rfl := Option.some.inj (selected.symm.trans saved)
    exact ⟨context, _, named, ports, nextAt⟩

theorem Step.preserves {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (changed : Step root before after) (known : Described root P query instruction roots term before) :
    Described root P query instruction roots term after :=
  (changed.checked root known).1

theorem Step.preserves_tape {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (changed : Step root before after) (known : Described root P query instruction roots term before)
    (tape : TapeAt root before) :
    Described root P query instruction roots term after ∧ TapeAt root after := by
  obtain ⟨next, kept, references⟩ := changed.checked root known
  exact ⟨next, references.ordered tape.ordered, references.targets kept tape.calls⟩

theorem Described.through {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (known : Described root P query instruction roots term before)
    (path : Relation.ReflTransGen (Step root) before after) :
    Described root P query instruction roots term after := by
  induction path with
  | refl => exact known
  | tail _ next prior => exact next.preserves root prior

/-- The live cursor and native tape bounds survive every returned
callback and credit of the same scheduler trace. -/
theorem Described.through_tape {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (known : Described root P query instruction roots term before) (tape : TapeAt root before)
    (path : Relation.ReflTransGen (Step root) before after) :
    Described root P query instruction roots term after ∧ TapeAt root after := by
  induction path with
  | refl => exact ⟨known, tape⟩
  | tail _ next prior => exact next.preserves_tape root prior.1 prior.2

/-- Physical projections of callbacks that run before or after the
native layer build. Only extend_layer can change the cursor. -/
structure BuildWrites : Prop where
  room : ∀ state input, root.layerInput state = some input →
    (root.tape state).val.length + 16 ≤ Usize.max
  watch : ∀ state target instruction, root.host.watch state target instruction ⦃ out =>
    root.layerInput out.2 = root.layerInput state ⦄
  reschedule : ∀ state, root.host.schedule_build state ⦃ out => root.layerInput out.2 = root.layerInput state ⦄

/-- The native build's trace includes the cursor write even when a later
watch or reschedule fails. Installing its returned phase keeps the cursor. -/
theorem BuildWrites.trace (writes : BuildWrites root) {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    Relation.ReflTransGen (Step root) before after := by
  have ran := root.build _ _ _ dispatched
  cases selected : root.phase before with
  | none =>
    cases rootAt : root.root before <;> rw [selected, rootAt] at ran <;> exact ran.2.symm ▸ .refl
  | some phase =>
    cases rootAt : root.root before with
    | none =>
      rw [selected, rootAt] at ran
      exact ran.2.symm ▸ .refl
    | some target =>
      rw [selected, rootAt] at ran
      let frame := Relation.ReflTransGen (Step root)
      have frames : RuntimeRootCompletion.BuildFrames root.host frame :=
        { extend := fun state => by
            apply WP.spec_mono (root.extend state)
            rintro ⟨_, next⟩ ⟨_, observed⟩
            cases input : root.layerInput state with
            | none =>
              rw [input] at observed
              exact .single (.stable (observed.2.2.trans input.symm)
                observed.2.1)
            | some prior =>
              rw [input] at observed
              obtain ⟨result, cursor, called, kept, _⟩ := observed
              exact .single (.advanced prior cursor result input called kept (writes.room state prior input))
          watch := fun state target instruction => by
            apply WP.spec_mono (WP.spec_and (root.watch state target instruction) (writes.watch state target instruction))
            rintro _ ⟨⟨tape, _⟩, cursor⟩
            exact .single (.stable cursor tape)
          build := fun state => by
            apply WP.spec_mono (WP.spec_and (root.scheduleBuild state) (writes.reschedule state))
            rintro _ ⟨⟨tape, _⟩, cursor⟩
            exact .single (.stable cursor tape) }
      have proof := RuntimeRootCompletion.build_root_controller_spec root.host root.view root.laws frames
        (fun _ => .refl) (fun first last => first.trans last) before target phase root.invalid
      obtain ⟨outcome, stepped, called, written⟩ := ran
      rw [called, WP.spec_ok] at proof
      cases outcome with
      | Err _ => exact written.2.symm ▸ proof.2
      | Ok _ =>
        cases current : root.phase stepped with
        | none =>
          rw [current] at written
          exact written.2.symm ▸ proof.2
        | some _ =>
          rw [current] at written
          obtain ⟨_, _, _, _, _, tape, cursor⟩ := written
          exact proof.2.tail (.stable cursor tape)

/-- Assemble the semantic retained-layer interface from the preserved
cursor and the compiler's physical instruction readout. -/
theorem Described.live {P : Program} {query : Rel} {instruction : Usize} {roots : GraphSpanDriver.Roots}
    {term : Usize → Pat} {live : DecodedPlan} {state : S} {input : RuntimeRootDispatch.LayerInput}
    (described : Described root P query instruction roots term state)
    (selected : root.layerInput state = some input)
    (compiled : live.SourceAt P query) (rootAt : instruction.val = live.root)
    (reads : GraphLowering.DecodesTape live term (root.tape state).val) :
    Nonempty (LiveLayerAt live P.sorts.interp instruction (root.tape state).val input.cursor) := by
  obtain ⟨context, depth, _, _, cursor⟩ := described input selected
  exact ⟨⟨P, query, context.original, roots, term, context.graphs, context.compiled,
    context.order, context.source, depth, compiled, rootAt, reads, cursor⟩⟩

private theorem returned_tape_eq {Value : Type} {ret : completion.RootPhase → Result Value}
    {native : Result (core.result.Result completion.RootPhase Error × S)}
    {result : core.result.Result Value Error} {before after : S}
    (framed : native ⦃ out => root.tape out.2 = root.tape before ⦄)
    (returned : RuntimeRootDispatch.ReturnedAt root.phase root.invalid ret
      (fun stepped after => RuntimeConsume.StableFields service pending first allocated rows stepped after ∧
        root.tape after = root.tape stepped) native result after) :
    root.tape after = root.tape before := by
  obtain ⟨outcome, stepped, called, installed⟩ := returned
  rw [called, WP.spec_ok] at framed
  cases outcome with
  | Err error => exact installed.2.symm ▸ framed
  | Ok next =>
    cases phase : root.phase stepped with
    | none =>
      rw [phase] at installed
      exact installed.2.symm ▸ framed
    | some old =>
      rw [phase] at installed
      obtain ⟨_, _, _, _, _, same⟩ := installed
      exact same.trans framed

/-- Observing a root can register a watch or admit other controller work.
None of the observer's four callbacks writes the instruction tape. -/
private theorem observe_tape_eq {before after : S} {owner : Usize} {outcome : core.result.Result Bool Error}
    (called : service.closure.observeRoot before owner outcome after) :
    root.tape after = root.tape before := by
  have ran := root.observe _ _ _ _ called
  by_cases selected : root.root before = some owner
  · rw [ite_eq_left selected] at ran
    cases current : root.phase before with
    | none =>
      rw [current] at ran
      exact congrArg root.tape ran.2
    | some phase =>
      rw [current] at ran
      have frames : RuntimeRootCompletion.ObserverFrames root.host root.view
          (fun prior next => root.tape next = root.tape prior) before owner phase :=
        ⟨fun instruction => WP.spec_mono (root.watch before owner instruction) (fun _ read => read.1),
          WP.spec_mono (root.scheduleBuild before) (fun _ read => read.1),
          WP.spec_mono (root.scheduleCopy before owner) (fun _ read => read.1),
          fun _ _ => WP.spec_mono (root.sealRoot before owner) (fun _ read => read.1)⟩
      have checked := RuntimeRootCompletion.observe_root_exact_frame_spec root.host root.view root.laws
        before owner phase frames rfl
      exact returned_tape_eq root (WP.spec_mono checked (fun _ receipt => receipt.2)) ran
  · rw [ite_eq_right selected] at ran
    exact congrArg root.tape ran.2

private theorem publish_tape_eq (before : S) (target source index : Usize) :
    root.host.publish_from before target source index ⦃ out => root.tape out.2 = root.tape before ⦄ := by
  rw [root.publishFrom]
  apply WP.spec_bind (RuntimeRegistry.retained_row_spec root.rowPorts root.subscription.rowsOf root.rowPort
    (root.subscription.tables before).deref source index)
  intro chosen _
  cases chosen with
  | none => exact (WP.spec_ok _).mpr rfl
  | some row => exact WP.spec_mono (root.publish before target row) (fun _ changed => changed.1)

/-- Reading or continuing a retained-copy cursor keeps the tape even on
partial failure after publication. -/
private theorem copy_tape_eq {before after : S} {target : Usize} {outcome : core.result.Result Effect Error}
    (called : service.dispatched before (.CopyCompletion target) outcome after) :
    root.tape after = root.tape before := by
  rcases root.copy _ _ _ _ called with ⟨_, rfl⟩ | ⟨phase, _, _, _, ran⟩
  · rfl
  · let frame := fun prior next => root.tape next = root.tape prior
    have frames : RuntimeRootCompletion.CopyFrames root.host frame :=
      ⟨publish_tape_eq root,
        fun before rootSlot => WP.spec_mono (root.scheduleCopy before rootSlot) (fun _ written => written.1)⟩
    have checked := RuntimeRootCompletion.copy_root_callbacks_spec root.host root.view root.laws frames
      (fun _ => rfl) (fun earlier later => later.trans earlier) before target phase root.invalid
    exact returned_tape_eq root (WP.spec_mono checked (fun _ receipt => receipt.2)) ran

end Cursor


section Pump

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S
      (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S
      (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
      (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : RuntimeAdvance.PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

/-- The cursor is writable by the completion build. The other callbacks
only frame its physical storage. -/
structure PumpWrites : Prop where
  build : BuildWrites readout.rootDispatch
  offer : ∀ before updated next,
    readout.rootDispatch.layerInput (readout.offer.install before updated next) = readout.rootDispatch.layerInput before ∧
    readout.rootDispatch.root (readout.offer.install before updated next) = readout.rootDispatch.root before
  ordinary : ∀ before work result after, work ≠ .BuildCompletion →
    service.dispatched before work result after →
    readout.rootDispatch.layerInput after = readout.rootDispatch.layerInput before
  retire : ∀ before target remaining after, service.installed before target remaining after →
    readout.rootDispatch.layerInput after = readout.rootDispatch.layerInput before
  close : ∀ before target result after, service.checked before target result after →
    readout.rootDispatch.layerInput after = readout.rootDispatch.layerInput before
  latch : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    readout.rootDispatch.layerInput after = readout.rootDispatch.layerInput before

theorem PumpWrites.atOffer (writes : PumpWrites readout) (tapeWrites : RuntimeAdvance.TapeWrites readout)
    {before running : S} {work : Work}
    (offered : pump.offer before = .ok (.Ready work, running)) :
    readout.rootDispatch.layerInput running = readout.rootDispatch.layerInput before ∧
    readout.rootDispatch.root running = readout.rootDispatch.root before ∧
    readout.rootDispatch.tape running = readout.rootDispatch.tape before := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  rw [installed]
  obtain ⟨cursor, root⟩ := writes.offer before updated next
  exact ⟨cursor, root, tapeWrites.offer before updated next⟩

private theorem checked_tape_eq (writes : RuntimeAdvance.TapeWrites readout)
    {before after : S} {owner : Usize} {outcome : core.result.Result Unit Error}
    (checked : service.checked before owner outcome after) :
    readout.rootDispatch.tape after = readout.rootDispatch.tape before := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => rfl
  | rootFailed _ observed | rootOwns _ observed => exact observe_tape_eq readout.rootDispatch observed
  | @localCheck intermediate _ _ _ observed decision =>
    refine Eq.trans ?_ (observe_tape_eq readout.rootDispatch observed)
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => rfl
    | resume _ _ _ resumed => exact writes.resume _ _ _ _ _ resumed
    | component _ _ _ _ requested => exact writes.component _ _ _ _ requested
    | sealedReady _ _ _ sealed =>
      have native := readout.rootDispatch.sealRoot intermediate owner
      rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at native
      exact native.1

private theorem nonbuild_tape_eq (writes : RuntimeAdvance.TapeWrites readout)
    {before after : S} {work : Work} {outcome : core.result.Result Effect Error}
    (notBuild : work ≠ .BuildCompletion) (called : service.dispatched before work outcome after) :
    readout.rootDispatch.tape after = readout.rootDispatch.tape before := by
  cases work with
  | BuildCompletion => exact (notBuild rfl).elim
  | CopyCompletion _ => exact copy_tape_eq readout.rootDispatch called
  | CheckClose owner =>
    obtain ⟨_, checked, _⟩ := (readout.handler.notice before owner outcome after).mp called
    exact checked_tape_eq readout writes checked
  | _ => exact writes.ordinary _ _ _ _ (by trivial) called

theorem PumpWrites.trace (writes : PumpWrites readout) (tapeWrites : RuntimeAdvance.TapeWrites readout)
    {before after : S}
    (ran : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after) :
    Relation.ReflTransGen (Step readout.rootDispatch) before after := by
  obtain ⟨_, head, running, result, serviced, _, offered, _, served, returned, _, _⟩ := ran
  let root := readout.rootDispatch
  have taken : Step root before running := by
    obtain ⟨cursor, _, tape⟩ := writes.atOffer readout tapeWrites offered
    exact .stable cursor tape
  have dispatch {sent : S} {reply : core.result.Result Effect Error}
      (called : service.dispatched running head.work reply sent) :
      Relation.ReflTransGen (Step root) running sent := by
    by_cases build : head.work = .BuildCompletion
    · exact writes.build.trace root (build ▸ called)
    · exact .single (.stable (writes.ordinary _ _ _ _ build called) (nonbuild_tape_eq readout tapeWrites build called))
  have servicedTrace : Relation.ReflTransGen (Step root) running serviced := by
    cases served with
    | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
      exact dispatch called
    | retired _ called _ _ retired _ checked =>
      have mid := (dispatch called).tail (.stable (writes.retire _ _ _ _ retired)
        (tapeWrites.retire _ _ _ _ retired))
      exact mid.tail (.stable (writes.close _ _ _ _ checked) (checked_tape_eq readout tapeWrites checked))
  have path := Relation.ReflTransGen.head taken servicedTrace
  cases result with
  | Ok _ => exact returned.symm ▸ path
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    exact path.tail (.stable (writes.latch serviced error effect after latched)
      (tapeWrites.latch serviced error effect after latched))

end Pump

end RwLogVerified.RuntimeLayerCursor
