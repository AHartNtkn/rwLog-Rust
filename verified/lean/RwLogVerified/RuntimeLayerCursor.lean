import RwLogVerified.RuntimeAdvance
import RwLogVerified.GraphCompletionStart

/-! The completion cursor describes the live Rust tape. Native layer
steps update the description. Other callbacks keep the cursor and can
be composed with the tape's append-only frame. -/

namespace RwLogVerified.RuntimeLayerCursor

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime
open rwlog_agenda rwlog_graph GraphCompletionLayers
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
      context.original.val[open_calls.EMPTY.val]? = some .Empty ∧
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
      (root.tape before).val <+: (root.tape after).val → Step before after
  | advanced {before after} (input : RuntimeRootDispatch.LayerInput)
      (next : open_calls.CompletionLayers) (result : Option open_calls.LayerStep) :
      root.layerInput before = some input →
      open_calls.CompletionLayers.step input.cursor (root.tape before) input.ports input.instruction =
        .ok (result, next, root.tape after) →
      root.layerInput after = some {input with cursor := next} →
      (root.tape before).val.length + 16 ≤ Usize.max →
      Step before after

theorem Step.preserves {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (changed : Step root before after) (known : Described root P query instruction roots term before) :
    Described root P query instruction roots term after := by
  intro input selected
  cases changed with
  | stable same kept =>
    obtain ⟨context, depth, named, ports, described⟩ := known input (same ▸ selected)
    exact ⟨context, depth, named, ports, described.extend kept⟩
  | advanced prior next result old called saved room =>
    obtain rfl := Option.some.inj (selected.symm.trans saved)
    obtain ⟨context, depth, named, ports, described⟩ := known prior old
    have made := step_described_spec prior.cursor (root.tape before) context.original.val context.order
      context.ports instruction term context.graphs P.sorts.interp depth context.source
      context.callPorts context.targets context.count context.rootInside described room
    rw [named, ports] at called
    rw [called, WP.spec_ok] at made
    obtain ⟨done, _, _, _, nextAt⟩ := made
    exact ⟨context, _, named, ports, nextAt⟩

theorem Described.through {P : Program} {query : Rel} {instruction : Usize}
    {roots : GraphSpanDriver.Roots} {term : Usize → Pat} {before after : S}
    (known : Described root P query instruction roots term before)
    (path : Relation.ReflTransGen (Step root) before after) :
    Described root P query instruction roots term after := by
  induction path with
  | refl => exact known
  | tail _ next prior => exact next.preserves root prior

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
                (observed.2.1.symm ▸ List.prefix_rfl))
            | some prior =>
              rw [input] at observed
              obtain ⟨result, cursor, called, kept, _⟩ := observed
              exact .single (.advanced prior cursor result input called kept (writes.room state prior input))
          watch := fun state target instruction => by
            apply WP.spec_mono (WP.spec_and (root.watch state target instruction) (writes.watch state target instruction))
            rintro _ ⟨⟨tape, _⟩, cursor⟩
            exact .single (.stable cursor (tape.symm ▸ List.prefix_rfl))
          build := fun state => by
            apply WP.spec_mono (WP.spec_and (root.scheduleBuild state) (writes.reschedule state))
            rintro _ ⟨⟨tape, _⟩, cursor⟩
            exact .single (.stable cursor (tape.symm ▸ List.prefix_rfl)) }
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
          exact proof.2.tail (.stable cursor (tape.symm ▸ List.prefix_rfl))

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

theorem PumpWrites.trace (writes : PumpWrites readout) (tapeWrites : RuntimeAdvance.TapeWrites readout)
    {before after : S}
    (ran : RuntimeAdvance.NativeStep pump service invalid (fun state => failed state ∨ closed state)
      pending rows before after) :
    Relation.ReflTransGen (Step readout.rootDispatch) before after := by
  obtain ⟨_, head, running, result, serviced, _, offered, _, served, returned, _, _⟩ := ran
  let root := readout.rootDispatch
  have taken : Step root before running := by
    obtain ⟨cursor, _, tape⟩ := writes.atOffer readout tapeWrites offered
    exact .stable cursor (tape.symm ▸ List.prefix_rfl)
  have dispatch {sent : S} {reply : core.result.Result Effect Error}
      (called : service.dispatched running head.work reply sent) :
      Relation.ReflTransGen (Step root) running sent := by
    by_cases build : head.work = .BuildCompletion
    · exact writes.build.trace root (build ▸ called)
    · exact .single (.stable (writes.ordinary _ _ _ _ build called) (tapeWrites.dispatch_prefix called))
  have servicedTrace : Relation.ReflTransGen (Step root) running serviced := by
    cases served with
    | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
      exact dispatch called
    | retired _ called _ _ retired _ checked =>
      have mid := (dispatch called).tail (.stable (writes.retire _ _ _ _ retired)
        ((tapeWrites.retire _ _ _ _ retired).symm ▸ List.prefix_rfl))
      exact mid.tail (.stable (writes.close _ _ _ _ checked) (tapeWrites.checked_prefix checked))
  have path := Relation.ReflTransGen.head taken servicedTrace
  cases result with
  | Ok _ => exact returned.symm ▸ path
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    exact path.tail (.stable (writes.latch serviced error effect after latched)
      ((tapeWrites.latch serviced error effect after latched).symm ▸ List.prefix_rfl))

end Pump

end RwLogVerified.RuntimeLayerCursor
