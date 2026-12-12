import RwLogVerified.RuntimeAgenda
import RwLog.Runtime.ScopedEngineCorrect

/-! Local table completion uses the closed input frontier and the table's
own row-producing obligations. A sealed empty input refutes a conjunction. -/

namespace RwLogVerified.RuntimeCompletion

open Aeneas Aeneas.Std Result rwlog_agenda
open completion (InputProgress)

def ProgressAt (closed : Bool) (cursor rows : Nat) : InputProgress → Prop
  | .Open => closed = false
  | .Unread => closed = true ∧ 0 < rows ∧ cursor ≠ rows
  | .Drained => closed = true ∧ 0 < rows ∧ cursor = rows
  | .Empty => closed = true ∧ rows = 0

/-- Read the actual local completion state using an immutable producer
row count and its consumer's independent cursor. -/
theorem input_progress_spec (closed : Bool) (cursor rows : Usize) :
    completion.input_progress closed cursor rows ⦃ out => ProgressAt closed cursor.val rows.val out ⦄ := by
  unfold completion.input_progress
  cases closed
  · exact (WP.spec_ok _).mpr rfl
  · simp only [ite_true]
    by_cases noRows : rows = 0#usize
    · rw [ite_eq_left noRows]
      exact (WP.spec_ok _).mpr ⟨rfl, by simp [noRows]⟩
    · have hasRows : 0 < rows.val := by scalar_tac
      rw [ite_eq_right noRows]
      split
      · rename_i exactCursor
        exact (WP.spec_ok _).mpr ⟨rfl, hasRows, congrArg UScalar.val exactCursor⟩
      · rename_i pending
        exact (WP.spec_ok _).mpr ⟨rfl, hasRows, fun equal => pending (UScalar.val_eq_imp _ _ equal)⟩

def Drained (input : InputProgress) : Prop := input = .Drained ∨ input = .Empty

def Ready (pending : Nat) (join : Bool) (left right : InputProgress) : Prop :=
  pending = 0 ∧ ((Drained left ∧ Drained right) ∨ (join = true ∧ (left = .Empty ∨ right = .Empty)))

/-- Native completion requires no remaining row-producing work and
either two drained inputs or a closed empty input to a conjunction. -/
theorem can_close_spec (pending : Usize) (join : Bool) (left right : InputProgress) :
    completion.can_close pending join left right ⦃ out => out = true ↔ Ready pending.val join left right ⦄ := by
  unfold completion.can_close
  by_cases idle : pending = 0#usize
  · rw [ite_eq_left idle]
    cases join <;> cases left <;> cases right <;>
      simp [completion.drained, Ready, Drained, idle, bind_ok, WP.spec_ok]
  · rw [ite_eq_right idle]
    have active : pending.val ≠ 0 := by scalar_tac
    simp [Ready, active, WP.spec_ok]

open completion (Input ReaderFrontier ReaderFrontiers)

def RegisteredInputAt {Error : Type} (read : Input → core.result.Result ReaderFrontier Error)
    (input : Option Input) : core.result.Result InputProgress Error → Prop
  | .Ok progress =>
    match input with
    | none => progress = .Drained
    | some selected => ∃ frontier, read selected = .Ok frontier ∧
      ProgressAt frontier.closed frontier.cursor.val frontier.rows.val progress
  | .Err error => ∃ selected, input = some selected ∧ read selected = .Err error

def RegisteredProgressAt {Error : Type} (read : Input → core.result.Result ReaderFrontier Error)
    (join : Bool) (left right : Option Input) : core.result.Result (Bool × InputProgress × InputProgress) Error → Prop
  | .Ok (joined, leftProgress, rightProgress) =>
    joined = join ∧ RegisteredInputAt read left (.Ok leftProgress) ∧ RegisteredInputAt read right (.Ok rightProgress)
  | .Err error => RegisteredInputAt read left (.Err error) ∨
    ∃ leftProgress, RegisteredInputAt read left (.Ok leftProgress) ∧ RegisteredInputAt read right (.Err error)

private theorem registered_input_spec {Host Error : Type} (native : ReaderFrontiers Host Error)
    (host : Host) (read : Input → core.result.Result ReaderFrontier Error)
    (law : ∀ input, native.reader_frontier host input ⦃ out => out = read input ⦄) (input : Option Input) :
    completion.registered_input native host input ⦃ out => RegisteredInputAt read input out ⦄ := by
  unfold completion.registered_input
  cases input with
  | none => exact (WP.spec_ok _).mpr rfl
  | some selected =>
    refine WP.spec_bind (law selected) ?_
    intro returned exactRead
    change Std.bind _ _ ⦃ _ => _ ⦄
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨selected, rfl, exactRead.symm⟩
    | Ok frontier =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with input_progress_spec frontier.closed frontier.cursor frontier.rows as ⟨progress, atFrontier⟩
      exact ⟨frontier, exactRead.symm, atFrontier⟩

/-- Ordinary closure reads the two installed cursors and preserves their
order. An absent input contributes the drained state without a table read. -/
theorem registered_progress_spec {Host Error : Type} (native : ReaderFrontiers Host Error)
    (host : Host) (read : Input → core.result.Result ReaderFrontier Error)
    (law : ∀ input, native.reader_frontier host input ⦃ out => out = read input ⦄)
    (join : Bool) (left right : Option Input) :
    completion.registered_progress native host join left right ⦃ out =>
      RegisteredProgressAt read join left right out ⦄ := by
  unfold completion.registered_progress
  refine WP.spec_bind (registered_input_spec native host read law left) ?_
  intro leftResult first
  change Std.bind _ _ ⦃ _ => _ ⦄
  cases leftResult with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok, bind_tc_ok, WP.spec_ok]
    exact .inl first
  | Ok leftProgress =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    refine WP.spec_bind (registered_input_spec native host read law right) ?_
    intro rightResult second
    change Std.bind _ _ ⦃ _ => _ ⦄
    cases rightResult with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨leftProgress, first, second⟩
    | Ok rightProgress =>
      simp only [Std.bind_ok, WP.spec_ok]
      exact ⟨rfl, first, second⟩

private def AtFrontier (frontier : ReaderFrontier) : Prop :=
  frontier.cursor = frontier.rows ∧ (frontier.closed = true ∨ frontier.row_work = 0#usize)

/-- An inspected input has delivered its retained prefix. An open
producer with no outstanding work is returned as a dependency. -/
def QuietInput {Error : Type} (read : Input → core.result.Result ReaderFrontier Error)
    (input : Option Input) (source : Option Usize) : Prop :=
  match input with
  | none => source = none
  | some input => ∃ frontier, read input = .Ok frontier ∧ AtFrontier frontier ∧
      source = (if frontier.closed then none else some input.source)

private theorem component_input_ready_spec (frontier : ReaderFrontier) :
    completion.component_input_ready frontier.closed frontier.row_work frontier.cursor frontier.rows
      ⦃ ready => ready = true ↔ AtFrontier frontier ⦄ := by
  unfold completion.component_input_ready
  cases closed : frontier.closed <;> split <;> simp_all [AtFrontier, WP.spec_ok]

private theorem quiet_input_spec {Host Error : Type} (native : ReaderFrontiers Host Error)
    (host : Host) (read : Input → core.result.Result ReaderFrontier Error)
    (law : ∀ input, native.reader_frontier host input ⦃ out => out = read input ⦄)
    (input : Option Input) :
    completion.quiet_input native host input ⦃ out =>
      ∀ source, out = .Ok (some source) → QuietInput read input source ⦄ := by
  unfold completion.quiet_input
  cases input with
  | none => simp [QuietInput, WP.spec_ok]
  | some input =>
    step with law input as ⟨out, equals⟩
    cases out with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, WP.spec_ok]
    | Ok frontier =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with component_input_ready_spec frontier as ⟨ready, iffReady⟩
      split
      · rename_i atFrontier
        have settled := iffReady.mp atFrontier
        cases closed : frontier.closed <;>
          simp [closed, WP.spec_ok, QuietInput, ← equals, settled]
      · simp [WP.spec_ok]

theorem quiet_inputs_spec {Host Error : Type} (native : ReaderFrontiers Host Error)
    (host : Host) (read : Input → core.result.Result ReaderFrontier Error)
    (law : ∀ input, native.reader_frontier host input ⦃ out => out = read input ⦄)
    (left right : Option Input) :
    completion.quiet_inputs native host left right ⦃ out => ∀ a b, out = .Ok (some (a, b)) →
      QuietInput read left a ∧ QuietInput read right b ⦄ := by
  unfold completion.quiet_inputs
  step with quiet_input_spec native host read law left as ⟨first, firstRead⟩
  cases first with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, WP.spec_ok]
  | Ok first =>
    cases first with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    | some leftSource =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with quiet_input_spec native host read law right as ⟨second, secondRead⟩
      cases second with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, WP.spec_ok]
      | Ok second =>
        cases second with
        | none => simp [bind_ok, WP.spec_ok]
        | some rightSource =>
          simp only [bind_ok, WP.spec_ok, core.result.Result.Ok.injEq, Option.some.injEq, Prod.mk.injEq]
          rintro _ _ ⟨rfl, rfl⟩
          exact ⟨firstRead _ rfl, secondRead _ rfl⟩

/-- The dependency traversal visits both physical registered inputs of an
open table only when its own producing work and local probe are settled. -/
theorem component_dependencies_spec {Host Error : Type} (native : ReaderFrontiers Host Error)
    (host : Host) (read : Input → core.result.Result ReaderFrontier Error)
    (law : ∀ input, native.reader_frontier host input ⦃ out => out = read input ⦄)
    (closed : Bool) (work : Usize) (awaitingProbe : Bool) (left right : Option Input) :
    completion.component_dependencies native host closed work awaitingProbe left right ⦃ out =>
      ∀ a b, out = .Ok (some (a, b)) →
        if closed then a = none ∧ b = none else work = 0#usize ∧ awaitingProbe = false ∧
          QuietInput read left a ∧ QuietInput read right b ⦄ := by
  unfold completion.component_dependencies
  cases closed
  · simp only [Bool.false_eq_true, ite_false]
    split
    · simp [WP.spec_ok]
    · rename_i idle
      have zeroVal : work.val = 0 := by simpa using idle
      have zero : work = 0#usize := UScalar.val_eq_imp _ _ (by simpa using zeroVal)
      cases awaitingProbe
      · simp only [Bool.false_eq_true, ite_false]
        apply WP.spec_mono (quiet_inputs_spec native host read law left right)
        intro out verified a b returned
        exact ⟨zero, trivial, verified a b returned⟩
      · simp [WP.spec_ok]
  · simp [WP.spec_ok]

structure ClosureView (S Error : Type) where
  sealed : S → Usize → core.result.Result Bool Error
  observeRoot : S → Usize → core.result.Result Bool Error → S → Prop
  pending : S → Usize → Usize
  localProbe : S → Usize → core.result.Result (Option completion.LocalProbe) Error
  inputs : S → Usize → core.result.Result (Bool × InputProgress × InputProgress) Error
  resume : S → Usize → Usize → core.result.Result Unit Error → S → Prop
  sealTable : S → Usize → core.result.Result Unit Error → S → Prop
  component : S → Usize → core.result.Result Unit Error → S → Prop

/-- The host reads one table and records each effect against the physical state
that performed it, including failures reported by mutating callbacks. -/
structure ClosureLaws {S Error : Type} (host : completion.TableClosure S Error)
    (view : ClosureView S Error) (valid : S → Prop) : Prop where
  sealed : ∀ state table, valid state → host.sealed state table ⦃ seen => seen = view.sealed state table ⦄
  observeRoot : ∀ state table, valid state → host.observe_root state table ⦃ (seen, after) =>
    valid after ∧ view.observeRoot state table seen after ⦄
  pending : ∀ state table, valid state → host.row_work state table ⦃ count => count = view.pending state table ⦄
  localProbe : ∀ state table, valid state → host.local_probe state table ⦃ seen => seen = view.localProbe state table ⦄
  inputs : ∀ state table, valid state → host.inputs state table ⦃ seen => seen = view.inputs state table ⦄
  resume : ∀ state table instruction, valid state → host.resume_activation state table instruction ⦃ (result, after) =>
    valid after ∧ view.resume state table instruction result after ⦄
  sealTable : ∀ state table, valid state → host.«seal» state table ⦃ (result, after) =>
    valid after ∧ view.sealTable state table result after ⦄
  component : ∀ state table, valid state → host.request_component state table ⦃ (result, after) =>
    valid after ∧ view.component state table result after ⦄

def ProbeSelection (probe : completion.LocalProbe) : Option Usize → Prop
  | none => probe.closed = false
  | some instruction => probe.closed = true ∧
      instruction = if probe.empty then probe.retained else probe.original

private theorem probe_selection_spec (probe : completion.LocalProbe) :
    completion.resolve_probe probe.closed probe.empty probe.original probe.retained ⦃ choice =>
      ProbeSelection probe choice ⦄ := by
  unfold completion.resolve_probe
  cases closed : probe.closed <;> cases empty : probe.empty <;>
    simp [closed, empty, ProbeSelection, WP.spec_ok]

/-- The locally owned closure decision after the root observer leaves the
table to its usual row work, probe, and registered inputs. -/
inductive LocalClosureStep {S Error : Type} (view : ClosureView S Error)
    (state : S) (table : Usize) : core.result.Result Unit Error → S → Prop where
  | pending : (view.pending state table).val ≠ 0 → LocalClosureStep view state table (.Ok ()) state
  | probeFailed {error} :
      (view.pending state table).val = 0 → view.localProbe state table = .Err error →
      LocalClosureStep view state table (.Err error) state
  | probeWait {probe} :
      (view.pending state table).val = 0 → view.localProbe state table = .Ok (some probe) →
      ProbeSelection probe none → LocalClosureStep view state table (.Ok ()) state
  | resume {probe instruction result after} :
      (view.pending state table).val = 0 → view.localProbe state table = .Ok (some probe) →
      ProbeSelection probe (some instruction) → view.resume state table instruction result after →
      LocalClosureStep view state table result after
  | inputsFailed {error} :
      (view.pending state table).val = 0 → view.localProbe state table = .Ok none →
      view.inputs state table = .Err error → LocalClosureStep view state table (.Err error) state
  | sealedReady {join left right result after} :
      view.localProbe state table = .Ok none → view.inputs state table = .Ok (join, left, right) →
      Ready (view.pending state table).val join left right → view.sealTable state table result after →
      LocalClosureStep view state table result after
  | component {join left right result after} :
      (view.pending state table).val = 0 → view.localProbe state table = .Ok none →
      view.inputs state table = .Ok (join, left, right) → ¬ Ready (view.pending state table).val join left right →
      view.component state table result after → LocalClosureStep view state table result after

inductive ClosureStep {S Error : Type} (view : ClosureView S Error) (state : S) (table : Usize) :
    core.result.Result Unit Error → S → Prop where
  | sealedFailed {error} : view.sealed state table = .Err error → ClosureStep view state table (.Err error) state
  | alreadySealed : view.sealed state table = .Ok true → ClosureStep view state table (.Ok ()) state
  | rootFailed {error after} :
      view.sealed state table = .Ok false → view.observeRoot state table (.Err error) after →
      ClosureStep view state table (.Err error) after
  | rootOwns {after} :
      view.sealed state table = .Ok false → view.observeRoot state table (.Ok true) after →
      ClosureStep view state table (.Ok ()) after
  | localCheck {observed result after} :
      view.sealed state table = .Ok false → view.observeRoot state table (.Ok false) observed →
      LocalClosureStep view observed table result after → ClosureStep view state table result after

private theorem closure_effect_spec {S Error : Type} (seen : core.result.Result Unit Error) (state : S)
    (post : core.result.Result Unit Error × S → Prop) (step : post (seen, state)) :
    (do
      let flow ← core.result.Result.Insts.CoreOpsTry.branch seen
      match flow with
      | .Continue _ => ok (core.result.Result.Ok (), state)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Error) residual
        ok (error, state)) ⦃ post ⦄ := by
  cases seen with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact step
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact step

/-- The production closure check only seals through the local Ready decision
or the root observer's own controller. Every other branch retains its own
record of the reads and effects that caused it to wait, resume, or request work. -/
theorem check_table_spec {S Error : Type} {host : completion.TableClosure S Error}
    {view : ClosureView S Error} {valid : S → Prop} (laws : ClosureLaws host view valid)
    (state : S) (table : Usize) (ready : valid state) :
    completion.check_table host state table ⦃ (result, after) =>
      valid after ∧ ClosureStep view state table result after ⦄ := by
  unfold completion.check_table
  refine WP.spec_bind (laws.sealed state table ready) ?_
  intro prior readPrior
  change Std.bind _ _ ⦃ _ => _ ⦄
  cases prior with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨ready, .sealedFailed readPrior.symm⟩
  | Ok sealed =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases sealed with
    | true => exact (WP.spec_ok _).mpr ⟨ready, .alreadySealed readPrior.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine WP.spec_bind (laws.observeRoot state table ready) ?_
      rintro ⟨rootChoice, observed⟩ ⟨observedValid, rootObserved⟩
      change Std.bind _ _ ⦃ _ => _ ⦄
      cases rootChoice with
      | Err error =>
        simp only [Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        exact ⟨observedValid, .rootFailed readPrior.symm rootObserved⟩
      | Ok owned =>
        simp only [Std.bind_ok]
        cases owned with
        | true => exact (WP.spec_ok _).mpr ⟨observedValid, .rootOwns readPrior.symm rootObserved⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step with laws.pending observed table observedValid as ⟨pending, readsPending⟩
          split
          · have busy : (view.pending observed table).val ≠ 0 := by scalar_tac
            exact (WP.spec_ok _).mpr ⟨observedValid, .localCheck readPrior.symm rootObserved (.pending busy)⟩
          · have idle : (view.pending observed table).val = 0 := by scalar_tac
            refine WP.spec_bind (laws.localProbe observed table observedValid) ?_
            intro probe readProbe
            change Std.bind _ _ ⦃ _ => _ ⦄
            cases probe with
            | Err error =>
              simp only [Std.bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
              exact
                ⟨observedValid, .localCheck readPrior.symm rootObserved (.probeFailed idle readProbe.symm)⟩
            | Ok found =>
              simp only [Std.bind_ok]
              cases found with
              | some probe =>
                step with probe_selection_spec probe as ⟨instruction, selection⟩
                cases instruction with
                | none =>
                  exact (WP.spec_ok _).mpr
                    ⟨observedValid, .localCheck readPrior.symm rootObserved (.probeWait idle readProbe.symm selection)⟩
                | some selected =>
                  refine WP.spec_bind (laws.resume observed table selected observedValid) ?_
                  rintro ⟨result, after⟩ ⟨afterValid, resumed⟩
                  change Std.bind _ _ ⦃ _ => _ ⦄
                  refine closure_effect_spec result after _ ?_
                  exact ⟨afterValid, .localCheck readPrior.symm rootObserved (.resume idle readProbe.symm selection resumed)⟩
              | none =>
                refine WP.spec_bind (laws.inputs observed table observedValid) ?_
                intro inputs readInputs
                change Std.bind _ _ ⦃ _ => _ ⦄
                cases inputs with
                | Err error =>
                  simp only [Std.bind_ok,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                  exact
                    ⟨observedValid, .localCheck readPrior.symm rootObserved (.inputsFailed idle readProbe.symm readInputs.symm)⟩
                | Ok values =>
                  simp only [Std.bind_ok]
                  obtain ⟨join, left, right⟩ := values
                  step with can_close_spec pending join left right as ⟨closing, condition⟩
                  cases closing with
                  | true =>
                    have exactReady : Ready (view.pending observed table).val join left right := by
                      rw [← readsPending]
                      exact condition.mp rfl
                    simp only [ite_true]
                    refine WP.spec_bind (laws.sealTable observed table observedValid) ?_
                    rintro ⟨result, after⟩ ⟨afterValid, sealedAt⟩
                    change Std.bind _ _ ⦃ _ => _ ⦄
                    refine closure_effect_spec result after _ ?_
                    exact ⟨afterValid,
                      .localCheck readPrior.symm rootObserved (.sealedReady readProbe.symm readInputs.symm exactReady sealedAt)⟩
                  | false =>
                    have unready : ¬ Ready (view.pending observed table).val join left right := by
                      rw [← readsPending]
                      exact fun h => Bool.noConfusion (condition.mpr h)
                    simp only [Bool.false_eq_true, ite_false]
                    refine WP.spec_bind (laws.component observed table observedValid) ?_
                    rintro ⟨result, after⟩ ⟨afterValid, requested⟩
                    change Std.bind _ _ ⦃ _ => _ ⦄
                    refine closure_effect_spec result after _ ?_
                    exact ⟨afterValid, .localCheck readPrior.symm rootObserved
                      (.component idle readProbe.symm readInputs.symm unready requested)⟩

structure ComponentRequestView (State : Type) where
  retained : State → completion.ComponentProbe → State → Prop
  released : State → Usize → State → Prop

structure ComponentRequestLaws {State : Type} (native : completion.ComponentRequests State)
    (view : ComponentRequestView State) (valid : State → Prop) : Prop where
  retain : ∀ state probe, valid state → native.retain_component state probe ⦃ after =>
    valid after ∧ view.retained state probe after ⦄
  release : ∀ state root, valid state → native.release_component state root ⦃ after =>
    valid after ∧ view.released state root after ⦄

def ComponentEffect {State Error : Type} (requests : ComponentRequestView State)
    (closure : ClosureView State Error) (convert : completion.ComponentError → Error)
    (stamped : State) (probe : completion.ComponentProbe)
    (visit : core.result.Result completion.ProbeResult completion.ComponentError)
    (result : core.result.Result Unit Error) (after : State) : Prop :=
  match visit with
  | .Err error => result = .Err (convert error) ∧ after = stamped
  | .Ok .Pending => result = .Ok () ∧ requests.retained stamped probe after
  | .Ok (.Busy root) => result = .Ok () ∧ requests.released stamped root after
  | .Ok (.Retry root) => ∃ released, requests.released stamped root released ∧
      ClosureStep closure released root result after
  | .Ok (.Sealed root) => ∃ released, requests.released stamped root released ∧
      closure.sealTable released root result after

/-- The scheduler applies the result of the same native visit. A completed
walk releases its request and invokes the ordinary table seal on its root. -/
theorem advance_component_spec {State Error : Type}
    (graph : completion.ComponentGraph State)
    {closure : completion.TableClosure State Error} {requests : completion.ComponentRequests State}
    (conversion : core.convert.From Error completion.ComponentError)
    {closureView : ClosureView State Error} {requestView : ComponentRequestView State}
    {valid : State → Prop} (closureLaw : ClosureLaws closure closureView valid)
    (requestLaw : ComponentRequestLaws requests requestView valid)
    (convert : completion.ComponentError → Error)
    (convertLaw : ∀ error, conversion.from error ⦃ out => out = convert error ⦄)
    {before stamped : State} {probe next : completion.ComponentProbe}
    {visit : core.result.Result completion.ProbeResult completion.ComponentError}
    (served : completion.service_component graph before probe = .ok (visit, stamped, next))
    (ready : valid stamped) :
    completion.advance_component graph closure requests conversion before probe ⦃ (result, after) =>
      valid after ∧ ComponentEffect requestView closureView convert stamped next visit result after ⦄ := by
  unfold completion.advance_component
  rw [served, bind_ok]
  cases visit with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    have mapped : (do
        let value ← conversion.from error
        ok (core.result.Result.Err value : core.result.Result Unit Error)) ⦃
      out => out = .Err (convert error) ⦄ := by
      step with convertLaw error as ⟨value, mapped⟩
      simp [mapped]
    step with mapped as ⟨reported, exactError⟩
    simp [ComponentEffect, ready, exactError]
  | Ok outcome =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases outcome with
    | Pending =>
      step with requestLaw.retain stamped next ready as ⟨after, validAfter, retained⟩
      simp [ComponentEffect, validAfter, retained]
    | Busy root =>
      step with requestLaw.release stamped root ready as ⟨after, validAfter, released⟩
      simp [ComponentEffect, validAfter, released]
    | Retry root =>
      step with requestLaw.release stamped root ready as ⟨state, stateValid, released⟩
      step with check_table_spec closureLaw state root stateValid as ⟨result, after, afterValid, decided⟩
      exact closure_effect_spec result after _ ⟨afterValid, state, released, decided⟩
    | Sealed root =>
      step with requestLaw.release stamped root ready as ⟨state, stateValid, released⟩
      step with closureLaw.sealTable state root stateValid as ⟨result, after, afterValid, sealed⟩
      exact closure_effect_spec result after _ ⟨afterValid, state, released, sealed⟩

/-- For an open ordinary table whose root observer leaves a Ready local
frontier, the native check invokes the table's seal callback. -/
theorem ClosureStep.seals_ready {S Error : Type} {view : ClosureView S Error}
    {state after : S} {table : Usize} {result : core.result.Result Unit Error}
    (decision : ClosureStep view state table result after)
    (unsealed : view.sealed state table = .Ok false)
    (unhandled : ∀ choice observed, view.observeRoot state table choice observed → choice = .Ok false)
    (localReady : ∀ observed, view.observeRoot state table (.Ok false) observed →
      view.localProbe observed table = .Ok none ∧
        ∃ join left right, view.inputs observed table = .Ok (join, left, right) ∧
          Ready (view.pending observed table).val join left right) :
    ∃ observed, view.observeRoot state table (.Ok false) observed ∧
      view.sealTable observed table result after := by
  cases decision with
  | sealedFailed read => simp [unsealed] at read
  | alreadySealed read => simp [unsealed] at read
  | rootFailed _ report => cases unhandled _ _ report
  | rootOwns _ report => cases unhandled _ _ report
  | @localCheck observed result after _ reported decision =>
    obtain ⟨noProbe, join, left, right, atInputs, closeReady⟩ := localReady observed reported
    refine ⟨observed, reported, ?_⟩
    cases decision with
    | pending busy => exact False.elim (busy closeReady.1)
    | probeFailed _ read => simp [noProbe] at read
    | probeWait _ read _ => simp [noProbe] at read
    | resume _ read _ _ => simp [noProbe] at read
    | inputsFailed _ _ read => simp [atInputs] at read
    | sealedReady _ _ _ effect => exact effect
    | component _ _ read notReady _ =>
      have same := core.result.Result.Ok.inj (read.symm.trans atInputs)
      injection same with sameJoin sameInputs
      injection sameInputs with sameLeft sameRight
      subst_vars
      exact False.elim (notReady closeReady)

/-- A transition from open to closed in an ordinary check records the
input states and the exact readiness decision that invoked the seal. -/
theorem ClosureStep.ordinary_seal_event {S Error : Type} {view : ClosureView S Error}
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (decision : ClosureStep view before table result after)
    (openBefore : view.sealed before table = .Ok false)
    (ordinary : ∀ choice observed, view.observeRoot before table choice observed →
      choice = .Ok false ∧ view.sealed observed table = .Ok false)
    (resumesOpen : ∀ observed instruction, view.resume observed table instruction result after →
      view.sealed observed table = .Ok false → view.sealed after table = .Ok false)
    (requestsOpen : ∀ observed, view.component observed table result after →
      view.sealed observed table = .Ok false → view.sealed after table = .Ok false)
    (closedAfter : view.sealed after table = .Ok true) :
    ∃ observed join left right, view.observeRoot before table (.Ok false) observed ∧
      view.localProbe observed table = .Ok none ∧ view.inputs observed table = .Ok (join, left, right) ∧
      Ready (view.pending observed table).val join left right ∧ view.sealTable observed table result after := by
  cases decision with
  | sealedFailed read => simp [openBefore] at read
  | alreadySealed => simp [openBefore] at closedAfter
  | rootFailed _ seen => cases (ordinary _ _ seen).1
  | rootOwns _ seen => cases (ordinary _ _ seen).1
  | @localCheck observed result after _ seen localCheck =>
    have stillOpen := (ordinary _ _ seen).2
    cases localCheck with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ =>
      simp [stillOpen] at closedAfter
    | resume _ _ _ effect => simp [resumesOpen observed _ effect stillOpen] at closedAfter
    | component _ _ _ _ requested => simp [requestsOpen observed requested stillOpen] at closedAfter
    | sealedReady withoutProbe inputs ready sealed =>
      exact ⟨observed, _, _, _, seen, withoutProbe, inputs, ready, sealed⟩

theorem check_table_seals_ready {S Error : Type} {host : completion.TableClosure S Error}
    {view : ClosureView S Error} {valid : S → Prop} (laws : ClosureLaws host view valid)
    (state : S) (table : Usize) (validState : valid state)
    (unsealed : view.sealed state table = .Ok false)
    (unhandled : ∀ choice observed, view.observeRoot state table choice observed → choice = .Ok false)
    (localReady : ∀ observed, view.observeRoot state table (.Ok false) observed →
      view.localProbe observed table = .Ok none ∧
        ∃ join left right, view.inputs observed table = .Ok (join, left, right) ∧
          Ready (view.pending observed table).val join left right) :
    completion.check_table host state table ⦃ (result, after) =>
      valid after ∧ ∃ observed, view.observeRoot state table (.Ok false) observed ∧
        view.sealTable observed table result after ⦄ := by
  refine WP.spec_mono (check_table_spec laws state table validState) ?_
  rintro ⟨result, after⟩ ⟨kept, decision⟩
  exact ⟨kept, decision.seals_ready unsealed unhandled localReady⟩

/-- Observations of a sealed producer are exact. A drained reader has
applied its whole retained prefix to its own input of the row operation. -/
structure InputAt {A : Type} (expected delivered : Set A) (progress : InputProgress) : Prop where
  allDelivered : Drained progress → delivered = expected
  empty : progress = .Empty → expected = ∅

theorem input_at_of_cursor {A Row : Type} (denote : List Row → Set A)
    (expected : Set A) (retained : List Row) (closed : Bool) (cursor : Nat) (progress : InputProgress)
    (reported : ProgressAt closed cursor retained.length progress)
      (exactRows : closed = true → denote retained = expected)
    (noRows : denote [] = ∅) :
    InputAt expected (denote (retained.take cursor)) progress := by
  constructor
  · rintro (rfl | rfl)
    · rw [List.take_of_length_le (Nat.le_of_eq reported.2.2.symm)]
      exact exactRows reported.1
    · have empty := List.length_eq_zero_iff.mp reported.2
      simp [empty, noRows, ← exactRows reported.1]
  · intro status
    subst progress
    simpa [List.length_eq_zero_iff.mp reported.2, noRows] using (exactRows reported.1).symm

/-- With the bounded row operator's exactness and the input frontiers,
a local seal gives an exact table. The annihilation laws apply to joins,
including when their other reader still has work. -/
theorem ready_exact {A B C : Type} {pending : Nat} {join : Bool}
    {left right : InputProgress} {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C) (ready : Ready pending join left right)
    (lhs : InputAt leftFull leftSeen left) (rhs : InputAt rightFull rightSeen right)
    (ran : pending = 0 → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    output = combine leftFull rightFull := by
  rw [ran ready.1]
  rcases ready.2 with ⟨doneLeft, doneRight⟩ | ⟨isJoin, emptyLeft | emptyRight⟩
  · rw [lhs.allDelivered doneLeft, rhs.allDelivered doneRight]
  · rw [lhs.allDelivered (.inr emptyLeft), lhs.empty emptyLeft, leftZero isJoin, leftZero isJoin]
  · rw [rhs.allDelivered (.inr emptyRight), rhs.empty emptyRight, rightZero isJoin, rightZero isJoin]

/-- Compose the actual Rust completion decision with the operator's
inference receipt and the exact reader observations. -/
theorem can_close_exact {A B C : Type} (pending : Usize) (join : Bool) (left right : InputProgress)
    {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C)
    (lhs : InputAt leftFull leftSeen left) (rhs : InputAt rightFull rightSeen right)
    (ran : pending.val = 0 → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    completion.can_close pending join left right ⦃ sealed =>
      sealed = true → output = combine leftFull rightFull ⦄ := by
  apply WP.spec_mono (can_close_spec pending join left right)
  intro _ exactSeal sealed
  exact ready_exact combine (exactSeal.mp sealed) lhs rhs ran leftZero rightZero

/-- A complete public report requires the root seal. An exact root may
finish while unrelated work remains. -/
theorem query_lifecycle_spec (queued : Bool) (count : Outstanding) (failed : Bool)
    (first next : U64) (closedRoot : Bool) :
    completion.query_lifecycle queued count failed first next closedRoot ⦃ status =>
      (status = .Complete ↔
        closedRoot = true ∧ ((failed = false ∧ queued = false ∧ RuntimeAgenda.NoObligations count ∧ first = next) ∨
        (failed = false ∧ queued = true ∧ first < next))) ∧
      (status = .Pending ↔ failed = false ∧ queued = true ∧ first < next ∧ closedRoot = false) ∧
      (status = .Failed ↔ failed = true) ⦄ := by
  unfold completion.query_lifecycle
  step with RuntimeAgenda.checked_lifecycle_spec queued count failed first next as ⟨status, complete, pending, failure⟩
  cases status <;> cases closedRoot <;> simp_all [WP.spec_ok]

open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect in
theorem saved_report_exact {P : Program} {query : Rel} {plan : DecodedPlan}
    (compiled : plan.SourceAt P query) (observed : Demand → Assignment → Prop)
    (sound : Supported plan plan.sorts.interp (fun _ => observed))
    (settled : Saved (plan := plan) (M := plan.sorts.interp) ⟨plan.root, []⟩ (fun _ => observed)) :
    rootReport plan (fun _ => observed) 0 = P.pairs query := by
  obtain ⟨_, saved⟩ := settled
  refine le_antisymm (root_report_sound compiled sound 0) ?_
  intro pair found
  obtain ⟨span, derived, witnessed⟩ := mem_pairs_iff_derives.mp found
  obtain ⟨depth, stage⟩ := plan.root_symbolic_stage compiled derived
  obtain ⟨σ, lhs, rhs, source⟩ := stage witnessed
  exact ⟨σ, lhs, rhs, saved depth σ ⟨by simp [DemandSemantics.Holds], source⟩⟩

open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect in
/-- A public completion observes the entire sealed relation. The proof uses
table denotation, so the physical form of retained answers is immaterial. -/
theorem query_completion_exact {P : Program} {query : Rel} {plan : DecodedPlan}
    (compiled : plan.SourceAt P query) (observed : Demand → Assignment → Prop)
    (sound : Supported plan plan.sorts.interp (fun _ => observed))
    (queued : Bool) (count : Outstanding) (failed : Bool) (first next : U64) (closedRoot : Bool)
    (settled : closedRoot = true →
      Saved (plan := plan) (M := plan.sorts.interp) ⟨plan.root, []⟩ (fun _ => observed)) :
    completion.query_lifecycle queued count failed first next closedRoot ⦃ status =>
      status = .Complete → rootReport plan (fun _ => observed) 0 = P.pairs query ⦄ := by
  refine WP.spec_mono (query_lifecycle_spec queued count failed first next closedRoot) ?_
  intro status ⟨complete, _, _⟩ finished
  exact saved_report_exact compiled observed sound (settled (complete.mp finished).1)

end RwLogVerified.RuntimeCompletion
