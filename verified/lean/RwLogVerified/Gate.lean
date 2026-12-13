import RwLogVerified.DirectReference.Normalization
import RwLogVerified.Portfolio
import RwLogVerified.SortEncode
import RwLogVerified.SourceKey

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate rwlog_certificate.rwlog_sorts
open SourceCertificate (returnedBind)

theorem result_witness {α : Type} {computation : Result α} {post : α → Prop}
    (checked : computation ⦃ post ⦄) : ∃ output, computation = .ok output ∧ post output := by
  cases computation with
  | ret output => exact ⟨output, rfl, (WP.spec_ok _).mp checked⟩
  | vis effect k => exact ((WP.spec_vis effect k).mp checked).elim
  | div => exact (WP.spec_div.mp checked).elim

/-- Each event records the result of one actual protected step or one graph
slot. The graph may only consume budget. -/
def lane : Option machine.Step → portfolio.Lane
  | none => .Graph
  | some _ => .Reference

def emission : Option machine.Step → List Usize
  | some (.Emit row) => [row]
  | _ => []

def nextStatus (event : Option machine.Step) : gate.Status :=
  match event with
  | some .Complete => .Complete
  | some .Malformed => .Malformed
  | _ => .Pending

inductive Served (available : Bool) (before : gate.Query) (event : Option machine.Step)
    (after : gate.Query) : Prop where
  | tick (pending : before.status = .Pending)
      (choose : before.reservation.take available = .ok (lane event, after.reservation))
      (run : match event with
        | none => after.reference = before.reference
        | some result => before.reference.step = .ok (result, after.reference))
      (published : after.published.val = before.published.val ++ emission event)
      (status : after.status = nextStatus event)

abbrev State := machine.Reference × portfolio.Reservation × alloc.vec.Vec Usize ×
  gate.Status × Usize × Usize

def stateQuery (state : State) : gate.Query :=
  let (reference, reservation, published, status, _, _) := state
  { reference, reservation, published, status }

def spent (state : State) : Usize := state.2.2.2.2.1

def graphSlots (state : State) : Usize := state.2.2.2.2.2

def graphCredit (event : Option machine.Step) : Nat := if event.isNone then 1 else 0

inductive Tick (work : Usize) (available : Bool) (state : State) : ControlFlow State State → Prop where
  | stop (endOfCall : work.val ≤ (spent state).val ∨ (stateQuery state).status ≠ .Pending) :
      Tick work available state (.done state)
  | run {event : Option machine.Step} {next : State}
      (bound : (spent state).val < work.val)
      (served : Served available (stateQuery state) event (stateQuery next))
      (clock : (spent next).val = (spent state).val + 1)
      (graph : (graphSlots next).val = (graphSlots state).val + graphCredit event) :
      Tick work available state (.cont next)

private theorem tick_of_success {work : Usize} {available : Bool} {state : State}
    {result : ControlFlow State State}
    (run : (fun (r, reservation, published, status, time, graph) =>
      gate.Query.advance_loop.body work available r reservation published status time graph)
      state = .ok result) :
    Tick work available state result := by
  rcases state with ⟨reference, reservation, published, status, time, graph⟩
  simp only [gate.Query.advance_loop.body] at run
  by_cases within : time < work
  · have bound : time.val < work.val := by scalar_tac
    cases status with
    | Complete =>
      simp only [within, ite_true, bind_ok, Bool.false_eq_true, ite_false] at run
      cases Result.ok_injective run
      exact .stop (.inr (by simp [stateQuery]))
    | Malformed =>
      simp only [within, ite_true, bind_ok, Bool.false_eq_true, ite_false] at run
      cases Result.ok_injective run
      exact .stop (.inr (by simp [stateQuery]))
    | Pending =>
      simp only [within, ite_true, bind_ok] at run
      have stepTime := Usize.add_spec (x := time) (y := 1#usize) (by scalar_tac)
      have chosen : ∃ choice, reservation.take available = .ok choice := by
        cases reservation with
        | mk referenceNext =>
          cases referenceNext <;> cases available <;> simp [portfolio.Reservation.take]
      obtain ⟨⟨selected, nextReservation⟩, choose⟩ := chosen
      rw [choose, bind_ok] at run
      cases selected
      case Graph =>
        change (do
          let (r, reservation, v, status, slots) ← (do
            let nextGraph ← graph + 1#usize
            ok (reference, nextReservation, published, gate.Status.Pending, nextGraph))
          let nextTime ← time + 1#usize
          ok (cont (r, reservation, v, status, nextTime, slots))) = .ok result at run
        simp only [bind_assoc_eq, bind_tc_ok] at run
        obtain ⟨nextGraph, graphOk, run⟩ := returnedBind run
        obtain ⟨nextTime, timeOk, run⟩ := returnedBind run
        cases Result.ok_injective run
        have count := UScalar.add_equiv graph 1#usize
        rw [graphOk] at count
        rw [timeOk, WP.spec_ok] at stepTime
        refine .run (event := none) bound (.tick rfl choose rfl (by simp [emission, stateQuery])
          rfl) stepTime ?_
        simpa [graphSlots, graphCredit] using count.2.1
      case Reference =>
        change Std.bind
          (Std.bind reference.step (fun (event, r) =>
            Std.bind
              (match event with
              | .Pending => ok (published, gate.Status.Pending)
              | .Emit row => Std.bind (alloc.vec.Vec.push published row)
                  fun v => ok (v, gate.Status.Pending)
              | .Complete => ok (published, gate.Status.Complete)
              | .Malformed => ok (published, gate.Status.Malformed))
              (fun (v, status) => ok (r, nextReservation, v, status, graph))))
          (fun (r, reservation, v, status, slots) =>
            Std.bind (time + 1#usize)
              fun nextTime => ok (cont (r, reservation, v, status, nextTime, slots))) =
          .ok result at run
        simp only [Std.bind_assoc, bind_ok] at run
        obtain ⟨⟨event, nextReference⟩, referenceOk, run⟩ := returnedBind run
        cases event with
        | Pending =>
          simp (config := { zetaHave := true }) only [bind_ok] at run
          obtain ⟨nextTime, timeOk, run⟩ := returnedBind run
          cases Result.ok_injective run
          rw [timeOk, WP.spec_ok] at stepTime
          exact .run (event := some .Pending) bound
            (.tick rfl choose referenceOk (by simp [emission, stateQuery]) rfl) stepTime (by
              simp [graphSlots, graphCredit])
        | Complete =>
          simp (config := { zetaHave := true }) only [bind_ok] at run
          obtain ⟨nextTime, timeOk, run⟩ := returnedBind run
          cases Result.ok_injective run
          rw [timeOk, WP.spec_ok] at stepTime
          exact .run (event := some .Complete) bound
            (.tick rfl choose referenceOk (by simp [emission, stateQuery]) rfl) stepTime (by
              simp [graphSlots, graphCredit])
        | Malformed =>
          simp (config := { zetaHave := true }) only [bind_ok] at run
          obtain ⟨nextTime, timeOk, run⟩ := returnedBind run
          cases Result.ok_injective run
          rw [timeOk, WP.spec_ok] at stepTime
          exact .run (event := some .Malformed) bound
            (.tick rfl choose referenceOk (by simp [emission, stateQuery]) rfl) stepTime (by
              simp [graphSlots, graphCredit])
        | Emit row =>
          simp only [Std.bind_assoc, bind_ok] at run
          obtain ⟨nextPublished, pushed, run⟩ := returnedBind run
          obtain ⟨nextTime, timeOk, run⟩ := returnedBind run
          cases Result.ok_injective run
          rw [timeOk, WP.spec_ok] at stepTime
          have appended : nextPublished.val = published.val ++ [row] := by
            unfold alloc.vec.Vec.push at pushed
            dsimp only at pushed
            split at pushed
            · cases Result.ok_injective pushed
              simp
            · simp at pushed
          exact .run (event := some (.Emit row)) bound
            (.tick rfl choose referenceOk appended rfl) stepTime (by simp [graphSlots, graphCredit])
  · simp only [within, ite_false] at run
    cases Result.ok_injective run
    exact .stop (.inl (by simp only [spent]; scalar_tac))

private def body (work : Usize) (available : Bool) (state : State) :
    Result (ControlFlow State State) :=
  let (reference, reservation, published, status, time, graph) := state
  gate.Query.advance_loop.body work available reference reservation published status time graph

/-- A chronological trace for a single call, retaining the concrete loop
states and all selected protected outcomes. -/
inductive Service (work : Usize) (available : Bool) :
    State → List (Option machine.Step) → State → Prop where
  | stop {state : State}
      (reason : work.val ≤ (spent state).val ∨ (stateQuery state).status ≠ .Pending) :
      Service work available state [] state
  | more {start middle final : State} {event : Option machine.Step} {events : List (Option machine.Step)}
      (within : (spent start).val < work.val)
      (served : Served available (stateQuery start) event (stateQuery middle))
      (clock : (spent middle).val = (spent start).val + 1)
      (graph : (graphSlots middle).val = (graphSlots start).val + graphCredit event)
      (next : Service work available middle events final) :
      Service work available start (event :: events) final

private theorem loop_trace {work : Usize} {available : Bool} {start final : State}
    (executed : loop (body work available) start = .ok final) :
    ∃ events, Service work available start events final := by
  generalize ranked : work.val - (spent start).val = rank
  induction rank using Nat.strong_induction_on generalizing start with
  | h rank ih =>
    rw [loop.eq_1] at executed
    obtain ⟨outcome, tick, finish⟩ := returnedBind executed
    have meaning := tick_of_success tick
    cases meaning with
    | stop reason =>
      cases Result.ok_injective finish
      exact ⟨[], .stop reason⟩
    | @run event middle within served clock graph =>
      obtain ⟨events, rest⟩ := ih (work.val - (spent middle).val) (by omega) finish rfl
      exact ⟨event :: events, .more within served clock graph rest⟩

abbrev state (query : gate.Query) (time graph : Usize) : State :=
  (query.reference, query.reservation, query.published, query.status, time, graph)

theorem advance_trace {before after : gate.Query} {work : Usize} {available : Bool} {out : gate.Advance}
    (run : before.advance work available = .ok (out, after)) :
    ∃ events, Service work available (state before 0#usize 0#usize) events
      (state after out.spent out.graph_slots) ∧
      out.first.val = before.published.val.length ∧ out.end.val = after.published.val.length ∧
      out.status = after.status := by
  unfold gate.Query.advance at run
  dsimp only at run
  obtain ⟨⟨reference, reservation, published, status, time, graph⟩, exec, finish⟩ :=
    returnedBind run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  obtain ⟨events, trace⟩ := loop_trace (work := work) (available := available)
    (start := state before 0#usize 0#usize) exec
  exact ⟨events, trace, by simp, by simp, rfl⟩

theorem Service.summary {work : Usize} {available : Bool} {before after : State}
    {events : List (Option machine.Step)} (trace : Service work available before events after) :
    (spent after).val = (spent before).val + events.length ∧
    (graphSlots after).val = (graphSlots before).val + (events.map graphCredit).sum ∧
    (stateQuery after).published.val =
      (stateQuery before).published.val ++ events.flatMap emission ∧
    (work.val ≤ (spent after).val ∨ (stateQuery after).status ≠ .Pending) ∧
    Portfolio.Trace (stateQuery before).reservation (events.map fun _ => available)
      (events.map lane) := by
  induction trace with
  | stop reason => exact ⟨by simp, by simp, by simp, reason, .nil _⟩
  | more _ served clock graph _ ih =>
    obtain ⟨time, reserved, published, stop, choices⟩ := ih
    cases served with
    | tick _ choose _ emitted _ =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      exact ⟨by omega, by omega, by rw [published, emitted, List.append_assoc], stop,
        .cons choose choices⟩

/-- A successful public call publishes precisely the rows emitted by actual
protected steps, and reserves at least half of the spent work for that lane. -/
theorem advance_publication {before after : gate.Query} {work : Usize}
    {available : Bool} {out : gate.Advance}
    (run : before.advance work available = .ok (out, after)) :
    ∃ events, Service work available (state before 0#usize 0#usize) events
      (state after out.spent out.graph_slots) ∧
      out.first.val = before.published.val.length ∧ out.end.val = after.published.val.length ∧
      after.published.val = before.published.val ++ events.flatMap emission ∧
      out.status = after.status ∧
      out.spent.val / 2 ≤ Portfolio.referenceCount (events.map lane) := by
  obtain ⟨events, trace, first, last, status⟩ := advance_trace run
  obtain ⟨time, _, published, _, choices⟩ := trace.summary
  have reserved := Portfolio.reference_reservation choices
  have clock : out.spent.val = events.length := by simpa [spent, state] using time
  exact ⟨events, trace, first, last, published, status, by simpa [clock] using reserved⟩

/-- Completion on a previously pending gate comes from a protected step. -/
theorem Service.completed {work : Usize} {available : Bool} {before after : State}
    {events : List (Option machine.Step)} (trace : Service work available before events after)
    (pending : (stateQuery before).status = .Pending)
    (complete : (stateQuery after).status = .Complete) :
    some machine.Step.Complete ∈ events := by
  induction trace with
  | stop _ => rw [pending] at complete; cases complete
  | @more start middle final event events _ served _ _ rest ih =>
    cases served with
    | tick _ _ _ _ status =>
      apply List.mem_cons.mpr
      by_cases next : (stateQuery middle).status = .Pending
      · exact .inr (ih next complete)
      · have terminal : middle = final := by
          cases rest with
          | stop _ => rfl
          | more _ nextServed _ _ _ =>
            cases nextServed with
            | tick pending _ _ _ _ => exact (next pending).elim
        subst final
        have onlyComplete := status.symm.trans complete
        cases event with
        | none => cases onlyComplete
        | some event => cases event <;> first | exact .inl rfl | cases onlyComplete

private theorem row_readback (reference : machine.Reference) (id : Usize) :
    reference.row id = .ok reference.rows.val[id.val]? := by
  unfold machine.Reference.row
  let rows := alloc.vec.Vec.deref reference.rows
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice machine.Row) rows id =
      .ok rows.val[id.val]? := rfl
  dsimp only
  rw [read, Std.bind_ok]
  have sameRows : rows.val = reference.rows.val := by simp [rows, alloc.vec.Vec.deref]
  rw [sameRows]
  cases reference.rows.val[id.val]? <;> rfl

/-- The public row accessor looks up the authorized row ID, then reads the
corresponding retained row. -/
theorem answer_readback (query : gate.Query) (index : Usize) :
    query.answer index = .ok (query.published.val[index.val]?.bind
      fun row => query.reference.rows.val[row.val]?) := by
  unfold gate.Query.answer
  dsimp only
  split
  · rename_i inPrefix
    have inside : index.val < query.published.val.length := by scalar_tac
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, inside, row_readback]
  · rename_i outside
    rw [List.getElem?_eq_none (by scalar_tac)]
    rfl

/-- A finite prefix of actual protected steps. Completion is witnessed by
the final Rust step, and a pending prefix may be resumed. -/
inductive ReferenceRun : machine.Reference → Nat → List Usize → gate.Status → machine.Reference → Prop where
  | pause (before : machine.Reference) : ReferenceRun before 0 [] .Pending before
  | complete {before after : machine.Reference}
      (executed : before.step = .ok (.Complete, after)) : ReferenceRun before 1 [] .Complete after
  | pending {before middle after : machine.Reference} {steps : Nat} {rows : List Usize}
      {status : gate.Status}
      (executed : before.step = .ok (.Pending, middle))
      (rest : ReferenceRun middle steps rows status after) :
      ReferenceRun before (steps + 1) rows status after
  | emit {before middle after : machine.Reference} {steps : Nat} {row : Usize}
      {rows : List Usize} {status : gate.Status}
      (executed : before.step = .ok (.Emit row, middle))
      (rest : ReferenceRun middle steps rows status after) :
      ReferenceRun before (steps + 1) (row :: rows) status after

/-- Resume a pending native prefix with another native run, preserving the
ordered emissions and the final status. -/
theorem ReferenceRun.append_pending {before middle after : machine.Reference}
    {steps more : Nat} {seen later : List Aeneas.Std.Usize} {status : gate.Status}
    (run : ReferenceRun before steps seen .Pending middle)
    (suffix : ReferenceRun middle more later status after) :
    ReferenceRun before (steps + more) (seen ++ later) status after := by
  generalize pending : gate.Status.Pending = current at run
  induction run generalizing more later status after with
  | pause _ => simpa using suffix
  | complete _ => cases pending
  | pending executed _ ih =>
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ReferenceRun.pending executed (ih suffix pending)
  | emit executed _ ih =>
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ReferenceRun.emit executed (ih suffix pending)

private theorem reference_tick {before : gate.Query} {after : machine.Reference}
    {work time graph : Usize} {event : machine.Step}
    (pending : before.status = .Pending) (within : time.val < work.val)
    (room : before.published.val.length < Usize.max)
    (executed : before.reference.step = .ok (event, after)) :
    body work false (state before time graph) ⦃ result =>
      ∃ next reservation published clock,
        next = gate.Query.mk after reservation published (nextStatus (some event)) ∧
        published.val = before.published.val ++ emission (some event) ∧
        clock.val = time.val + 1 ∧
        result = .cont (state next clock graph) ⦄ := by
  have within' : time < work := by scalar_tac
  have selected : before.reservation.take false = .ok (.Reference, ⟨false⟩) := by
    simp [portfolio.Reservation.take]
  unfold body state
  simp (config := { zetaHave := true }) only [gate.Query.advance_loop.body, within', ite_true,
    pending, selected, executed, bind_ok]
  cases event with
  | Pending | Complete | Malformed =>
    step with Usize.add_spec (x := time) (y := 1#usize) (by scalar_tac) as ⟨clock, clockOk⟩
    exact ⟨_, _, _, clock, rfl, by simp [emission], clockOk, rfl⟩
  | Emit row =>
    step with alloc.vec.Vec.push_spec before.published row room as ⟨published, stored⟩
    step with Usize.add_spec (x := time) (y := 1#usize) (by scalar_tac) as ⟨clock, clockOk⟩
    exact ⟨_, _, _, clock, rfl, stored, clockOk, rfl⟩

private theorem stop_loop (query : gate.Query) (work clock graph : Usize)
    (done : work.val ≤ clock.val ∨ query.status ≠ .Pending) :
    loop (body work false) (state query clock graph) = .ok (state query clock graph) := by
  rw [loop.eq_1]
  by_cases within : clock < work
  · have terminal : query.status ≠ .Pending := done.resolve_left (by scalar_tac)
    cases h : query.status <;> simp_all [body, state, gate.Query.advance_loop.body]
  · simp [body, state, gate.Query.advance_loop.body, within]

private theorem loop_executes {before : gate.Query} {final : machine.Reference}
    {work time graph : Usize} {steps : Nat} {rows : List Usize} {status : gate.Status}
    (run : ReferenceRun before.reference steps rows status final)
    (pending : before.status = .Pending)
    (budget : time.val + steps ≤ work.val)
    (exhaust : status = .Pending → time.val + steps = work.val)
    (room : before.published.val.length + steps ≤ Usize.max) :
    loop (body work false) (state before time graph) ⦃ done =>
      (stateQuery done).status = status ∧ (stateQuery done).reference = final ∧
      (stateQuery done).published.val = before.published.val ++ rows ∧
      (spent done).val = time.val + steps ⦄ := by
  generalize referenceAt : before.reference = reference at run
  induction run generalizing before time with
  | pause =>
    rw [stop_loop _ _ _ _ (.inl (by have tick := exhaust rfl; omega))]
    exact (WP.spec_ok _).mpr ⟨pending, referenceAt, by simp [stateQuery], by simp [spent]⟩
  | complete ran =>
    rw [← referenceAt] at ran
    rw [loop.eq_1]
    apply WP.spec_bind (reference_tick pending (by omega) (by omega) ran)
    rintro _ ⟨next, _, _, clock, rfl, emitted, advanced, rfl⟩
    change loop (body work false) (state (gate.Query.mk _ _ _ .Complete) clock graph) ⦃ _ => _ ⦄
    rw [stop_loop _ _ _ _ (.inr (by simp))]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, emitted, advanced⟩
  | @pending _ middle _ n rows status ran _ ih =>
    rw [← referenceAt] at ran
    rw [loop.eq_1]
    apply WP.spec_bind (reference_tick pending (by omega) (by omega) ran)
    rintro _ ⟨next, _, published, clock, rfl, emitted, advanced, rfl⟩
    have kept : published.val = before.published.val := by simpa [emission] using emitted
    have room' : published.val.length + n ≤ Usize.max := by rw [kept]; omega
    refine WP.spec_mono (ih rfl (by omega) (fun same => by have := exhaust same; omega) room' rfl) ?_
    intro done ⟨finished, arrived, published, spentAt⟩
    exact ⟨finished, arrived, published.trans (by rw [kept]), by omega⟩
  | @emit _ middle _ n row rows status ran _ ih =>
    rw [← referenceAt] at ran
    rw [loop.eq_1]
    apply WP.spec_bind (reference_tick pending (by omega) (by omega) ran)
    rintro _ ⟨next, _, published, clock, rfl, emitted, advanced, rfl⟩
    have wrote : published.val = before.published.val ++ [row] := emitted
    have length : published.val.length = before.published.val.length + 1 := by simp [wrote]
    have room' : published.val.length + n ≤ Usize.max := by omega
    refine WP.spec_mono (ih rfl (by omega) (fun same => by have := exhaust same; omega) room' rfl) ?_
    intro done ⟨finished, arrived, published, spentAt⟩
    exact ⟨finished, arrived, published.trans (by simp [wrote]), by omega⟩

/-- The actual protected-only gate executes a finite reference prefix,
publishes its rows in order, and preserves successful reference completion.
A pending prefix is supplied with its exact work budget. -/
theorem advance_executes_native_run (before : gate.Query) (work : Usize)
    {final : machine.Reference} {steps : Nat} {rows : List Usize} {status : gate.Status}
    (run : ReferenceRun before.reference steps rows status final)
    (pending : before.status = .Pending) (budget : steps ≤ work.val)
    (exhaust : status = .Pending → steps = work.val)
    (room : before.published.val.length + steps ≤ Usize.max) :
    before.advance work false ⦃ out after =>
      out.status = status ∧ after.status = status ∧ after.reference = final ∧
      after.published.val = before.published.val ++ rows ∧ out.spent.val = steps ⦄ := by
  unfold gate.Query.advance gate.Query.advance_loop
  refine WP.spec_bind (loop_executes (time := 0#usize) (graph := 0#usize)
    run pending (by simpa using budget) (by simpa using exhaust) room) ?_
  rintro ⟨reference, reservation, published, actual, time, graph⟩ ⟨closed, arrived, emitted, used⟩
  exact (WP.spec_ok _).mpr ⟨closed, closed, arrived, emitted, by simpa [spent] using used⟩

def inputTape (input : machine.Input) (claims : gate.SourceClaims) : source.SourceTape where
  symbols := claims.symbols
  sorted_symbols := claims.sorted_symbols
  terms := alloc.vec.Vec.deref input.terms
  expressions := alloc.vec.Vec.deref input.instructions
  guards := alloc.vec.Vec.deref input.guards
  definitions := claims.definitions
  bodies := alloc.vec.Vec.deref input.bodies
  sort_names := claims.sort_names
  sorts := claims.sorts
  cases := claims.cases
  arguments := claims.arguments
  exclusions := claims.exclusions
  root := input.root
  disequality := input.disequality

/-- The Rust constructor checks exactly the tape retained by the protected
cursor, and transfers the same ordered sort data to native admissibility. -/
theorem start_source {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {input : machine.Input} {claims : gate.SourceClaims} {started : gate.Query}
    {sorts : SortTransfer.NumericDeclarations}
    (run : gate.Query.checked_source view reader program query input claims = .ok (some (started, sorts))) :
    SourceCertificate.SourceAt program query (inputTape input claims) ∧
      gate.sort_declarations claims.sort_names claims.sorts claims.cases claims.arguments
        claims.exclusions = .ok (some sorts) ∧
      machine.Reference.new input = .ok started.reference ∧
      started.reference.input = input ∧ started.status = .Pending ∧ started.published.val = [] ∧
      source_index.check_order input.terms.deref input.term_order.deref = .ok true ∧
      source_index.check_ground input.terms.deref input.term_ground.deref claims.symbols.len = .ok true := by
  unfold gate.Query.checked_source at run
  dsimp only at run
  obtain ⟨valid, checked, rest⟩ := returnedBind run
  cases valid with
  | false => simp at rest
  | true =>
    simp only [ite_true] at rest
    obtain ⟨ordered, orderAt, rest⟩ := returnedBind rest
    cases ordered with
    | false => simp at rest
    | true =>
      simp only [ite_true] at rest
      obtain ⟨grounded, groundAt, rest⟩ := returnedBind rest
      cases grounded with
      | false => simp at rest
      | true =>
        simp only [ite_true] at rest
        obtain ⟨decoded, transferred, rest⟩ := returnedBind rest
        cases decoded with
        | none => simp at rest
        | some declared =>
          obtain ⟨reference, initialized, finish⟩ := returnedBind rest
          simp [portfolio.Reservation.graph_first] at finish
          obtain ⟨rfl, rfl⟩ := finish
          have actual := DirectReference.new_spec input
          rw [initialized, WP.spec_ok] at actual
          exact ⟨SourceCertificate.check_source_sound bytesAt checked, transferred, initialized,
            actual.1, rfl, rfl, orderAt, groundAt⟩

/-- The live startup checks the exact index retained with the source tape.
Its ground handles admit an injective readout agreeing with the source. -/
theorem start_ground_keys {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {input : machine.Input} {claims : gate.SourceClaims} {started : gate.Query}
    {sorts : SortTransfer.NumericDeclarations} {spell : Nat → RwLog.Sym}
    (distinct : Function.Injective spell)
    (run : gate.Query.checked_source view reader program query input claims = .ok (some (started, sorts))) :
    (input.term_order.val.map UScalar.val).Perm (List.range input.terms.val.length) ∧
      (input.term_order.val.filterMap (fun id => input.terms.val[id.val]?)).Pairwise SourceIndex.Before ∧
      ∃ key : Nat → RwLog.GTerm, Function.Injective key ∧
        (∀ i, input.term_ground.val[i]? = some true ↔ SourceIndex.GroundAt input.terms.val spell i (key i)) ∧
        ∀ i term, SourceIndex.GroundAt input.terms.val spell i term → key i = term := by
  obtain ⟨_, _, _, _, _, _, ordered, grounded⟩ := start_source bytesAt run
  obtain ⟨permutation, unique, sorted⟩ := SourceIndex.check_order_exact ordered
  have ground := SourceIndex.check_ground_exact grounded
  simp only [Runtime.Term.deref_list] at permutation unique sorted ground
  obtain ⟨key, injective, reads⟩ := SourceIndex.ground_total_key unique distinct
  refine ⟨permutation, sorted, key, injective, ?_, reads⟩
  intro i
  constructor
  · intro bit
    obtain ⟨term, read⟩ := (SourceIndex.ground_iff ground spell i).mp bit
    simpa only [reads i term read] using read
  · intro read
    exact (SourceIndex.ground_iff ground spell i).mpr ⟨key i, read⟩

/-- The declarations handed to the sort checker retain the original typed
order and spelling, including shadowed declarations. -/
theorem start_sorts {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {input : machine.Input} {claims : gate.SourceClaims} {started : gate.Query}
    {sorts : SortTransfer.NumericDeclarations}
    (run : gate.Query.checked_source view reader program query input claims = .ok (some (started, sorts))) :
    SortTransfer.OwnedSortsAt program claims.symbols sorts := by
  have checked := start_source bytesAt run
  exact SortTransfer.sort_declarations_sound checked.1.sortsAt checked.2.1

/-- The extracted structural check and startup establish the trusted
program conditions once sort admissibility has been checked. -/
theorem startup_well_formed {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {input : machine.Input} {claims : gate.SourceClaims} {started : gate.Query}
    {sorts : SortTransfer.NumericDeclarations}
    (structureChecked : gate.validate_structure index program.defs.deref query before =
      .ok (.Ok (), after))
    (run : gate.Query.checked_source view reader program query input claims = .ok (some (started, sorts)))
    (admissible : (DirectReference.sourceProgram program).sorts.WellFormed) :
    (DirectReference.sourceProgram program).WellFormed (SourceCertificate.sourceRel query) := by
  have sourceAt := (start_source bytesAt run).1
  have spans := SourceCertificate.structure_check_spans_sound structureChecked
  refine ⟨?_, ?_, admissible, ?_⟩
  · simpa only [DirectReference.sourceProgram, List.map_map, Function.comp_def] using
      sourceAt.definition_names_distinct
  · intro key present
    simp only [DirectReference.sourceProgram, List.flatMap_map] at present
    simpa only [DirectReference.sourceProgram, List.map_map, Function.comp_def] using
      sourceAt.calls_defined present
  · simpa only [DirectReference.sourceProgram, List.flatMap_map, alloc.vec.Vec.deref,
      Slice.from_val] using spans

/-- The same program and root accepted by the extracted structural check
are borrowed by the sealed startup stage. -/
theorem checked_structure_source {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {structureAt : gate.CheckedStructure}
    (run : gate.check_structure index program query before = .ok (.Ok structureAt, after)) :
    structureAt.program = program ∧ structureAt.query = query ∧
      gate.validate_structure index program.defs.deref query before = .ok (.Ok (), after) := by
  unfold gate.check_structure at run
  dsimp only at run
  obtain ⟨⟨checked, names⟩, checkedAt, returned⟩ := returnedBind run
  cases checked with
  | Err error => simp at returned
  | Ok value =>
    cases value
    obtain ⟨exactSource, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    obtain rfl := core.result.Result.Ok.inj exactSource
    exact ⟨rfl, rfl, checkedAt⟩

/-- Check the source and encode exactly its transferred sort declarations
under the actual symbol count and budget. This stage cannot release a query. -/
theorem pending_source {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader} {structureAt : gate.CheckedStructure}
    {input : machine.Input} {claims : gate.SourceClaims}
    {work left : Usize} {pending : gate.PendingStartup}
    (run : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left)) :
    gate.Query.checked_source view reader structureAt.program structureAt.query input claims =
      .ok (some (pending.query, pending.declarations)) ∧
      sort_input.encode pending.declarations.deref claims.symbols.len work = .ok (.Ok pending.encoded, left) ∧
      pending.symbol_count = claims.symbols.len := by
  unfold gate.Query.start_with_names at run
  dsimp only at run
  obtain ⟨source, checkedAt, remaining⟩ := returnedBind run
  cases source with
  | none => simp at remaining
  | some data =>
    obtain ⟨checked, sorts⟩ := data
    obtain ⟨⟨encoded, spent⟩, encodedAt, returned⟩ := returnedBind remaining
    cases encoded with
    | Err error => simp at returned
    | Ok body =>
      obtain ⟨exactPending, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      obtain rfl := Option.some.inj (core.result.Result.Ok.inj exactPending)
      exact ⟨checkedAt, encodedAt, rfl⟩

theorem owned_view_tables {owned : sort_wellformed.OwnedCertificate}
    {accepting : Slice Bool} {certificate : sort_wellformed.Certificate}
    (opened : owned.view accepting = .ok certificate) :
    certificate.states.symbols = owned.symbols.deref ∧ certificate.states.default = 0#usize ∧
      certificate.states.applications = owned.applications.deref ∧ certificate.states.accepting = accepting ∧
      certificate.states.shapes = owned.shapes.deref ∧ certificate.states.columns = owned.columns.deref ∧
      certificate.defaults = owned.defaults.deref ∧ certificate.cardinalities = owned.witnesses.deref ∧
      certificate.anchor = owned.anchor := by
  unfold sort_wellformed.OwnedCertificate.view at opened
  obtain rfl := (Result.ok_injective opened).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Finishing retains the result of preparing the exact accepted certificate,
or the empty automaton when there are no declarations. -/
theorem finish_sorts {pending : gate.PendingStartup}
    {witness : Option (sort_wellformed.OwnedCertificate × sort_wellformed.Limits)} {started : gate.AdmittedSource}
    (run : pending.finish witness = .ok (.Ok started)) :
    started.protected = pending.query ∧
      ((pending.encoded.declarations.val = [] ∧
        ground.empty pending.query.reference.input = .ok started.automaton) ∨
        (pending.encoded.declarations.val ≠ [] ∧ ∃ owned column certificate limits,
          witness = some (owned, limits) ∧ owned.columns.val[0]? = some column ∧
          owned.view column.member.deref = .ok certificate ∧
          sort_wellformed.check_prepared pending.encoded.declarations.deref certificate limits = .ok (.Ok true) ∧
          ground.prepare pending.query.reference.input pending.declarations.deref
            pending.symbol_count owned = .ok started.automaton)) := by
  unfold gate.PendingStartup.finish alloc.vec.Vec.is_empty at run
  simp only [bind_ok] at run
  split at run
  · rename_i empty
    simp only [gate.Query.input, machine.Reference.impl.input, bind_ok] at run
    obtain ⟨automaton, created, packed⟩ := returnedBind run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective packed)).symm
    exact ⟨rfl, .inl ⟨List.length_eq_zero_iff.mp (of_decide_eq_true empty), created⟩⟩
  · rename_i nonempty
    have rows : pending.encoded.declarations.val ≠ [] := by
      intro empty
      exact nonempty (by simp [alloc.vec.Vec.length, empty])
    cases witness with
    | none => simp at run
    | some both =>
      obtain ⟨owned, limits⟩ := both
      dsimp only at run
      have first : (0#usize : Usize).val = 0 := rfl
      simp only [Runtime.Term.slice_get_list, Runtime.Term.deref_list, bind_ok, first] at run
      change ((match owned.columns.val[0]? with
        | none => .ok (.Err (.Certificate (.SortCertificate .InvalidTable)))
        | some column => do
          let certificate ← owned.view column.member.deref
          let verdict ← sort_wellformed.check_prepared pending.encoded.declarations.deref certificate limits
          match verdict with
          | .Ok accepted =>
            if accepted then do
              let input ← pending.query.input
              let automaton ← ground.prepare input pending.declarations.deref pending.symbol_count owned
              .ok (.Ok ⟨pending.query, automaton⟩)
            else .ok (.Err .IllFormed)
          | .Err error => .ok (.Err (.Certificate error))) :
            Result (core.result.Result gate.AdmittedSource gate.SortStartupError)) = .ok (.Ok started) at run
      split at run
      · simp at run
      · rename_i column columnAt
        obtain ⟨certificate, opened, checked⟩ := returnedBind run
        obtain ⟨verdict, checkedAt, returned⟩ := returnedBind checked
        cases verdict with
        | Err error => simp at returned
        | Ok allowed =>
          cases allowed with
          | false => simp at returned
          | true =>
            simp only [gate.Query.input, machine.Reference.impl.input, bind_ok] at returned
            obtain ⟨automaton, prepared, packed⟩ := returnedBind returned
            obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective packed)).symm
            exact ⟨rfl, .inr ⟨rows, owned, column, certificate, limits, rfl, columnAt, opened, checkedAt, prepared⟩⟩

/-- The retained automaton comes from the certificate checked against the
same ordered source declarations and spelling table. -/
theorem startup_checked_sorts {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    {structureAt : gate.CheckedStructure} {input : machine.Input} {claims : gate.SourceClaims}
    {work left : Usize} {pending : gate.PendingStartup}
    {witness : Option (sort_wellformed.OwnedCertificate × sort_wellformed.Limits)} {started : gate.AdmittedSource}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok started)) :
    ∃ nm : Option Nat → RwLog.Sym, Function.Injective nm ∧
      (∀ i raw, claims.symbols.val[i]? = some raw → nm (some i) = raw) ∧
      Runtime.Sorts.SortDecision.SortsAt nm pending.encoded.declarations.deref
        (SortEncode.typedSorts structureAt.program) ∧
      (SortEncode.typedSorts structureAt.program).WellFormed ∧
      pending.symbol_count = claims.symbols.len ∧
      ((pending.encoded.declarations.val = [] ∧
        ground.empty started.protected.reference.input = .ok started.automaton) ∨
        ∃ owned column certificate limits,
          witness = some (owned, limits) ∧ owned.columns.val[0]? = some column ∧
          owned.view column.member.deref = .ok certificate ∧
          ground.prepare started.protected.reference.input pending.declarations.deref
            pending.symbol_count owned = .ok started.automaton ∧
          Runtime.Sorts.SortWellFormedNative.CertificateAt nm pending.encoded.declarations.deref certificate limits ∧
          Runtime.Sorts.SortWellFormedNative.InhabitedRows certificate.cardinalities.val) := by
  obtain ⟨sourceRun, encoded, symbols⟩ := pending_source pendingRun
  obtain ⟨released, accepted⟩ := finish_sorts finished
  have sourceAt := (start_source bytesAt sourceRun).1
  have owned := start_sorts bytesAt sourceRun
  rcases accepted with ⟨empty, created⟩ |
    ⟨nonempty, candidate, column, certificate, limits, proposed, found, opened, checked, prepared⟩
  · obtain ⟨nm, distinct, names⟩ := sourceAt.name_decoding
    have sortsAt := SortEncode.encode_source_sorts names owned encoded
    refine ⟨nm, distinct, names, sortsAt, ?_, symbols,
      .inl ⟨empty, by simpa only [released] using created⟩⟩
    unfold Runtime.Sorts.SortDecision.SortsAt at sortsAt
    rw [Runtime.Term.deref_list, empty] at sortsAt
    rw [← sortsAt]
    exact RwLog.Sorts.wellFormed_nil
  · obtain ⟨nm, distinct, names, sortsAt, admissible, exactCertificate⟩ :=
      SortEncode.prepared_startup_sorts sourceAt owned encoded checked
    obtain ⟨exactTable, inhabited⟩ := exactCertificate nonempty
    exact ⟨nm, distinct, names, sortsAt, admissible, symbols,
      .inr ⟨candidate, column, certificate, limits, proposed, found, opened,
        by simpa only [released] using prepared, exactTable, inhabited⟩⟩

/-- Successful native structural checking, source preparation, and release
establish well-formedness and identify the exact source of the live query. -/
theorem startup_checked_well_formed {Reader : Type}
    {view : source.NameBytes Reader} {reader : Reader}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {structureAt : gate.CheckedStructure} {input : machine.Input} {claims : gate.SourceClaims}
    {work left : Usize} {pending : gate.PendingStartup}
    {witness : Option (sort_wellformed.OwnedCertificate × sort_wellformed.Limits)} {started : gate.AdmittedSource}
    (structureRun : gate.check_structure index program query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok started)) :
    (DirectReference.sourceProgram program).WellFormed (SourceCertificate.sourceRel query) ∧
      gate.Query.checked_source view reader program query input claims =
        .ok (some (started.protected, pending.declarations)) := by
  obtain ⟨programAt, queryAt, acceptedStructure⟩ := checked_structure_source structureRun
  obtain ⟨sourceRun, _, _⟩ := pending_source pendingRun
  obtain ⟨released, _⟩ := finish_sorts finished
  obtain ⟨_, _, _, _, admissible, _, _⟩ := startup_checked_sorts bytesAt pendingRun finished
  rw [programAt, queryAt, ← released] at sourceRun
  exact ⟨startup_well_formed bytesAt acceptedStructure sourceRun (programAt ▸ admissible), sourceRun⟩

end RwLogVerified.Gate
