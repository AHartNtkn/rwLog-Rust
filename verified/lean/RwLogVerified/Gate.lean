import RwLogVerified.DirectReference.Worklist
import RwLogVerified.Portfolio
import RwLogVerified.SourceCertificate

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)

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

/-- The Rust constructor checks exactly the integer tape retained by a
successful gate, whose protected state is initialized with an empty prefix. -/
theorem start_source {program : rwlog_graph.source.SourceProgram} {query : rwlog_graph.source.Expr}
    {input : machine.Input} {claims : gate.SourceClaims} {started : gate.Query}
    (run : gate.Query.start program query input claims = .ok (some started)) :
    SourceCertificate.SourceAt program query (inputTape input claims) ∧
      machine.Reference.new input = .ok started.reference ∧
      started.reference.input = input ∧ started.status = .Pending ∧ started.published.val = [] := by
  unfold gate.Query.start at run
  dsimp only at run
  obtain ⟨valid, checked, rest⟩ := returnedBind run
  cases valid with
  | false => simp at rest
  | true =>
    simp only [ite_true] at rest
    obtain ⟨reference, initialized, finish⟩ := returnedBind rest
    simp [portfolio.Reservation.graph_first] at finish
    subst started
    have actual := DirectReference.new_spec input
    rw [initialized, WP.spec_ok] at actual
    exact ⟨SourceCertificate.check_source_sound checked, initialized, actual.1, rfl, rfl⟩

end RwLogVerified.Gate
