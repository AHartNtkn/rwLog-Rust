import RwLogVerified.LiveCompeting
import RwLogVerified.SearchForkWork
import RwLogVerified.ProducerStreamsInit

/-! Backpressure and ownership of whole native publication packets. -/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core rwlog_core.search RwLog

namespace RwLogVerified.OutputDrain

open RwLogVerified.LiveCompeting
open RwLogVerified.SearchForkWork (arenaRecords StoreCopyTrace store_copy_trace)
open competing_search (Side Lane CompetingSearch Turn Tick)
open output_drain (Buffer Publication Service Stop Kind)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def eventKind : SearchStep → Kind
  | .Emitted .. => .Emission
  | .Complete .. => .Complete
  | .DepthLimit .. => .DepthLimit

def packetOf (packet : Side × SearchStep) : Publication :=
  ⟨packet.1, packet.2.depth, eventKind packet.2, packet.2.answers, packet.2.unfolding.arena⟩

def packetAfter (turn : Turn) : Option Publication := turn.publication.map packetOf

def stopAfter : Turn → Option Stop
  | .Complete .. => some .Complete
  | .Exhausted _ => some .Exhausted
  | .SlotLimit _ => some .SlotLimit
  | _ => none

def serviceAfter (tick : Tick) : Service :=
  match stopAfter tick.turn with
  | none => .Advanced tick.selection_checks
  | some stop => .Stopped stop tick.selection_checks

def queuedBy (tick : Tick) : List Publication := (packetAfter tick.turn).toList

def projections (ticks : List Tick) : List Publication := (reports ticks).map packetOf

private theorem projections_cons (tick : Tick) (rest : List Tick) :
    projections (tick :: rest) = queuedBy tick ++ projections rest := by
  cases h : tick.turn.publication <;> simp [projections, reports, queuedBy, packetAfter, h]

private theorem arena_copy_eq (session : eval.Unfolding) :
    session.copy_answer_arena = ok session.arena := by
  unfold eval.Unfolding.copy_answer_arena
  have h := store_fork_spec session.arena
  cases hn : store.Store.fork session.arena using Result.cases with
  | ret out =>
    have he : out = session.arena := (WP.spec_ok out).mp (hn ▸ h)
    rw [he]
  | vis error cont => exact (WP.spec_vis error cont |>.mp (hn ▸ h)).elim
  | div => exact (WP.spec_div.mp (hn ▸ h)).elim

private theorem lane_copy_eq (cursor : CompetingSearch) (side : Side) :
    cursor.copy_answer_arena side = ok ((lane cursor side).map fun active => active.search.unfolding.arena) := by
  cases side
  · cases h : cursor.required <;>
      simp [competing_search.CompetingSearch.copy_answer_arena, lane, h, search.Search.copy_answer_arena, arena_copy_eq]
  · cases h : cursor.alternative <;>
      simp [competing_search.CompetingSearch.copy_answer_arena, lane, h, search.Search.copy_answer_arena, arena_copy_eq]

theorem split_turn_eq (turn : Turn) :
    output_drain.split_turn turn = ok ⟨turn.cursor, packetAfter turn, stopAfter turn⟩ := by
  cases turn with
  | Emitted side depth answers next =>
    rw [output_drain.split_turn, lane_copy_eq, bind_ok]
    cases h : lane next side <;>
      simp [packetAfter, Turn.publication, Turn.cursor, stopAfter, packetOf, eventKind,
        SearchStep.depth, SearchStep.answers, SearchStep.unfolding, h]
  | Complete | DepthLimit =>
    simp [output_drain.split_turn, eval.Unfolding.into_arena, packetAfter, Turn.publication, Turn.cursor,
      stopAfter, packetOf, eventKind, SearchStep.depth, SearchStep.answers, SearchStep.unfolding]
  | Idle | Exhausted | SlotLimit => rfl

/-- Open publications copy precisely their original producer arena. Terminal
reports move an owned arena and therefore carry no source-row copy charge. -/
def publicationCopyWork (turn : Turn) : Nat :=
  match turn with
  | .Emitted side _ _ next =>
    ((lane next side).map fun active => arenaRecords active.search.unfolding.arena).getD 0
  | _ => 0

theorem open_publication_copy (side : Side) (depth : Usize) (answers : eval.Answers)
    (next : CompetingSearch) {active : Lane} (h : lane next side = some active) :
    StoreCopyTrace active.search.unfolding.arena ∧
      publicationCopyWork (.Emitted side depth answers next) = arenaRecords active.search.unfolding.arena :=
  ⟨store_copy_trace _, by simp [publicationCopyWork, h]⟩

def Bounded (state : Buffer) : Prop :=
  0 < state.capacity.val ∧ state.pending.val.length ≤ state.capacity.val

def Paid (state : Buffer) : Prop :=
  state.stop = none ∧ state.pending.val.length < state.capacity.val

/-- Every successful call either preserves the whole state or consumes one
raw native tick. In the latter case it appends exactly the raw publication. -/
inductive ServiceAt (state : Buffer) (advice : Side) : Service → Buffer → Prop where
  | terminal (stop : Stop) (h : state.stop = some stop) : ServiceAt state advice (.Stopped stop 0#usize) state
  | full (h : state.stop = none) (hcount : state.pending.val.length = state.capacity.val) :
      ServiceAt state advice .Backpressure state
  | served (tick : Tick) (after : Buffer) (hpaid : Paid state)
      (native : state.cursor.tick advice = ok tick)
      (hcursor : after.cursor = tick.turn.cursor) (hstop : after.stop = stopAfter tick.turn)
      (hcap : after.capacity = state.capacity)
      (hqueued : after.pending.val = state.pending.val ++ queuedBy tick) :
      ServiceAt state advice (serviceAfter tick) after

private theorem resultOfSpec {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis error cont => exact (WP.spec_vis error cont |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

def NextRoom (nil : Sym) (branch : Side → Program) (q : Rel) (state : Buffer) (advice : Side) : Prop :=
  Paid state → CanAdvance nil (branch (choose advice state.cursor.slot.val))
    q (lane state.cursor (choose advice state.cursor.slot.val))

private theorem copy_stop_eq (stop : Stop) : output_drain.copy_stop stop = ok stop := by
  cases stop <;> rfl

theorem new_spec (cursor : CompetingSearch) (capacity : Usize) :
    output_drain.Buffer.new cursor capacity ⦃ out =>
      match out with
      | .CapacityLimit original => original = cursor ∧
          (capacity.val = 0 ∨ ProducerStreams.maxSlots < capacity.val)
      | .Ready state => state.cursor = cursor ∧ state.pending.val = [] ∧ state.capacity = capacity ∧
          state.stop = none ∧ Bounded state ∧ capacity.val ≤ ProducerStreams.maxSlots ⦄ := by
  unfold output_drain.Buffer.new
  by_cases hz : capacity = 0#usize
  · rw [ite_eq_left hz, WP.spec_ok]
    exact ⟨rfl, Or.inl (by scalar_tac)⟩
  · rw [ite_eq_right hz]
    unfold output_drain.MAX_BUFFERED
    step with ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
    by_cases hexcess : limit < capacity
    · rw [ite_eq_left hexcess, WP.spec_ok]
      exact ⟨rfl, Or.inr (by scalar_tac)⟩
    · rw [ite_eq_right hexcess, WP.spec_ok]
      exact ⟨rfl, rfl, rfl, rfl, ⟨by scalar_tac, by simp [Vec.new]⟩, by scalar_tac⟩

private theorem enqueue_spec (pending : Vec Publication) (packet : Option Publication)
    (hr : pending.val.length < Usize.max) :
    (match packet with | none => ok pending | some item => Vec.push pending item) ⦃ after =>
      after.val = pending.val ++ packet.toList ⦄ := by
  cases packet with
  | none => simp [WP.spec_ok]
  | some packet => exact Vec.push_spec pending packet hr

theorem service_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} (state : Buffer) (advice : Side)
    (hb : Bounded state) (hs : CursorAtBy nm names branch q state.cursor)
    (hr : NextRoom (nm none) branch q state advice) :
    state.service advice ⦃ outcome after => Bounded after ∧ ServiceAt state advice outcome after ⦄ := by
  unfold output_drain.Buffer.service
  cases hstop : state.stop with
  | some stop =>
    dsimp only
    rw [copy_stop_eq, bind_ok, WP.spec_ok]
    exact ⟨hb, .terminal stop hstop⟩
  | none =>
    by_cases hfull : state.pending.len = state.capacity
    · rw [ite_eq_left hfull, WP.spec_ok]
      exact ⟨hb, .full hstop (congrArg (fun n : Usize => n.val) hfull)⟩
    · rw [ite_eq_right hfull]
      have hlen : state.pending.val.length < state.capacity.val := by
        have hbounds := hb.2
        scalar_tac
      have hp : Paid state := ⟨hstop, hlen⟩
      obtain ⟨tick, hnative, _⟩ := resultOfSpec (tick_spec_by hnm hnames state.cursor advice hs (hr hp))
      rw [hnative, bind_ok, split_turn_eq, bind_ok]
      have hu : state.pending.val.length < Usize.max := by scalar_tac
      apply WP.spec_bind (enqueue_spec state.pending (packetAfter tick.turn) hu)
      intro pending hqueued
      have hbound : pending.val.length ≤ state.capacity.val := by
        cases he : packetAfter tick.turn <;> simp [hqueued, he] <;> omega
      cases hstatus : stopAfter tick.turn with
      | none =>
        dsimp only
        rw [WP.spec_ok]
        refine ⟨⟨hb.1, hbound⟩, ?_⟩
        simpa only [serviceAfter, hstatus] using
          (ServiceAt.served tick {state with cursor := tick.turn.cursor, pending, stop := none}
            hp hnative rfl hstatus.symm rfl hqueued)
      | some stop =>
        dsimp only
        rw [copy_stop_eq, bind_ok, WP.spec_ok]
        refine ⟨⟨hb.1, hbound⟩, ?_⟩
        simpa only [serviceAfter, hstatus] using
          (ServiceAt.served tick {state with cursor := tick.turn.cursor, pending, stop := some stop}
            hp hnative rfl hstatus.symm rfl hqueued)

theorem service_full_eq (state : Buffer) (advice : Side)
    (hopen : state.stop = none) (hcount : state.pending.val.length = state.capacity.val) :
    state.service advice = ok (.Backpressure, state) := by
  have he : state.pending.len = state.capacity := by scalar_tac
  simp only [output_drain.Buffer.service, hopen, he, ite_true]

theorem service_stopped_eq (state : Buffer) (advice : Side) (stop : Stop) (hstop : state.stop = some stop) :
    state.service advice = ok (.Stopped stop 0#usize, state) := by
  simp only [output_drain.Buffer.service, hstop, copy_stop_eq, bind_ok]

/-- Draining delivers the previously queued vector in its existing order.
The same canonical cursor, capacity, and terminal status are retained. -/
theorem drain_spec (state : Buffer) (hb : Bounded state) :
    state.drain ⦃ packets after => packets = state.pending ∧ after.pending.val = [] ∧
      after.cursor = state.cursor ∧ after.stop = state.stop ∧ after.capacity = state.capacity ∧ Bounded after ⦄ := by
  cases state with
  | mk cursor pending capacity stop =>
    simp only [output_drain.Buffer.drain, WP.spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hb.1, Nat.zero_le _⟩

theorem drain_reopens (state : Buffer) (hb : Bounded state) (hs : state.stop = none) :
    state.drain ⦃ _packets after => Paid after ⦄ := by
  refine WP.spec_mono (drain_spec state hb) ?_
  rintro ⟨packets, after⟩ ⟨_, hp, _, hstop, _, hb'⟩
  exact ⟨hstop.trans hs, by rw [hp]; exact hb'.1⟩

private theorem stop_complete_iff (tick : Tick) :
    stopAfter tick.turn = some .Complete ↔ ∃ p ∈ queuedBy tick, p.kind = .Complete := by
  cases tick with
  | mk count turn =>
    cases turn <;>
      simp [stopAfter, queuedBy, packetAfter, Turn.publication, packetOf, eventKind]

/-- The caller's native service/drain history. The caller may change advice
between slots. A repeated pause or drain does not consume the slot's advice. -/
inductive Interaction (nil : Sym) (branch : Side → Program) (q : Rel) (advice : Nat → Side) :
    Buffer → List Publication → Buffer → Prop where
  | nil (state : Buffer) : Interaction nil branch q advice state [] state
  | service (state next : Buffer) (status : Service) {delivered after}
      (room : NextRoom nil branch q state (advice state.cursor.slot.val))
      (native : state.service (advice state.cursor.slot.val) = ok (status, next))
      (rest : Interaction nil branch q advice next delivered after) :
      Interaction nil branch q advice state delivered after
  | drain (state next : Buffer) (batch : Vec Publication) {delivered after}
      (native : state.drain = ok (batch, next))
      (rest : Interaction nil branch q advice next delivered after) :
      Interaction nil branch q advice state (batch.val ++ delivered) after

structure TraceAt (nil : Sym) (branch : Side → Program) (q : Rel) (advice : Nat → Side)
    (before after : Buffer) (delivered : List Publication) (ticks : List Tick) : Prop where
  execution : ExecutionBy nil branch q advice before.cursor ticks after.cursor
  fifo : before.pending.val ++ projections ticks = delivered ++ after.pending.val
  bounded : Bounded after
  capacity : after.capacity = before.capacity
  complete : after.stop = some .Complete ↔ before.stop = some .Complete ∨
    ∃ packet ∈ projections ticks, packet.kind = .Complete

/-- Every service/drain execution projects to the exact same native
scheduler trace. Delivered packets followed by pending ones are its FIFO
observations, including the terminal packet. -/
theorem interaction_trace (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : Buffer} {delivered : List Publication}
    (run : Interaction (nm none) branch q advice before delivered after)
    (hb : Bounded before) (hs : CursorAtBy nm names branch q before.cursor) :
    ∃ ticks, TraceAt (nm none) branch q advice before after delivered ticks := by
  induction run with
  | nil state =>
    refine ⟨[], .nil _, by simp [projections, reports], hb, rfl, ?_⟩
    simp [projections, reports]
  | @service state next status delivered after hroom hn rest ih =>
    have hwp := service_spec hnm hnames state (advice state.cursor.slot.val) hb hs hroom
    obtain ⟨hb', he⟩ := (WP.spec_ok (status, next)).mp (hn ▸ hwp)
    cases he with
    | terminal | full => exact ih hb' hs
    | served tick next hpaid hnative hcursor hstop hcap hqueued =>
      have ht := (WP.spec_ok tick).mp
        (hnative ▸ tick_spec_by hnm hnames state.cursor (advice state.cursor.slot.val) hs (hroom hpaid))
      obtain ⟨tail, htail⟩ := ih hb' (hcursor.symm ▸ TickAt.cursor_at ht hs)
      have he : ExecutionBy (nm none) branch q advice tick.turn.cursor tail after.cursor :=
        hcursor ▸ htail.execution
      refine ⟨tick :: tail, .step state.cursor tick (hroom hpaid) hnative he, ?_, htail.bounded,
        htail.capacity.trans hcap, ?_⟩
      · rw [projections_cons, ← List.append_assoc, ← hqueued, htail.fifo]
      · rw [htail.complete, hstop, stop_complete_iff, hpaid.1, projections_cons]
        simp [List.mem_append, or_and_right, exists_or]
  | @drain state next batch delivered after hn rest ih =>
    obtain ⟨hbatch, hpending, hcursor, hstop, hcap, hb'⟩ :=
      (WP.spec_ok (batch, next)).mp (hn ▸ drain_spec state hb)
    obtain ⟨ticks, htail⟩ := ih hb' (hcursor.symm ▸ hs)
    refine ⟨ticks, hcursor ▸ htail.execution, ?_, htail.bounded, htail.capacity.trans hcap, ?_⟩
    · have hfifo := htail.fifo
      rw [hpending, List.nil_append] at hfifo
      rw [hbatch, List.append_assoc, hfifo]
    · simpa only [hstop] using htail.complete

def pairs (nm : Option Nat → Sym) (P : Program) (packet : Publication) : PRel :=
  rustAnswerPairs nm packet.arena P.sorts.interp packet.answers

@[simp] theorem packetOf_pairs (nm : Option Nat → Sym) (P : Program) (side : Side) (event : SearchStep) :
    pairs nm P (packetOf (side, event)) = event.pairs nm P := by
  cases event <;> rfl

@[simp] theorem packetOf_complete (side : Side) (event : SearchStep) :
    (packetOf (side, event)).kind = .Complete ↔ event.isComplete := by
  cases event <;> simp [packetOf, eventKind, SearchStep.isComplete]

/-- A fresh buffer publishes exactly the audited native packets in order.
Every successful final report remains either delivered or awaiting delivery. -/
theorem audit_buffered (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : Buffer} {delivered : List Publication}
    (hsorts : ∀ side, (branch side).sorts = P.sorts) (hpairs : ∀ side, (branch side).pairs q = P.pairs q)
    (run : Interaction (nm none) branch q advice before delivered after)
    (hb : Bounded before) (hs : CursorAtBy nm names branch q before.cursor)
    (hempty : before.pending.val = []) (hopen : before.stop = none) :
    ∃ ticks, AuditBy nm names P branch q advice before.cursor ticks after.cursor ∧
      Bounded after ∧ delivered ++ after.pending.val = projections ticks ∧
      (∀ packet ∈ delivered ++ after.pending.val,
        pairs nm P packet ⊆ P.pairs q ∧ (packet.kind = .Complete → pairs nm P packet = P.pairs q)) ∧
      (after.stop = some .Complete ↔
        ∃ packet ∈ delivered ++ after.pending.val, packet.kind = .Complete) := by
  obtain ⟨ticks, ht⟩ := interaction_trace hnm hnames run hb hs
  have h := audit_by hnm hnames hsorts hpairs ht.execution hs
  have hprojection : delivered ++ after.pending.val = projections ticks := by
    simpa only [hempty, List.nil_append] using ht.fifo.symm
  refine ⟨ticks, h, ht.bounded, hprojection, ?_, ?_⟩
  · intro packet hm
    rw [hprojection] at hm
    obtain ⟨⟨side, event⟩, he, rfl⟩ := List.mem_map.mp hm
    simpa only [packetOf_pairs, packetOf_complete, SoundReport] using h.sound (side, event) he
  · rw [hprojection]
    simpa only [hopen, reduceCtorEq, false_or] using ht.complete

def requiredPackets (packets : List Publication) : List Publication :=
  packets.filter fun packet => packet.side.key = Side.Required.key

private theorem required_packets_eq (ticks : List Tick) :
    requiredPackets (projections ticks) = (eventsFor .Required ticks).map (fun event => packetOf (.Required, event)) := by
  unfold projections eventsFor
  induction reports ticks with
  | nil => rfl
  | cons packet rest ih =>
    rcases packet with ⟨side, event⟩
    cases side <;> simpa [requiredPackets, packetOf, Side.key] using ih

/-- The delivered and pending required packets are the exact ordered
standalone native publications of the original source lane. -/
theorem required_trace {P : Program} {branch : Side → Program} {q : Rel} {advice : Nat → Side}
    {before after : Buffer} {delivered : List Publication} {ticks : List Tick}
    (audit : AuditBy nm names P branch q advice before.cursor ticks after.cursor)
    (fifo : delivered ++ after.pending.val = projections ticks) (arena : store.Store) :
    (do
      let events ← runLane (nm none) P q arena (eventsFor .Required ticks).length (lane before.cursor .Required)
      ok (events.map fun event => packetOf (.Required, event))) =
      ok (requiredPackets (delivered ++ after.pending.val)) := by
  rw [Audit.standalone_reports audit .Required arena, Aeneas.Std.bind_ok, fifo, required_packets_eq]

end RwLogVerified.OutputDrain
