import RwLogVerified.NativeForwardEngine
import RwLogVerified.NativeForwardReader

open Aeneas Aeneas.Std Result alloc.vec rwlog_engine rwlog_engine.rwlog_agenda

namespace RwLogVerified.NativeForward

noncomputable section

open NativeForwardReader (Reader newReader register_active_at)
open NativeDirectory (Tables Directory Queue Debt Subscription)

private abbrev copyDemand := rwlog_graph.activation.Demand.Insts.CoreMarkerCopy
private abbrev entries := engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand
private abbrev directory := nativeStorage.rwlog_agendaregistryDemandMapSelf_DirectoryDemandInst
private abbrev agenda :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst
private abbrev activationWork := rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaRegistryActivateWork
  rwlog_native_answers.AnswerJob
  (rwlog_engine.rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
  (rwlog_engine.rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_engine.rwlog_term.view.JoinHead
private abbrev deliveryWork := rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork
  rwlog_native_answers.AnswerJob
  (rwlog_engine.rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
  (rwlog_engine.rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_engine.rwlog_term.view.JoinHead

private theorem prefix_read {A : Type} {before after : List A} (kept : before <+: after)
    {i : Nat} {row : A} (read : before[i]? = some row) : after[i]? = some row := by
  obtain ⟨remaining, rfl⟩ := kept
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1, read]

/-- Earlier reader offsets continue to identify their actual payloads after a
subscription. An activation may add new producers or add one reader at the end. -/
def KeepsReaders (before after : Tables) : Prop :=
  ∀ (source : Nat) (table : engine.Table), before.val[source]? = some table →
    ∃ later : engine.Table, after.val[source]? = some later ∧ table.readers.val <+: later.readers.val

theorem KeepsReaders.refl (tables : Tables) : KeepsReaders tables tables :=
  fun _ table read => ⟨table, read, List.prefix_rfl⟩

theorem KeepsReaders.trans {before middle after : Tables} (first : KeepsReaders before middle)
    (second : KeepsReaders middle after) : KeepsReaders before after := by
  intro source table read
  obtain ⟨current, seen, kept⟩ := first source table read
  obtain ⟨final, seen, retained⟩ := second source current seen
  exact ⟨final, seen, kept.trans retained⟩

private theorem keeps_appended {old new : Tables} (kept : old.val <+: new.val) : KeepsReaders old new :=
  fun _ table read => ⟨table, prefix_read kept read, List.prefix_rfl⟩

theorem keeps_set {old : Tables} {source : Usize} {table replaced : engine.Table}
    (read : old.val[source.val]? = some table) (kept : table.readers.val <+: replaced.readers.val) :
    KeepsReaders old (old.set source replaced) := by
  intro index prior found
  by_cases same : index = source.val
  · subst index
    have eq := Option.some.inj (found.symm.trans read)
    subst prior
    refine ⟨replaced, ?_, kept⟩
    rw [Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
  · exact ⟨prior, by rw [Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same), found], List.prefix_rfl⟩

/-- A returned reader offset selects the actual route at its producer table. -/
def ReaderAt (tables : Tables) (registration : Registration) (route : Consumer) : Prop :=
  registration.consumer = route ∧
    ∃ table, tables.val[registration.source.val]? = some table ∧
      table.readers.val[registration.reader.val]? = some (newReader route registration.retained)

theorem ReaderAt.kept {before after : Tables} {registration : Registration} {route : Consumer}
    (found : ReaderAt before registration route) (keeps : KeepsReaders before after) :
    ReaderAt after registration route := by
  obtain ⟨consumer, table, stored, reader⟩ := found
  obtain ⟨later, stored, retained⟩ := keeps registration.source.val table stored
  exact ⟨consumer, later, stored, prefix_read retained reader⟩

/-- Direct reader preservation and exact initialized payload for the actual
registry, including the producer allocation that can precede a failed attach. -/
theorem registry_readers (key : NativeDemand) (route : Consumer) (tables : Tables) (ids : Directory)
    (debt : Debt) (pending : Queue) (ticket : U64) {out : Subscription}
    (ran : rwlog_engine.rwlog_agenda.registry.subscribe copyDemand entries
      engine.Table.Insts.Rwlog_agendaRegistryTableReaders directory activationWork deliveryWork agenda
      key route tables ids debt pending ticket = .ok out) :
    KeepsReaders tables out.2.1 ∧ ∀ registration, out.1 = .Ok registration → ReaderAt out.2.1 registration route := by
  unfold rwlog_engine.rwlog_agenda.registry.subscribe at ran
  obtain ⟨⟨slot, opened, openedIds, owed, queued, cursor⟩, demanded, step⟩ := returnedBind ran
  have allocated := NativeDirectory.demand_active_spec key tables ids debt.activations pending ticket
  rw [demanded, WP.spec_ok] at allocated
  have kept := keeps_appended allocated.keeps_tables
  cases slot with
  | none =>
    cases Result.ok_injective step
    exact ⟨kept, by simp⟩
  | some source =>
    change (if source ≥ opened.len then _ else _) = _ at step
    by_cases bad : source ≥ opened.len
    · rw [ite_eq_left bad] at step
      cases Result.ok_injective step
      exact ⟨kept, by simp⟩
    · rw [ite_eq_right bad] at step
      obtain ⟨⟨current, back⟩, reading, rest⟩ := returnedBind step
      obtain ⟨read, rfl⟩ := read_write reading
      simp only [engine.Table.Insts.Rwlog_agendaRegistryTableReaders.retained,
        engine.Table.Insts.Rwlog_agendaRegistryTableReaders.readers_mut, Std.bind_ok] at rest
      obtain ⟨⟨status, after, remaining, agendaNow, tail⟩, registered, final⟩ := returnedBind rest
      have record := register_active_at current.readers current.rows.len source route debt.deliveries queued cursor registered
      have stillPresent := kept.trans (keeps_set (replaced := { current with readers := after }) read record.1)
      cases status with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at final
        cases final
        exact ⟨stillPresent, by simp⟩
      | Ok report =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at final
        cases final
        refine ⟨stillPresent, ?_⟩
        intro registration observed
        cases observed
        obtain ⟨last, rows⟩ := record.2 report rfl
        refine ⟨rfl, { current with readers := after }, ?_, ?_⟩
        · rw [Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
        · change after.val[report.reader.val]? = some (newReader route current.rows.len)
          rw [rows, last]
          simp

/-- Derive the exact, indexed reader installation from the executable Engine
subscription. Old reader entries survive successful registration and refusal. -/
theorem engine_subscribe_readers (state : NativeEngine) (instruction : Usize)
    (key : NativeDirectory.GroundKey) (route : Consumer)
    {out : core.result.Result Registration engine.EngineError} {after : NativeEngine}
    (ran : engine.Engine.subscribe nativeStorage state instruction key route = .ok (out, after)) :
    KeepsReaders state.tables after.tables ∧
      ∀ registration, out = .Ok registration → ReaderAt after.tables registration route := by
  unfold engine.Engine.subscribe at ran
  obtain ⟨checked, _, continuation⟩ := returnedBind ran
  cases checked with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at continuation
    obtain ⟨rfl, rfl⟩ := continuation
    exact ⟨KeepsReaders.refl _, by simp⟩
  | Ok accepted =>
    cases accepted
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at continuation
    obtain ⟨⟨status, tables, ids, debt, queued, ticket⟩, issued, forward⟩ := returnedBind continuation
    have physically := registry_readers ⟨instruction, key⟩ route state.tables state.table_ids
      state.outstanding state.pending state.next_ticket issued
    obtain ⟨finished, outcome, packed⟩ := returnedBind forward
    cases Result.ok_injective packed
    refine ⟨physically.1, ?_⟩
    intro registration registered
    rw [registered] at outcome
    have actual : status = .Ok registration := by
      cases status with
      | Ok actual =>
        have same : (Result.ok (.Ok actual) : Result (core.result.Result Registration engine.EngineError)) =
            .ok (.Ok registration) := outcome
        exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective same))
      | Err failure =>
        unfold core.result.Result.map_err at outcome
        obtain ⟨_, _, impossible⟩ := returnedBind outcome
        cases Result.ok_injective impossible
    exact physically.2 registration actual

/-- Reading the installed ports after activation gives real reader offsets,
including two left-to-right registrations that share the same producer. -/
theorem ForwardInstalled.readers {target before after first second effect}
    (installed : ForwardInstalled target before after first second effect) :
    ∃ registration suffix, effect = .Activated target (Array.make 2#usize [some registration, suffix]) ∧
      ReaderAt after.tables registration (consumer target first.route) ∧
      match second, suffix with
      | none, none => True
      | some edge, some registered => ReaderAt after.tables registered (consumer target edge.route)
      | _, _ => False := by
  obtain ⟨⟨frontier, registration, suffix, owner, remaining, calls, read, _, emitted, exact⟩⟩ := installed
  have frame : KeepsReaders frontier.tables after.tables := by
    rw [exact]
    exact keeps_set read List.prefix_rfl
  cases calls with
  | single firstCall =>
    have actual := engine_subscribe_readers _ _ _ _ firstCall.operation
    exact ⟨_, none, emitted, (actual.2 _ rfl).kept frame, trivial⟩
  | pair firstCall secondCall =>
    have firstActual := engine_subscribe_readers _ _ _ _ firstCall.operation
    have secondActual := engine_subscribe_readers _ _ _ _ secondCall.operation
    exact ⟨_, some _, emitted, (firstActual.2 _ rfl).kept (secondActual.1.trans frame),
      (secondActual.2 _ rfl).kept frame⟩

end

end RwLogVerified.NativeForward
