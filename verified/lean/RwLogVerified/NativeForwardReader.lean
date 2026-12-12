import RwLogVerified.NativeDirectory

open Aeneas Aeneas.Std Result alloc.vec rwlog_engine rwlog_engine.rwlog_agenda

namespace RwLogVerified.NativeForwardReader

noncomputable section

abbrev Reader := delivery.Reader delivery.Consumer
abbrev Queue := NativeDirectory.Queue
abbrev Stored := Vec Reader
abbrev Registration := registry.Registration
abbrev Consumer := delivery.Consumer

private abbrev agenda :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst
private abbrev work := rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork rwlog_native_answers.AnswerJob
  (rwlog_engine.rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
  (rwlog_engine.rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_engine.rwlog_term.view.JoinHead

def newReader (route : Consumer) (retained : Usize) : Reader :=
  ⟨route, 0#usize, decide (0#usize < retained)⟩

/-- A successful reader allocation is the ordered append used by consumption.
Refusal may still retain completed appends but never overwrites an older reader. -/
theorem register_at (readers : Stored) (retained : Usize) (route : Consumer) (debt : Usize)
    {status : core.result.Result delivery.Registered delivery.DeliveryError} {after : Stored}
    (ran : delivery.register readers retained route debt = .ok (status, after)) :
    readers.val <+: after.val ∧
      ∀ record, status = .Ok record → record.reader = readers.len ∧
        after.val = readers.val ++ [newReader route retained] := by
  unfold delivery.register at ran
  simp only [Std.lift] at ran
  cases charged : debt.checked_add retained with
  | none =>
    rw [charged, Std.bind_ok] at ran
    cases Result.ok_injective ran
    exact ⟨List.prefix_rfl, by simp⟩
  | some owed =>
    rw [charged, Std.bind_ok] at ran
    by_cases full : readers.len = core.num.Usize.MAX
    · simp only [full, ite_true] at ran
      cases Result.ok_injective ran
      exact ⟨List.prefix_rfl, by simp⟩
    · simp only [ite_eq_right full] at ran
      obtain ⟨updated, added, done⟩ := returnedBind ran
      have exactRows : updated.val = readers.val ++ [newReader route retained] := by
        have space : readers.val.length < Usize.max := by
          have width := readers.property
          have capacity : readers.len.val ≠ Usize.max := by
            intro equal
            apply full
            scalar_tac
          scalar_tac
        have pushed := Vec.push_spec readers (newReader route retained) space
        change Vec.push readers (newReader route retained) = .ok updated at added
        rw [added, WP.spec_ok] at pushed
        exact pushed
      cases Result.ok_injective done
      refine ⟨⟨[_], exactRows.symm⟩, ?_⟩
      intro observed isRecord
      cases isRecord
      exact ⟨rfl, exactRows⟩

/-- The actual active reader installer preserves prior records in all results.
On success its returned offset selects the exact route and zero initial cursor. -/
theorem register_active_at (readers : Stored) (retained source : Usize) (route : Consumer)
    (debt : Usize) (before : Queue) (ticket : U64)
    {out : core.result.Result delivery.Registered delivery.DeliveryError × Stored × Usize × Queue × U64}
    (ran : delivery.register_active work agenda readers retained source route debt before ticket = .ok out) :
    readers.val <+: out.2.1.val ∧
      ∀ record, out.1 = .Ok record → record.reader = readers.len ∧
        out.2.1.val = readers.val ++ [newReader route retained] := by
  unfold delivery.register_active at ran
  obtain ⟨blocked, _, run⟩ := returnedBind ran
  cases blocked with
  | true =>
    cases Result.ok_injective run
    exact ⟨List.prefix_rfl, by simp⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨status, stored⟩, actualRegister, done⟩ := returnedBind run
    have observed := register_at readers retained route debt actualRegister
    cases status with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
      cases done
      exact ⟨observed.1, by simp⟩
    | Ok report =>
      change Std.bind (.ok (.Continue report : core.ops.control_flow.ControlFlow _ _)) _ = _ at done
      rw [Std.bind_ok] at done
      change (if report.queued = true then _ else _) = _ at done
      by_cases queued : report.queued = true
      · rw [ite_eq_left queued] at done
        obtain ⟨_, _, scheduled⟩ := returnedBind done
        obtain ⟨⟨allocated, pending⟩, _, final⟩ := returnedBind scheduled
        cases allocated with
        | none =>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at final
          cases final
          exact ⟨observed.1, by simp⟩
        | some allocated =>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at final
          cases final
          exact observed
      · rw [ite_eq_right queued] at done
        cases Result.ok_injective done
        exact observed

end

end RwLogVerified.NativeForwardReader
