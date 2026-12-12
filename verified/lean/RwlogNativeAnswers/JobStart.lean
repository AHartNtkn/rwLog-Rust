import RwlogNativeAnswers.Funs

open Aeneas Aeneas.Std

namespace rwlog_native_answers

/-- The two source handles enter the same stack used by the native scan. -/
theorem AnswerJob.start_equation_fields (left right : Usize)
    (slots : TemplateSlots) (draft : Draft)
    (slotsDefault : TemplateSlots.Insts.CoreDefaultDefault.default = .ok slots)
    (draftDefault : Draft.Insts.CoreDefaultDefault.default = .ok draft) :
    AnswerJob.start_equation left right ⦃ job =>
      ∃ pending : alloc.vec.Vec Usize, pending.val = [right, left] ∧
        job.phase = .Template {
          primitive := .Equation left right, stage := .Scan, pending, slots, draft } ⦄ := by
  unfold AnswerJob.start_equation
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) right (by simp; scalar_tac) as
    ⟨one, oneValues⟩
  step with alloc.vec.Vec.push_spec one left (by simp [oneValues]; scalar_tac) as
    ⟨pending, pendingValues⟩
  simp [Template.new, slotsDefault, draftDefault, WP.spec_ok]
  simpa [oneValues] using pendingValues

/-- Domain intake uses the original term and no other scan frontier. -/
theorem AnswerJob.start_domain_fields (term : Usize)
    (slots : TemplateSlots) (draft : Draft)
    (slotsDefault : TemplateSlots.Insts.CoreDefaultDefault.default = .ok slots)
    (draftDefault : Draft.Insts.CoreDefaultDefault.default = .ok draft) :
    AnswerJob.start_domain term ⦃ job =>
      ∃ pending : alloc.vec.Vec Usize, pending.val = [term] ∧
        job.phase = .Template {
          primitive := .Domain term, stage := .Scan, pending, slots, draft } ⦄ := by
  unfold AnswerJob.start_domain
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) term (by simp; scalar_tac) as
    ⟨pending, pendingValues⟩
  simp [Template.new, slotsDefault, draftDefault, WP.spec_ok]
  simpa using pendingValues

theorem AnswerJob.start_join_fields (left right : alloc.sync.Arc Answer)
    (row : Answer) (draft : Draft)
    (operand : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global left = .ok row)
    (draftDefault : Draft.Insts.CoreDefaultDefault.default = .ok draft) :
    AnswerJob.start_join left right = .ok ⟨.Select {
      row := left, operation := .Join right 0#usize 0#usize,
      column := 0#usize, constraint := 0#usize, draft := { draft with width := row.width } }⟩ := by
  simp [AnswerJob.start_join, Select.new, operand, draftDefault]

theorem AnswerJob.start_hide_fields (input : alloc.sync.Arc Answer) (count : Usize)
    (row : Answer) (draft : Draft)
    (operand : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global input = .ok row)
    (draftDefault : Draft.Insts.CoreDefaultDefault.default = .ok draft) :
    AnswerJob.start_hide_prefix input count = .ok ⟨.Select {
      row := input, operation := .Map (.Hide count), column := 0#usize, constraint := 0#usize,
      draft := { draft with width := row.width } }⟩ := by
  simp [AnswerJob.start_hide_prefix, Select.new, operand, draftDefault]

theorem AnswerJob.start_transport_fields (input : alloc.sync.Arc Answer) (left right : Usize)
    (row : Answer) (draft : Draft)
    (operand : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global input = .ok row)
    (draftDefault : Draft.Insts.CoreDefaultDefault.default = .ok draft) :
    AnswerJob.start_transport input left right = .ok ⟨.Select {
      row := input, operation := .Map (.Transport left right), column := 0#usize, constraint := 0#usize,
      draft := { draft with width := row.width } }⟩ := by
  simp [AnswerJob.start_transport, Select.new, operand, draftDefault]


end rwlog_native_answers
