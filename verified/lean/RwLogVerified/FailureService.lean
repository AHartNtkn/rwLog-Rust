import RwLogVerified.FailureServiceScan

/-!
# Resumable source answer service with verified omission

A cursor starts at the captured source table's beginning and retains one
fixed grade. Installing a learned conflict runs the actual scoped trail
checker. Resuming produces the ordinary ordered output; retaining the
cursor grants no pruning outside the checked captured query.
-/

open Aeneas Aeneas.Std Result RwLog rwlog_core alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureService

open FailureSession (Pins pins)
open FailureReplay (SnapshotAt)
open FailureCapture (atomName)
open RwLog.Optimized (levelPairs)
open RwLog.Optimized.FailureReplay

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure CursorAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (model : Snapshot 2 U32) (cursor : failure_service.Cursor) : Prop where
  source : SourceFailures.At nm names P q cursor.source
  table : SnapshotAt (FailureCapture.view cursor.source.lemmas.captured) model
  atoms : ∀ row ∈ model.entries, Atomic row
  bridge : SourceBridge model P q (FailureReplaySource.observe (atomName nm))
  position : cursor.position.val ≤ model.entries.length
  exclusion : Permits model.entries cursor.grade.val cursor.exclude
  gradeExact : emittedPairs (atomName nm) (ordinaryAnswers model.entries cursor.grade.val) =
    levelPairs P cursor.grade.val q
  full : 2 ≤ cursor.grade.val → levelPairs P cursor.grade.val q = P.pairs q

theorem new_spec (hnm : Function.Injective nm) (source : source_failures.SourceFailures) (grade : Usize)
    (P : Program) (q : Rel) (hs : SourceFailures.At nm names P q source) :
    failure_service.Cursor.new source grade ⦃ cursor =>
      cursor.source = source ∧ cursor.grade = grade ∧ cursor.position.val = 0 ∧ cursor.exclude = none ∧
        ∃ model, CursorAt nm names P q model cursor ⦄ := by
  obtain ⟨keys, model, hdecode, hinj, hcompile, htable⟩ := SourceFailures.captured_source hnm hs
  unfold failure_service.Cursor.new
  rw [WP.spec_ok]
  exact ⟨rfl, rfl, rfl, rfl, model,
    ⟨hs, htable, compile_atomic 0 hcompile, FailureReplaySource.compile_sourceBridge hdecode hinj P q 0 hcompile,
      Nat.zero_le _, by simp [Permits], compile_answers_exact hdecode hinj P q 0 grade.val hcompile,
      FailureReplaySource.compile_grade_complete P q 0 hcompile grade.val⟩⟩

private theorem explanation_grade {source : source_failures.SourceFailures} {slot grade : Usize}
    {trail : Slice failure_conflict.Event} {fuel : Usize} {report : failure_conflict.Report}
    {explanation : failure_conflict.Explanation}
    (h : FailureConflict.AnalyzeAt source slot grade trail fuel report)
    (he : report.outcome = .Conflict explanation) : explanation.grade = grade := by
  rcases h.route with early | ⟨entry, _, traversal, _, _, _, _, _, _, result⟩
  · have hr := early.2
    rw [he] at hr
    exact hr.elim
  · cases hr : traversal.replay with
    | Invalid label | WorkLimit =>
      rw [FailureConflict.ReplayOutcome, hr, he] at result
      contradiction
    | Complete active =>
      rw [FailureConflict.ReplayOutcome, hr, he] at result
      exact result.grade_eq

private theorem admissible_of_exclusion {model : Snapshot 2 U32} {P : Program} {q : Rel}
    {mask : Pins} {grade : Usize}
    (bridge : SourceBridge model P q (FailureReplaySource.observe (atomName nm)))
    (hex : SourceFailures.Excludes nm P q mask grade) : Admissible model.entries grade.val (pins mask) := by
  rintro ⟨values, ha, hh⟩
  have hp := (bridge.exactAt grade.val values).mp hh
  have he : FailureReplaySource.observe (atomName nm) values ∈
      levelPairs P grade.val q ∩ {pair | ∃ v, Mask.Accepts (pins mask) v ∧
        FailureReplaySource.observe (atomName nm) v = pair} := ⟨hp, values, ha, rfl⟩
  unfold SourceFailures.Excludes at hex
  rw [hex] at he
  exact he

structure InstallAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (model : Snapshot 2 U32) (before after : failure_service.Cursor) (slot : Usize)
    (trail : Slice failure_conflict.Event) (fuel : Usize) (report : failure_conflict.Report) : Prop where
  cursor : CursorAt nm names P q model after
  source : after.source = before.source
  grade : after.grade = before.grade
  position : after.position = before.position
  analysis : FailureConflict.AnalyzeAt before.source slot before.grade trail fuel report
  route : match report.outcome with
    | .Refused _ => after = before
    | .Conflict explanation => after.exclude = some explanation.premises ∧
        FailureConflict.ConflictAt nm P q trail.val explanation

/-- A failed plan retains the exact cursor, including its prior installed
exclusion. A successful one retains the table, grade and read position. -/
theorem install_spec (hnm : Function.Injective nm) (P : Program) (q : Rel) (model : Snapshot 2 U32)
    (cursor : failure_service.Cursor) (hs : CursorAt nm names P q model cursor)
    (slot : Usize) (trail : Slice failure_conflict.Event) (fuel : Usize) :
    cursor.install slot trail fuel ⦃ report next =>
      InstallAt nm names P q model cursor next slot trail fuel report ⦄ := by
  unfold failure_service.Cursor.install
  step with FailureConflict.analyze_source_spec hnm P q cursor.source hs.source slot cursor.grade trail fuel
    as ⟨report, hcheck, hconflict⟩
  cases he : report.outcome with
  | Refused reason =>
    exact (WP.spec_ok _).mpr ⟨hs, rfl, rfl, rfl, hcheck, by simp [he]⟩
  | Conflict explanation =>
    have hc := hconflict explanation he
    have hgrade := explanation_grade hcheck he
    have ha : Admissible model.entries cursor.grade.val (pins explanation.premises) :=
      admissible_of_exclusion hs.bridge (hgrade ▸ hc.covered)
    have hn : CursorAt nm names P q model { cursor with exclude := some explanation.premises } := by
      refine ⟨hs.source, hs.table, hs.atoms, hs.bridge, hs.position, ?_, hs.gradeExact, hs.full⟩
      intro mask hm
      exact (Option.some.inj hm) ▸ ha
    exact (WP.spec_ok _).mpr ⟨hn, rfl, rfl, rfl, hcheck, by simp [he, hc]⟩

private theorem service_table_spec (source : source_failures.SourceFailures) :
    source.service_table ⦃ result => result = FailureCapture.view source.lemmas.captured ⦄ := by
  simpa only [source_failures.SourceFailures.service_table] using FailureStore.snapshot_spec source.lemmas

private theorem service_entries_spec (table : failure_replay.Snapshot) :
    table.service_entries ⦃ result => result = table.entries ⦄ := by
  simp [failure_replay.Snapshot.service_entries]

structure ResumeAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (model : Snapshot 2 U32) (before after : failure_service.Cursor) (fuel : Usize)
    (batch : failure_service.Batch) : Prop where
  cursor : CursorAt nm names P q model after
  source : after.source = before.source
  grade : after.grade = before.grade
  exclusion : after.exclude = before.exclude
  batch : BatchAt model.entries before.grade before.position.val fuel batch after.position.val

private theorem scan_resume_spec {P : Program} {q : Rel} {model : Snapshot 2 U32}
    {cursor : failure_service.Cursor} (hs : CursorAt nm names P q model cursor)
    (entries : Slice failure_replay.Entry)
    (hrows : List.Forall₂ FailureReplay.EntryAt entries.val model.entries) (fuel : Usize) :
    (do
      let (result, position) ← failure_service.scan entries cursor.grade cursor.exclude cursor.position fuel
      ok (result, { cursor with position })) ⦃ batch next =>
      ResumeAt nm names P q model cursor next fuel batch ⦄ := by
  step with scan_spec entries model.entries hrows hs.atoms cursor.grade cursor.position fuel cursor.exclude
    hs.position hs.exclusion as ⟨out, pos, hbatch⟩
  exact ⟨⟨hs.source, hs.table, hs.atoms, hs.bridge, hbatch.position.2, hs.exclusion, hs.gradeExact, hs.full⟩,
    rfl, rfl, rfl, hbatch⟩

private theorem bulk_resume {P : Program} {q : Rel} {model : Snapshot 2 U32}
    {cursor : failure_service.Cursor} (hs : CursorAt nm names P q model cursor)
    {fuel stop skipped : Usize} (hpaid : 0 < fuel.val)
    (hstop : stop.val = model.entries.length) (hmore : cursor.position.val < model.entries.length)
    (hskipped : skipped.val = stop.val - cursor.position.val) (hfree : Free cursor.exclude) :
    ResumeAt nm names P q model cursor { cursor with position := stop } fuel
      ⟨.Complete, Vec.new Pair, 1#usize, 0#usize, skipped⟩ := by
  obtain ⟨mask, hm, hall⟩ := hfree.unknown
  have hnone := excluded_all_empty (hs.exclusion mask hm) hs.atoms hall
    (part := model.entries) (fun _ he => he)
  have hbefore := excluded_all_empty (hs.exclusion mask hm) hs.atoms hall
    (part := model.entries.take cursor.position.val) (fun _ => List.mem_of_mem_take)
  have hbeforeStop : cursor.position.val < stop.val := hstop.symm ▸ hmore
  refine ⟨⟨hs.source, hs.table, hs.atoms, hs.bridge, hstop.le, hs.exclusion, hs.gradeExact, hs.full⟩,
    rfl, rfl, rfl, ⟨⟨hbeforeStop.le, hstop.le⟩, ?_, hpaid, hstop, Or.inr ⟨rfl, rfl, hskipped, hbeforeStop⟩⟩⟩
  simp [Prefix, Vec.new, hstop, hbefore, hnone]

/-- The whole-suffix shortcut applies only for a checked premise-free
conflict. Other resumes scan a paid prefix and keep every remaining row. -/
theorem resume_spec (P : Program) (q : Rel) (model : Snapshot 2 U32)
    (cursor : failure_service.Cursor) (hs : CursorAt nm names P q model cursor) (fuel : Usize) :
    cursor.resume fuel ⦃ batch next => ResumeAt nm names P q model cursor next fuel batch ⦄ := by
  unfold failure_service.Cursor.resume
  step with service_table_spec cursor.source as ⟨table, ht⟩
  step with service_entries_spec table as ⟨entries, hent⟩
  have hraw := hs.table.entries
  rw [hent, ht]
  have hrows : List.Forall₂ FailureReplay.EntryAt (FailureCapture.view cursor.source.lemmas.captured).entries.val
      model.entries := hraw
  let native := (FailureCapture.view cursor.source.lemmas.captured).entries
  have hlen : native.len.val = model.entries.length := by
    simpa only [Slice.len_val] using hrows.length_eq
  have hnormal := scan_resume_spec hs native hrows fuel
  split
  · rename_i hlt
    have hmore : cursor.position.val < model.entries.length := by scalar_tac
    split
    · rename_i hf
      have hpaid : 0 < fuel.val := hf
      step with unconditional_spec cursor.exclude as ⟨bit, hb⟩
      cases bit with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact hnormal
      | true =>
        simp only [ite_true]
        step with Usize.sub_spec (x := native.len) (y := cursor.position) (by scalar_tac)
          as ⟨skipped, hskipped, _⟩
        exact bulk_resume hs hpaid hlen hmore (by scalar_tac) (hb.mp rfl)
    · exact hnormal
  · exact hnormal

/-- Positive credit either reaches the end or advances the retained
ordinary prefix by at least one row. -/
theorem BatchAt.progress {entries : List (Entry 2 U32)} {grade fuel : Usize} {before after : Nat}
    {batch : failure_service.Batch} (h : BatchAt entries grade before fuel batch after)
    (hbefore : before < entries.length) (hpaid : 0 < fuel.val) : before < after := by
  cases hstop : batch.stop with
  | Complete =>
    have he := h.stop
    rw [hstop] at he
    omega
  | UnsupportedRow =>
    have he := h.stop
    rw [hstop] at he
    exact he.elim
  | Paused =>
    have hst := h.stop
    rw [hstop] at hst
    rcases h.work with ⟨hcost, _, hpos⟩ | ⟨_, _, _, hmore⟩
    · have hm : batch.rows_read = fuel := hcost.symm.trans hst.2
      rw [hpos, hm]
      omega
    · exact hmore

/-- Completing a sequence of batches yields precisely the source answer
set at the cursor's fixed grade. The prior list is the accumulated
ordinary prefix from preceding calls. -/
theorem completed_source {P : Program} {q : Rel} {model : Snapshot 2 U32}
    {before after : failure_service.Cursor} {fuel : Usize} {batch : failure_service.Batch}
    (h : ResumeAt nm names P q model before after fuel batch)
    (hcomplete : batch.stop = .Complete) {prior : List Pair}
    (hprefix : prior = Prefix model.entries before.grade.val before.position.val) :
    emittedPairs (atomName nm) (prior ++ batch.answers.val) = levelPairs P before.grade.val q := by
  have hend := h.batch.stop
  rw [hcomplete] at hend
  have he := h.batch.ordered
  rw [← hprefix, hend] at he
  simp only [Prefix, List.take_length] at he
  rw [he, ← h.grade]
  exact h.cursor.gradeExact

theorem completed_full {P : Program} {q : Rel} {model : Snapshot 2 U32}
    {before after : failure_service.Cursor} {fuel : Usize} {batch : failure_service.Batch}
    (h : ResumeAt nm names P q model before after fuel batch)
    (hcomplete : batch.stop = .Complete) (hgrade : 2 ≤ before.grade.val) {prior : List Pair}
    (hprefix : prior = Prefix model.entries before.grade.val before.position.val) :
    emittedPairs (atomName nm) (prior ++ batch.answers.val) = P.pairs q := by
  rw [completed_source h hcomplete hprefix, ← h.grade]
  exact h.cursor.full (h.grade.symm ▸ hgrade)

/-- Executions may interleave checked installations with any number of
ordinary cursor resumes. The trace records the exact concatenated batches. -/
inductive Trace : failure_service.Cursor → List Pair → failure_service.Cursor → Prop
  | empty (cursor) : Trace cursor [] cursor
  | resume {before next final : failure_service.Cursor} {fuel : Usize}
      {batch : failure_service.Batch} {tail : List Pair}
      (step : before.resume fuel = ok (batch, next))
      (rest : Trace next tail final) : Trace before (batch.answers.val ++ tail) final
  | install {before next final : failure_service.Cursor} {slot fuel : Usize}
      {trail : Slice failure_conflict.Event} {report : failure_conflict.Report} {tail : List Pair}
      (step : before.install slot trail fuel = ok (report, next))
      (rest : Trace next tail final) : Trace before tail final

theorem Trace.correct (hnm : Function.Injective nm) (P : Program) (q : Rel) (model : Snapshot 2 U32)
    {before final : failure_service.Cursor} {answers : List Pair} (run : Trace before answers final)
    (hs : CursorAt nm names P q model before) :
    CursorAt nm names P q model final ∧ final.source = before.source ∧ final.grade = before.grade ∧
      Prefix model.entries before.grade.val before.position.val ++ answers =
        Prefix model.entries before.grade.val final.position.val := by
  induction run with
  | empty cursor => exact ⟨hs, rfl, rfl, List.append_nil _⟩
  | @resume before next final fuel batch tail hstep _ ih =>
    have h := resume_spec P q model before hs fuel
    rw [hstep, WP.spec_ok] at h
    obtain ⟨hfinal, hsource, hgrade, horder⟩ := ih h.cursor
    refine ⟨hfinal, hsource.trans h.source, hgrade.trans h.grade, ?_⟩
    rw [← List.append_assoc, h.batch.ordered, ← h.grade]
    exact horder
  | @install before next final slot fuel trail report tail hstep _ ih =>
    have h := install_spec hnm P q model before hs slot trail fuel
    rw [hstep, WP.spec_ok] at h
    obtain ⟨hfinal, hsource, hgrade, horder⟩ := ih h.cursor
    refine ⟨hfinal, hsource.trans h.source, hgrade.trans h.grade, ?_⟩
    simpa only [h.grade, h.position] using horder

theorem Trace.complete_exact (hnm : Function.Injective nm) (P : Program) (q : Rel) (model : Snapshot 2 U32)
    {before final : failure_service.Cursor} {answers : List Pair} (run : Trace before answers final)
    (hs : CursorAt nm names P q model before) (hstart : before.position.val = 0)
    (hend : final.position.val = model.entries.length) :
    answers = ordinaryAnswers model.entries before.grade.val ∧
      emittedPairs (atomName nm) answers = levelPairs P before.grade.val q := by
  have ⟨_, _, _, horder⟩ := run.correct hnm P q model hs
  simp only [hstart, hend, Prefix, List.take_zero, List.take_length, ordinaryAnswers, List.filterMap_nil,
    List.nil_append] at horder
  exact ⟨horder, horder.symm ▸ hs.gradeExact⟩

end RwLogVerified.FailureService
