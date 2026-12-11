import RwLogVerified.RequiredScheduleTraceExact

/-!
# Native converse observations of protected search

The scheduler produces one canonical prefix. Both consumers read that
same prefix and preserve the ordered required reports, their logical
constraints, and all stopping conditions.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.ConverseSchedule

open rwlog_core RwLog
open RwLogVerified.RequiredSchedule (ScheduledAt PolicySymbolsAt policy)
open RwLogVerified.RequiredScheduleTrace
  (Trace Scheduled reports finalReport arenaBudget availableVisits PrefixCorrect)

abbrev Orientation := converse_schedule.Orientation
abbrev View := converse_schedule.View
abbrev Batch := converse_schedule.Batch

/-- The source query represented by one view of the checked canonical source. -/
def orientedQuery (q : Rel) : Orientation → Rel
  | .Forward => q
  | .Converse => .conv q

def orientedRelation (relation : PRel) : Orientation → PRel
  | .Forward => relation
  | .Converse => relation.inv

theorem oriented_query_pairs (P : Program) (q : Rel) (orientation : Orientation) :
    P.pairs (orientedQuery q orientation) = orientedRelation (P.pairs q) orientation := by
  cases orientation <;> rfl

def swapAnswers : eval.Answers → eval.Answers
  | .Nil => .Nil
  | .Cons span tail => .Cons ⟨span.r, span.l, span.c⟩ (swapAnswers tail)

def orientAnswers (answers : eval.Answers) : Orientation → eval.Answers
  | .Forward => answers
  | .Converse => swapAnswers answers

@[simp] theorem swapAnswers_twice (raw : eval.Answers) : swapAnswers (swapAnswers raw) = raw := by
  induction raw with
  | Nil => rfl
  | Cons span tail ih => cases span; simp [swapAnswers, ih]

theorem read_answers_eq (raw : eval.Answers) (orientation : Orientation) :
    converse_schedule.read_answers raw orientation = ok (orientAnswers raw orientation) := by
  induction raw with
  | Nil => cases orientation <;> rw [converse_schedule.read_answers] <;> rfl
  | Cons span tail ih =>
    cases orientation <;> simp [converse_schedule.read_answers, orientAnswers, swapAnswers, ih]

def orientTrace : Trace → Orientation → View
  | .Emission depth raw tail, orientation =>
    .Emission depth (orientAnswers raw orientation) (orientTrace tail orientation)
  | .Complete depth raw _, orientation => .Complete depth (orientAnswers raw orientation)
  | .DepthLimit depth raw _, orientation => .DepthLimit depth (orientAnswers raw orientation)
  | .SlotLimit _, _ => .SlotLimit
  | .FuelLimit _, _ => .FuelLimit

theorem read_trace_eq (trace : Trace) (orientation : Orientation) :
    converse_schedule.read_trace trace orientation = ok (orientTrace trace orientation) := by
  induction trace with
  | Emission depth raw tail ih =>
    simp [converse_schedule.read_trace, orientTrace, read_answers_eq, ih]
  | Complete depth raw unfolding | DepthLimit depth raw unfolding =>
    simp [converse_schedule.read_trace, orientTrace, read_answers_eq]
  | SlotLimit cursor | FuelLimit cursor => rw [converse_schedule.read_trace]; rfl

private theorem result_bind_eq {a b : Type} (res : Result a) (next : a → Result b) :
    Bind.bind res next = Aeneas.Std.bind res next := rfl

@[simp] theorem batch_read_eq (batch : Batch) (orientation : Orientation) :
    batch.read orientation = ok (orientTrace batch.canonical orientation) :=
  read_trace_eq batch.canonical orientation

/-- The pipeline performs each requested native read on the same canonical
batch, then recovers the actual canonical trace for resumption or inspection. -/
def readWithTrace (state : Scheduled) (slots : Usize) (orientation : Orientation) :
    Result (Trace × View) := do
  let batch ← converse_schedule.Batch.run state slots
  let shown ← batch.read orientation
  let canonical ← batch.into_trace
  ok (canonical, shown)

theorem readWithTrace_eq (state : Scheduled) (slots : Usize) (orientation : Orientation) :
    readWithTrace state slots orientation = (do
      let canonical ← required_schedule_trace.observe state slots
      ok (canonical, orientTrace canonical orientation)) := by
  simp only [readWithTrace, converse_schedule.Batch.run,
    converse_schedule.Batch.into_trace, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, batch_read_eq]

/-- Coupling retains the entire same native work result. In particular the
two views share the original policy, query, arena usage and raw visit order. -/
theorem canonical_coupling (state : Scheduled) (slots : Usize) (orientation : Orientation) :
    (do
      let (canonical, _) ← readWithTrace state slots orientation
      ok canonical) = required_schedule_trace.observe state slots := by
  simp only [readWithTrace_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  apply Aeneas.Std.bind_pure

theorem protected_reports_eq (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (state : Scheduled) (slots : Usize) (orientation : Orientation) :
    (do
      let (canonical, _) ← readWithTrace state slots orientation
      ok (reports canonical)) =
    (do
      let events ← RwLogVerified.runPolicy (policy nil P q arena state.policy) state.required
        (availableVisits state.slot.val slots.val)
      ok (events.map RequiredScheduleTrace.Report.ofEvent)) := by
  rw [readWithTrace_eq]
  simpa only [result_bind_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] using
    RequiredScheduleTrace.observe_reports_eq nil P q arena state slots

/-- Logical readout work counts report constructors and copied span cells. -/
def answerCells : eval.Answers → Nat
  | .Nil => 0
  | .Cons _ tail => 1 + answerCells tail

def canonicalCells : Trace → Nat
  | .Emission _ raw tail => 1 + answerCells raw + canonicalCells tail
  | .Complete _ raw _ | .DepthLimit _ raw _ => 1 + answerCells raw
  | .SlotLimit _ | .FuelLimit _ => 1

def viewCells : View → Nat
  | .Emission _ raw tail => 1 + answerCells raw + viewCells tail
  | .Complete _ raw | .DepthLimit _ raw => 1 + answerCells raw
  | .SlotLimit | .FuelLimit => 1

@[simp] theorem swapAnswers_cells (answers : eval.Answers) :
    answerCells (swapAnswers answers) = answerCells answers := by
  induction answers with
  | Nil => rfl
  | Cons _ _ ih => simp [swapAnswers, answerCells, ih]

@[simp] theorem orientAnswers_cells (answers : eval.Answers) (orientation : Orientation) :
    answerCells (orientAnswers answers orientation) = answerCells answers := by
  cases orientation <;> simp [orientAnswers]

theorem orientTrace_cells (canonical : Trace) (orientation : Orientation) :
    viewCells (orientTrace canonical orientation) = canonicalCells canonical := by
  induction canonical <;> simp_all [orientTrace, viewCells, canonicalCells]

/-- Reading twice preserves one scheduler trace and charges the same number
of logical output cells to each consumer. -/
theorem paired_observation (state : Scheduled) (slots : Usize)
    (first second : Orientation) :
    (do
      let batch ← converse_schedule.Batch.run state slots
      let left ← batch.read first
      let right ← batch.read second
      let trace ← batch.into_trace
      ok (trace, left, right)) =
    (do
      let trace ← required_schedule_trace.observe state slots
      ok (trace, orientTrace trace first, orientTrace trace second)) := by
  simp only [converse_schedule.Batch.run, converse_schedule.Batch.into_trace,
    result_bind_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, batch_read_eq]

theorem paired_readout_cost (batch : Batch) (first second : Orientation) :
    (do
      let left ← batch.read first
      let right ← batch.read second
      ok (left, right)) ⦃ views =>
        viewCells views.1 = canonicalCells batch.canonical ∧
        viewCells views.2 = canonicalCells batch.canonical ⦄ := by
  simp only [batch_read_eq, Aeneas.Std.bind_ok, WP.spec_ok]
  exact ⟨orientTrace_cells _ _, orientTrace_cells _ _⟩

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem swapAnswers_repr {arena : store.Store} {raw : eval.Answers} {spans : List Span}
    (ha : AnswersAt nm arena raw spans) :
    AnswersAt nm arena (swapAnswers raw) (spans.map Span.swap) := by
  induction ha with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.r, h.l, h.c⟩ ih

private theorem answerPairs_swap (M : Interp) (spans : List Span) :
    Answer.pairs M (spans.map Span.swap) = (Answer.pairs M spans).inv := by
  have hden (s : Span) : (s.swap).denAt M = (s.denAt M).inv := by
    ext p
    exact ⟨fun ⟨σ, hl, hr, hc⟩ => ⟨σ, hr, hl, hc⟩, fun ⟨σ, hl, hr, hc⟩ => ⟨σ, hr, hl, hc⟩⟩
  ext p
  simp [Answer.pairs, Answer.den, hden, PRel.inv]

theorem swapAnswers_pairs (arena : store.Store) (M : Interp) (raw : eval.Answers) :
    rustAnswerPairs nm arena M (swapAnswers raw) = (rustAnswerPairs nm arena M raw).inv := by
  ext p
  constructor
  · rintro ⟨spans, ha, hp⟩
    have hrepr := swapAnswers_repr ha
    rw [swapAnswers_twice] at hrepr
    refine ⟨spans.map Span.swap, hrepr, ?_⟩
    rw [answerPairs_swap]
    exact hp
  · rintro ⟨spans, ha, hp⟩
    refine ⟨spans.map Span.swap, swapAnswers_repr ha, ?_⟩
    rw [answerPairs_swap]
    exact hp

theorem orientAnswers_pairs (arena : store.Store) (M : Interp) (raw : eval.Answers)
    (orientation : Orientation) :
    rustAnswerPairs nm arena M (orientAnswers raw orientation) =
      orientedRelation (rustAnswerPairs nm arena M raw) orientation := by
  cases orientation
  · rfl
  · exact swapAnswers_pairs arena M raw

/-- For a self-converse query, the two stored views may be combined even
before completion. Retaining the swapped view preserves evidence even when
the canonical report only shows one direction of a span. -/
theorem self_converse_union (P : Program) (q : Rel) (arena : store.Store) (raw : eval.Answers)
    (hsound : rustAnswerPairs nm arena P.sorts.interp raw ⊆ P.pairs q)
    (hself : (P.pairs q).inv = P.pairs q) :
    rustAnswerPairs nm arena P.sorts.interp (orientAnswers raw .Forward) ∪
      rustAnswerPairs nm arena P.sorts.interp (orientAnswers raw .Converse) ⊆ P.pairs q := by
  apply Set.union_subset hsound
  rw [orientAnswers_pairs, orientedRelation, ← hself]
  exact fun _ h => hsound h

theorem self_converse_union_exact (P : Program) (q : Rel) (arena : store.Store) (raw : eval.Answers)
    (hexact : rustAnswerPairs nm arena P.sorts.interp raw = P.pairs q)
    (hself : (P.pairs q).inv = P.pairs q) :
    rustAnswerPairs nm arena P.sorts.interp (orientAnswers raw .Forward) ∪
      rustAnswerPairs nm arena P.sorts.interp (orientAnswers raw .Converse) = P.pairs q := by
  apply Set.Subset.antisymm (self_converse_union P q arena raw hexact.le hself)
  rw [← hexact]
  exact Set.subset_union_left

def viewReports : View → List (Usize × eval.Answers)
  | .Emission depth raw tail => (depth, raw) :: viewReports tail
  | .Complete depth raw | .DepthLimit depth raw => [(depth, raw)]
  | .SlotLimit | .FuelLimit => []

def orientReport (orientation : Orientation) :
    RequiredScheduleTrace.Report → Usize × eval.Answers
  | .emission depth raw | .complete depth raw _ | .depthLimit depth raw _ =>
    (depth, orientAnswers raw orientation)

theorem orientTrace_reports (canonical : Trace) (orientation : Orientation) :
    viewReports (orientTrace canonical orientation) = (reports canonical).map (orientReport orientation) := by
  induction canonical <;> simp_all [orientTrace, viewReports, reports, orientReport]

def viewedSearchPairs (nm : Option Nat → Sym) (P : Program) (orientation : Orientation)
    (events : List search.SearchStep) : PRel :=
  ⋃ event ∈ events,
    rustAnswerPairs nm event.unfolding.arena P.sorts.interp (orientAnswers event.answers orientation)

theorem viewedSearchPairs_eq (P : Program) (orientation : Orientation) (events : List search.SearchStep) :
    viewedSearchPairs nm P orientation events = orientedRelation (searchPairs nm P events) orientation := by
  cases orientation
  · rfl
  · ext pair
    simp [viewedSearchPairs, searchPairs, orientAnswers_pairs, orientedRelation, PRel.inv,
      search.SearchStep.pairs]

private theorem oriented_subset (orientation : Orientation) (a b : PRel) (h : a ⊆ b) :
    orientedRelation a orientation ⊆ orientedRelation b orientation := by
  cases orientation with
  | Forward => exact h
  | Converse => exact fun _ hp => h hp

/-- Required emissions retain their ordered spans and original arena evidence.
Each readout is sound and covers the transported reference observations for
the same protected visits, including unfinished prefixes. -/
theorem prefix_view (P : Program) (q : Rel) (state : Scheduled) (fuel : Nat)
    (canonical : Trace) (orientation : Orientation)
    (hcorrect : PrefixCorrect nm names P q state fuel canonical) :
    ∃ events : List search.SearchStep,
      viewReports (orientTrace canonical orientation) = events.map
        (fun event => (event.depth, orientAnswers event.answers orientation)) ∧
      viewedSearchPairs nm P orientation events ⊆ P.pairs (orientedQuery q orientation) ∧
      ∀ k < availableVisits state.slot.val fuel,
        orientedRelation ((pinnedPolicy (nm none) P q).pairs (state.required.depth.val + k)) orientation ⊆
          viewedSearchPairs nm P orientation events := by
  obtain ⟨events, hreports, hcorrect⟩ := hcorrect.observations
  refine ⟨events, ?_, ?_, ?_⟩
  · rw [orientTrace_reports, hreports, List.map_map]
    apply List.map_congr_left
    intro event _
    cases event <;> rfl
  · rw [viewedSearchPairs_eq, oriented_query_pairs]
    exact oriented_subset orientation _ _ hcorrect.sound
  · intro k hk
    rw [viewedSearchPairs_eq]
    exact oriented_subset orientation _ _ (hcorrect.covers k hk)

def viewFinal : View → Option (Usize × eval.Answers)
  | .Emission _ _ tail => viewFinal tail
  | .Complete depth answers => some (depth, answers)
  | .DepthLimit .. | .SlotLimit | .FuelLimit => none

/-- A readout derives its terminal status only from the canonical trace.
Fuel exhaustion, slot exhaustion, and depth limits never become completion. -/
theorem orientTrace_final_eq (trace : Trace) (orientation : Orientation) :
    viewFinal (orientTrace trace orientation) =
      (finalReport trace).map fun report => (report.depth, orientAnswers report.answers orientation) := by
  induction trace with
  | Emission _ _ _ ih => exact ih
  | Complete _ _ _ | DepthLimit _ _ _ | SlotLimit _ | FuelLimit _ => rfl

private theorem orientTrace_final (trace : Trace) (orientation : Orientation)
    (depth : Usize) (raw : eval.Answers) (unfolding : eval.Unfolding)
    (hf : finalReport trace = some (.Complete depth raw unfolding)) :
    viewFinal (orientTrace trace orientation) = some (depth, orientAnswers raw orientation) := by
  rw [orientTrace_final_eq, hf]
  rfl

private theorem final_mem {canonical : Trace} {depth : Usize} {raw : eval.Answers}
    {unfolding : eval.Unfolding}
    (hf : finalReport canonical = some (.Complete depth raw unfolding)) :
    RequiredScheduleTrace.Report.complete depth raw unfolding ∈ reports canonical := by
  induction canonical with
  | Emission _ _ _ ih => exact List.mem_cons_of_mem _ (ih hf)
  | Complete reported raw' arena =>
    simp only [finalReport, Option.some.injEq, search.SearchStep.Complete.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    exact List.mem_singleton_self _
  | DepthLimit _ _ _ | SlotLimit _ | FuelLimit _ => simp [finalReport] at hf

private theorem exact_canonical_final {P : Program} {q : Rel} {state : Scheduled}
    {fuel : Nat} {trace : Trace} {depth : Usize} {raw : eval.Answers} {unfolding : eval.Unfolding}
    (hs : PrefixCorrect nm names P q state fuel trace)
    (hf : finalReport trace = some (.Complete depth raw unfolding)) :
    rustAnswerPairs nm unfolding.arena P.sorts.interp raw = P.pairs q := by
  obtain ⟨events, hreps, hcorrect⟩ := hs.observations
  have hmem := final_mem hf
  rw [hreps, List.mem_map] at hmem
  obtain ⟨event, he, hr⟩ := hmem
  cases event with
  | Complete d a u =>
    cases hr
    exact hcorrect.final_exact _ he trivial
  | Emitted d a next | DepthLimit d a u => simp [RequiredScheduleTrace.Report.ofEvent] at hr

/-- Every final report delivered by the native wrapper denotes its requested
orientation of the source in the retained canonical arena. -/
theorem source_observation_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : Scheduled) (slots : Usize) (orientation : Orientation)
    (hs : ScheduledAt nm names P q state) (hc : PolicySymbolsAt nm P state.policy)
    (hdepth : state.required.depth.val + availableVisits state.slot.val slots.val ≤ Usize.max + 1)
    (hroom : Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val)) :
    readWithTrace state slots orientation ⦃ canonical shown =>
      PrefixCorrect nm names P q state slots.val canonical ∧
        viewCells shown = canonicalCells canonical ∧
        (∀ depth raw unfolding, finalReport canonical = some (.Complete depth raw unfolding) →
          viewFinal shown = some (depth, orientAnswers raw orientation) ∧
          rustAnswerPairs nm unfolding.arena P.sorts.interp (orientAnswers raw orientation) =
            P.pairs (orientedQuery q orientation)) ⦄ := by
  rw [readWithTrace_eq]
  step with RequiredScheduleTrace.observe_spec hnm hnames state slots hs hc hdepth hroom
    as ⟨canonical, hcorrect⟩
  refine ⟨hcorrect, orientTrace_cells _ _, ?_⟩
  intro depth raw unfolding hfinal
  refine ⟨orientTrace_final canonical orientation depth raw unfolding hfinal, ?_⟩
  rw [orientAnswers_pairs, exact_canonical_final hcorrect hfinal, oriented_query_pairs]

/-- A pinned finite completion witness gives exact final views in either
orientation under the same slot and arena assumptions as the scheduler. -/
theorem preserves_pinned_completion (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : Scheduled) (orientation : Orientation)
    (hs : ScheduledAt nm names P q state) (hc : PolicySymbolsAt nm P state.policy)
    (hslot : state.slot.val = 0) (hdepth : state.required.depth.val = 0)
    (hreference : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ requiredSteps : Nat, ∀ slots : Usize, slots.val = 2 * requiredSteps →
      Room state.required.unfolding.arena (arenaBudget (nm none) P q state slots.val) →
      readWithTrace state slots orientation ⦃ canonical shown =>
        ∃ depth raw unfolding, finalReport canonical = some (.Complete depth raw unfolding) ∧
          viewFinal shown = some (depth, orientAnswers raw orientation) ∧
          rustAnswerPairs nm unfolding.arena P.sorts.interp (orientAnswers raw orientation) =
            P.pairs (orientedQuery q orientation) ⦄ := by
  obtain ⟨requiredSteps, hr⟩ := RequiredScheduleTrace.observe_preserves_pinned_completion
    hnm hnames state hs hc hslot hdepth hreference
  refine ⟨requiredSteps, fun slots hfuel hroom => ?_⟩
  rw [readWithTrace_eq]
  step with hr slots hfuel hroom as ⟨canonical, event, hfinal, hcomplete, hexact⟩
  cases event with
  | Emitted _ _ _ | DepthLimit _ _ _ => exact False.elim hcomplete
  | Complete depth raw unfolding =>
    refine ⟨depth, raw, unfolding, hfinal,
      orientTrace_final canonical orientation depth raw unfolding hfinal, ?_⟩
    rw [orientAnswers_pairs, oriented_query_pairs]
    exact congrArg (fun relation => orientedRelation relation orientation) hexact

end RwLogVerified.ConverseSchedule
