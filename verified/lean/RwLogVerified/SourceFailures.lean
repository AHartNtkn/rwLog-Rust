import RwLogVerified.FailureStore
import RwLogVerified.RevisionReuse
import RwLogVerified.SearchInit

/-!
# Checked exclusion reuse on an owned source cursor

Capture reads the cursor's actual immutable query. Explicit requests are
compared in that cursor's own arena before any lemma is applied.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.SourceFailures

open WordPlan (Reads)
open Optimized.FailureReplay (Mask Snapshot)
open FailureSession (Pins pins)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def EqualAt (out : source_failures.Compared) (same : Prop) : Prop :=
  match out.equal with
  | none => out.remaining.val = 0
  | some bit => bit = true ↔ same

private structure ComparedAt (old next : store.Store) (fuel : Usize)
    (out : source_failures.Compared) (same : Prop) : Prop where
  remaining : out.remaining.val ≤ fuel.val
  reads : Reads old next (3 * (fuel.val - out.remaining.val))
  exact : EqualAt out same

private theorem ComparedAt.more {a b : store.Store} {f g : Usize}
    {out : source_failures.Compared} {same target : Prop}
    (h : ComparedAt a b f out same) (hfg : f.val ≤ g.val) (heq : same ↔ target) :
    ComparedAt a b g out target := by
  refine ⟨h.remaining.trans hfg, h.reads.mono (by omega), ?_⟩
  have hex := h.exact
  cases he : out.equal <;> simp only [EqualAt, he] at hex ⊢
  · exact hex
  · exact hex.trans heq

private theorem compare_pair (a b c d : eval.Expr) (arena : store.Store) (fuel remaining : Usize)
    (hr : Room arena (3 * fuel.val)) (hle : remaining.val ≤ fuel.val)
    (hl : source_failures.compare arena a c remaining ⦃ result next =>
      ComparedAt arena next remaining result (a = c) ⦄)
    (hR : ∀ (next : store.Store) (f : Usize), Inv next → Room next (3 * f.val) →
      source_failures.compare next b d f ⦃ result final =>
        ComparedAt next final f result (b = d) ⦄) :
    (do
      let (first, next) ← source_failures.compare arena a c remaining
      match first.equal with
      | none => ok (first, next)
      | some bit => if bit then source_failures.compare next b d first.remaining else ok (first, next))
      ⦃ result final => ComparedAt arena final fuel result (a = c ∧ b = d) ⦄ := by
  step with hl as ⟨first, next, hfirst⟩
  have hex := hfirst.exact
  cases he : first.equal with
  | none =>
    simp only [EqualAt, he] at hex
    rw [WP.spec_ok]
    exact ⟨hfirst.remaining.trans hle, hfirst.reads.mono (by have := hfirst.remaining; omega),
      by simpa only [EqualAt, he] using hex⟩
  | some bit =>
    cases bit with
    | false =>
      simp only [EqualAt, he, Bool.false_eq_true, false_iff] at hex
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨hfirst.remaining.trans hle, hfirst.reads.mono (by have := hfirst.remaining; omega),
        by simp only [EqualAt, he, Bool.false_eq_true, false_iff]; exact fun h => hex h.1⟩
    | true =>
      simp only [EqualAt, he, true_iff] at hex
      simp only [ite_true]
      have hRoom : Room next (3 * first.remaining.val) := hfirst.reads.room <|
        hr.mono (by have := hfirst.remaining; omega)
      step with hR next first.remaining hfirst.reads.inv hRoom as ⟨result, final, hlast⟩
      have hFirst := hfirst.remaining
      have hLast := hlast.remaining
      refine ⟨hLast.trans (hFirst.trans hle), (hfirst.reads.trans hlast.reads).mono (by omega), ?_⟩
      simpa only [hex, true_and] using hlast.exact

private theorem compare_spec (arena : store.Store) (left right : eval.Expr) (fuel : Usize)
    (hi : Inv arena) (hr : Room arena (3 * fuel.val)) :
    source_failures.compare arena left right fuel ⦃ out next =>
      ComparedAt arena next fuel out (left = right) ⦄ := by
  induction left generalizing arena right fuel
  all_goals
    rw [source_failures.compare.eq_def]
    split
    · exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, Reads.refl _ hi _, rfl⟩
    rename_i positive
    step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨remaining, hremaining, _⟩
    have hf : remaining.val + 1 = fuel.val := by scalar_tac
    have hle : remaining.val ≤ fuel.val := by omega
    have hr' : Room arena (3 * remaining.val) := hr.mono (by omega)
    cases right <;> dsimp only
    all_goals try solve
      | rw [source_failures.decided, bind_ok, WP.spec_ok]
        exact ⟨hle, Reads.refl _ hi _, by simp [EqualAt]⟩
  case a.Span a _ b =>
    have hr3 : Room arena 3 := hr.mono (by omega)
    step with RevisionReuse.same_expr_spec arena (.Span a) (.Span b) hi hr3 as ⟨bit, next, hcomp⟩
    obtain ⟨heq, spent, hspent, hkeep⟩ := hcomp
    simp only [source_failures.decided, bind_ok, WP.spec_ok]
    exact ⟨hle, ⟨hkeep.inv, hkeep.nodes, hkeep.tbl, by
      dsimp only
      rw [hkeep.ticks]
      simp only [RevisionReuse.comparisonCost] at hspent
      omega⟩, heq⟩
  case a.Call a _ b =>
    simp only [core.cmp.impls.PartialEqUsize.eq, lift, source_failures.decided, bind_ok, WP.spec_ok]
    exact ⟨hle, Reads.refl _ hi _, by simp [EqualAt]⟩
  case a.Conv a ih _ b =>
    refine WP.spec_mono (ih arena b remaining hi hr') ?_
    rintro ⟨out, next⟩ h
    exact h.more hle (by simp)
  all_goals
    rename_i a b ihLeft ihRight _ c d
    refine WP.spec_mono (compare_pair a b c d arena fuel remaining hr hle
      (ihLeft arena c remaining hi hr') (fun next f hi' hr'' => ihRight next d f hi' hr'')) ?_
    rintro ⟨out, final⟩ h
    exact h.more (Nat.le_refl _) (by simp)


open FailureCapture (atomName)
open SourceValidation (DenseProgramAt checkBudget)

private noncomputable def encode (nm : Option Nat → Sym) (sym : Sym) : Option U32 := by
  classical
  exact if h : ∃ key, atomName nm key = sym then some h.choose else none

private theorem encode_code (hnm : Function.Injective nm) (key : U32) :
    encode nm (atomName nm key) = some key := by
  unfold encode
  split
  · rename_i h
    have he := Option.some.inj (hnm h.choose_spec)
    have hk : h.choose = key := by scalar_tac
    rw [hk]
  · rename_i h
    exact (h ⟨key, rfl⟩).elim

private theorem decode_code {sym : Sym} {key : U32} (h : encode nm sym = some key) :
    atomName nm key = sym := by
  unfold encode at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · contradiction

private theorem atomName_injective (hnm : Function.Injective nm) :
    Function.Injective (atomName nm) := by
  intro a b hab
  have hv := Option.some.inj (hnm hab)
  scalar_tac

def localScope : failure_session.Scope := ⟨0#u64, 0#u64⟩

/-- The evidence and the ordinary cursor refer to one represented source.
The fixed scope is internal bookkeeping for one owned store. -/
structure At (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (session : source_failures.SourceFailures) : Prop where
  cursor : SearchAt nm names P q session.cursor
  scope : session.lemmas.source = localScope
  source : FailureStore.SourceAt (encode nm) q session.lemmas

/-- Optional source reads preserve the ordinary continuation and its
immutable query, definitions, memo, node identities, and scratch tables. -/
structure Retained (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (q : Rel) (before after : search.Search) (budget : Nat) : Prop where
  cursor : SearchAt nm names P q after
  query : after.query = before.query
  depth : after.depth = before.depth
  flags : after.flags = before.flags
  definitions : after.unfolding.definitions = before.unfolding.definitions
  memo : after.unfolding.memo = before.unfolding.memo
  reads : Reads before.unfolding.arena after.unfolding.arena budget

private theorem retained_arena {P : Program} {q : Rel} {s : search.Search}
    {arena : store.Store} {n : Nat} (hs : SearchAt nm names P q s)
    (h : Reads s.unfolding.arena arena n) :
    Retained nm names P q s { s with unfolding := { s.unfolding with arena } } n :=
  ⟨⟨⟨h.inv, hs.unfolding.definitions.extends h.extends, hs.unfolding.memo.extends h.extends⟩,
    hs.query.extends h.extends, hs.flagsUpper, hs.flagsLength⟩, rfl, rfl, rfl, rfl, rfl, h⟩

def outcomeCursor : source_failures.Outcome → search.Search
  | .Ready session => session.cursor
  | .CaptureDeclined _ cursor => cursor
  | .LemmaCapacity cursor => cursor

structure StartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (q : Rel) (before : search.Search) (fuel lemmaCapacity : Usize) (out : source_failures.Start) : Prop where
  budget : out.charged.val ≤ fuel.val
  retained : Retained nm names P q before (outcomeCursor out.outcome) (3 * out.charged.val)
  outcome : match out.outcome with
    | .Ready session =>
      At nm names P q session ∧ session.lemmas.lemmas.val = [] ∧ session.lemmas.capacity = lemmaCapacity
    | .CaptureDeclined .. => True
    | .LemmaCapacity _ => ProducerStreams.maxSlots < lemmaCapacity.val

private theorem unfolding_capture_spec (hnm : Function.Injective nm) (cursor : search.Search)
    (P : Program) (q : Rel) (fuel capacity : Usize) (hs : SearchAt nm names P q cursor)
    (hr : Room cursor.unfolding.arena (3 * fuel.val)) :
    cursor.unfolding.capture_failure_source cursor.query fuel capacity ⦃ report next =>
      FailureCapture.CaptureAt (encode nm) q fuel cursor.unfolding.arena next.arena report ∧
      Retained nm names P q cursor { cursor with unfolding := next } (3 * report.charged.val) ⦄ := by
  unfold eval.Unfolding.capture_failure_source
  step with FailureCapture.capture_spec cursor.unfolding.arena cursor.query q hs.unfolding.arena
    hs.query (encode nm) (encode_code hnm) fuel capacity hr as ⟨report, arena, hc⟩
  exact ⟨hc, retained_arena hs hc.reads⟩

private theorem capture_cursor_spec (hnm : Function.Injective nm) (cursor : search.Search)
    (P : Program) (q : Rel) (fuel capacity : Usize) (hs : SearchAt nm names P q cursor)
    (hr : Room cursor.unfolding.arena (3 * fuel.val)) :
    cursor.capture_failure_source fuel capacity ⦃ report next =>
      FailureCapture.CaptureAt (encode nm) q fuel cursor.unfolding.arena next.unfolding.arena report ∧
      Retained nm names P q cursor next (3 * report.charged.val) ⦄ := by
  unfold search.Search.capture_failure_source
  step with unfolding_capture_spec hnm cursor P q fuel capacity hs hr as ⟨report, next, hc, hkeep⟩
  exact ⟨hc, hkeep⟩

theorem start_spec (hnm : Function.Injective nm) (cursor : search.Search) (P : Program) (q : Rel)
    (fuel entryCapacity lemmaCapacity : Usize) (hs : SearchAt nm names P q cursor)
    (hr : Room cursor.unfolding.arena (3 * fuel.val)) :
    source_failures.SourceFailures.start cursor fuel entryCapacity lemmaCapacity ⦃
      StartAt nm names P q cursor fuel lemmaCapacity ⦄ := by
  unfold source_failures.SourceFailures.start
  step with capture_cursor_spec hnm cursor P q fuel entryCapacity hs hr as ⟨capture, next, hc, hnext⟩
  cases he : capture.status with
  | Declined reason =>
    exact (WP.spec_ok _).mpr ⟨hc.budget, hnext, trivial⟩
  | Ready captured =>
    have hcaptured := hc.status
    rw [he] at hcaptured
    simp only [source_failures.local_scope, bind_ok]
    step with FailureStore.new_spec (⟨0#u64, 0#u64⟩) captured lemmaCapacity hcaptured as ⟨started, hstart⟩
    cases started with
    | Ready lemmas =>
      exact (WP.spec_ok _).mpr ⟨hc.budget, hnext,
        ⟨hnext.cursor, hstart.1, hstart.2.2.2.2.2⟩, hstart.2.2.2.1, hstart.2.2.1⟩
    | CapacityLimit _ =>
      exact (WP.spec_ok _).mpr ⟨hc.budget, hnext, hstart.2⟩

def CheckedStartAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (source : eval.Unfolding) (fuel lemmaCapacity : Usize)
    (out : source_failures.CheckedStart) : Prop :=
  ∃ initial, CheckedSearchInit nm names P q query source (P.WellFormed q) initial ∧
    match initial, out with
    | .Ready cursor, .Ready start => StartAt nm names P q cursor fuel lemmaCapacity start
    | .Invalid retained, .Invalid returned => returned = retained
    | _, _ => False

theorem start_checked_spec (hnm : Function.Injective nm) (source : eval.Unfolding) (P : Program)
    (q : Rel) (query : eval.Expr) (fuel entryCapacity lemmaCapacity : Usize)
    (hs : UnfoldingAt nm names P source)
    (hd : DenseProgramAt nm names source.arena source.definitions.deref P)
    (hq : ExprAt nm names source.arena query q) (hsorts : P.sorts.WellFormed)
    (hr : Room source.arena (checkBudget P q + 3 * fuel.val)) :
    source_failures.SourceFailures.start_checked source query fuel entryCapacity lemmaCapacity ⦃
      CheckedStartAt nm names P q query source fuel lemmaCapacity ⦄ := by
  unfold source_failures.SourceFailures.start_checked
  step with search_new_checked_wellFormed_spec hnm source P q query hs hd hq hsorts
    (hr.mono (Nat.le_add_right _ _)) as ⟨initial, hstart⟩
  cases initial with
  | Invalid retained => exact (WP.spec_ok _).mpr ⟨.Invalid retained, hstart, rfl⟩
  | Ready cursor =>
    have hroom : Room cursor.unfolding.arena (3 * fuel.val) := by
      have ht := hstart.snapshot.ticks
      dsimp only [search.SearchInit.unfolding] at ht
      unfold Room at hr ⊢
      omega
    step with start_spec hnm cursor P q fuel entryCapacity lemmaCapacity hstart.start.1 hroom as ⟨started, h⟩
    exact ⟨.Ready cursor, hstart, h⟩

/-- The retained table is the complete compiled source and keeps the
same atom encoding as the original captured query. -/
theorem captured_source (hnm : Function.Injective nm) {s : source_failures.SourceFailures}
    {P : Program} {q : Rel} (hs : At nm names P q s) :
    ∃ (keys : Sym → Option U32) (model : Snapshot 2 U32),
      (∀ sym key, keys sym = some key → atomName nm key = sym) ∧
      Function.Injective (atomName nm) ∧ FailureReplaySource.compile keys 0 q = some model ∧
      FailureReplay.SnapshotAt (FailureCapture.view s.lemmas.captured) model := by
  obtain ⟨model, hc, ht⟩ := hs.source
  exact ⟨encode nm, model, fun _ _ h => decode_code h, atomName_injective hnm, hc, ht.table⟩

theorem into_search_spec (session : source_failures.SourceFailures) :
    session.into_search ⦃ ordinary => ordinary = session.cursor ⦄ := by
  simp [source_failures.SourceFailures.into_search]

def Excludes (nm : Option Nat → Sym) (P : Program) (q : Rel) (mask : Pins) (grade : Usize) : Prop :=
  levelPairs P grade.val q ∩ {pair | ∃ v, Mask.Accepts (pins mask) v ∧
    FailureReplaySource.observe (atomName nm) v = pair} = ∅

/-- An admitted lemma entails the exact bounded exclusion whenever the
request keeps every premise and stays within the checked source grade. -/
theorem applicable_excludes (hnm : Function.Injective nm) {s : source_failures.SourceFailures}
    {P : Program} {q : Rel} (hs : At nm names P q s) {entry : failure_session.Evidence}
    (he : entry ∈ s.lemmas.lemmas.val) {mask : Pins} {grade : Usize}
    (hf : FailureStore.Fits mask grade entry) : Excludes nm P q mask grade := by
  obtain ⟨snapshot, hcompiled, hstore⟩ := hs.source
  have bridge := FailureReplaySource.compile_sourceBridge
    (fun _ _ => decode_code (nm := nm)) (atomName_injective hnm) P q 0 hcompiled
  obtain ⟨ex, _, hm, hg⟩ := FailureSession.view_at hstore.table (hstore.checked entry he)
  have accepted : Optimized.FailureReplay.checkReuse ex (pins mask) grade.val = true := by
    rw [Optimized.FailureReplay.checkReuse_exact, hm, hg]
    exact hf
  exact Optimized.FailureReplay.checkReuse_source_empty bridge accepted

theorem probe_spec (hnm : Function.Injective nm) (s : source_failures.SourceFailures) (P : Program)
    (q : Rel) (mask : Pins) (grade fuel : Usize) (hs : At nm names P q s) :
    s.probe mask grade fuel ⦃ report =>
      FailureStore.ProbeAt s.lemmas localScope mask grade fuel report ∧
        (∀ slot, report.status = .Hit slot → Excludes nm P q mask grade) ⦄ := by
  simp only [source_failures.SourceFailures.probe, source_failures.local_scope, bind_ok]
  refine WP.spec_mono (FailureStore.probe_source_empty_spec s.lemmas localScope mask grade fuel
    hs.source (fun _ _ => decode_code) (atomName_injective hnm) P) ?_
  intro report h
  exact ⟨h.1, fun slot hit => (h.2 slot hit).2⟩

theorem learn_at_spec (s : source_failures.SourceFailures) (P : Program) (q : Rel)
    (slot : Usize) (mask : Pins) (grade fuel : Usize) (hs : At nm names P q s) :
    s.learn_at slot mask grade fuel ⦃ out next =>
      At nm names P q next ∧ next.cursor = s.cursor ∧
      ∃ table, FailureReplaySource.compile (encode nm) 0 q = some table ∧
        FailureStore.UpdateAt table s.lemmas next.lemmas localScope slot mask (some grade) fuel out ⦄ := by
  obtain ⟨table, htable, hstore⟩ := hs.source
  simp only [source_failures.SourceFailures.learn_at, source_failures.local_scope, bind_ok]
  step with FailureStore.learn_at_spec s.lemmas table hstore (⟨0#u64, 0#u64⟩) slot mask grade fuel as ⟨out, lemmas, h⟩
  exact ⟨⟨hs.cursor, h.kept.1.trans hs.scope, table, htable, h.valid⟩, table, htable, h⟩

theorem weaken_at_spec (s : source_failures.SourceFailures) (P : Program) (q : Rel)
    (slot : Usize) (mask : Pins) (fuel : Usize) (hs : At nm names P q s) :
    s.try_weaken_at slot mask fuel ⦃ out next =>
      At nm names P q next ∧ next.cursor = s.cursor ∧
      FailureStore.Promotion s.lemmas slot mask out ∧
      ∃ table, FailureReplaySource.compile (encode nm) 0 q = some table ∧
        FailureStore.UpdateAt table s.lemmas next.lemmas localScope slot mask
          (FailureStore.storedGrade s.lemmas slot) fuel out ⦄ := by
  obtain ⟨table, htable, hstore⟩ := hs.source
  simp only [source_failures.SourceFailures.try_weaken_at, source_failures.local_scope, bind_ok]
  step with FailureStore.weaken_at_spec s.lemmas table hstore (⟨0#u64, 0#u64⟩) slot mask fuel as ⟨out, lemmas, h, hp⟩
  exact ⟨⟨hs.cursor, h.kept.1.trans hs.scope, table, htable, h.valid⟩, hp, table, htable, h⟩

structure QueryProbeAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q request : Rel)
    (s next : source_failures.SourceFailures) (raw : eval.Expr) (mask : Pins) (grade fuel : Usize)
    (out : source_failures.QueryProbe) : Prop where
  retained : Retained nm names P q s.cursor next.cursor (3 * out.compared.val)
  session : At nm names P q next
  lemmas : next.lemmas = s.lemmas
  budget : out.compared.val ≤ fuel.val
  observation : match out.outcome with
    | .Checked report =>
      raw = s.cursor.query ∧ request = q ∧ out.compared.val + report.charged.val ≤ fuel.val ∧
        (∀ slot, report.status = .Hit slot → Excludes nm P request mask grade)
    | .DifferentQuery => raw ≠ s.cursor.query
    | .ComparisonLimit => out.compared = fuel

/-- Scope selection is checked by actual source syntax, including all
represented term handles. Refusals retain the same ordinary continuation. -/
theorem probe_query_spec (hnm : Function.Injective nm) (s : source_failures.SourceFailures)
    (P : Program) (q request : Rel) (raw : eval.Expr) (mask : Pins) (grade fuel : Usize)
    (hs : At nm names P q s) (hr : Room s.cursor.unfolding.arena (3 * fuel.val))
    (hq : ExprAt nm names s.cursor.unfolding.arena raw request) :
    s.probe_query raw mask grade fuel ⦃ out next =>
      QueryProbeAt nm names P q request s next raw mask grade fuel out ⦄ := by
  unfold source_failures.SourceFailures.probe_query search.Search.compare_failure_query
    eval.Unfolding.compare_failure_query
  simp only [Std.bind_assoc]
  step with compare_spec s.cursor.unfolding.arena s.cursor.query raw fuel
    hs.cursor.unfolding.arena hr as ⟨result, hc⟩
  obtain ⟨comparison, arena⟩ := result
  have hle := hc.remaining
  step with Usize.sub_spec (x := fuel) (y := comparison.remaining) hle as ⟨compared, hspent, _⟩
  let next : source_failures.SourceFailures :=
    { s with cursor := { s.cursor with unfolding := { s.cursor.unfolding with arena } } }
  have hnext : Retained nm names P q s.cursor next.cursor (3 * compared.val) :=
    retained_arena hs.cursor (hc.reads.mono (by scalar_tac))
  have hsession : At nm names P q next := ⟨hnext.cursor, hs.scope, hs.source⟩
  have hex := hc.exact
  have hb : compared.val ≤ fuel.val := by scalar_tac
  cases he : comparison.equal with
  | none =>
    simp only [EqualAt, he] at hex
    exact (WP.spec_ok _).mpr ⟨hnext, hsession, rfl, hb, by scalar_tac⟩
  | some bit =>
    cases bit with
    | false =>
      simp only [EqualAt, he, Bool.false_eq_true, false_iff] at hex
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨hnext, hsession, rfl, hb, fun eq => hex eq.symm⟩
    | true =>
      simp only [EqualAt, he, true_iff] at hex
      simp only [ite_true]
      have hq' : request = q :=
        RevisionReuse.exprAt_unique (hex.symm ▸ hq) hs.cursor.query
      step with probe_spec hnm next P q mask grade comparison.remaining hsession as ⟨report, hp, hemp⟩
      refine ⟨hnext, hsession, rfl, hb, hex.symm, hq', ?_, hq'.symm ▸ hemp⟩
      have hb' := hp.budget
      scalar_tac

/-- The original premise mask of an admitted slot excludes every covered
source pair at a requested grade within its checked allowance. -/
theorem selected_clause_excludes (hnm : Function.Injective nm) {s : source_failures.SourceFailures}
    {P : Program} {q : Rel} (hs : At nm names P q s) (slot grade : Usize)
    {entry : failure_session.Evidence} (he : s.lemmas.lemmas.val[slot.val]? = some entry)
    (hg : grade.val ≤ entry.grade.val) : Excludes nm P q entry.mask grade := by
  obtain ⟨snapshot, hcompiled, hstore⟩ := hs.source
  have bridge := FailureReplaySource.compile_sourceBridge
    (fun _ _ => decode_code (nm := nm)) (atomName_injective hnm) P q 0 hcompiled
  obtain ⟨ex, _, hmask, hgrade⟩ := FailureSession.view_at hstore.table
    (hstore.checked entry (List.mem_of_getElem? he))
  have accepted : Optimized.FailureReplay.checkReuse ex (pins entry.mask) grade.val = true := by
    rw [Optimized.FailureReplay.checkReuse_exact, hmask, hgrade]
    exact ⟨hg, fun _ _ h => h⟩
  exact Optimized.FailureReplay.checkReuse_source_empty bridge accepted

end RwLogVerified.SourceFailures
